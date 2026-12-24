#!/usr/bin/env python3
"""Checks x86-64 machine code for one rule: no word that is loaded into a general register or the flags
reaches an address, a jump or a register of the caller unless an LFENCE stands between.

    lint.py FILE.s...                 every global symbol of these files
    lint.py OBJECT --entry REGEX      all that the symbols of these names reach, in a linked object
            [--cold REGEX]            a path ends at a call of these symbols
            [--outside REGEX]         these are not entered, as those of other objects are not
    lint.py --self-test

The script follows each loaded word through registers, flags, calls and the places of memory that are
a constant away from the stack pointer or an argument. A word may come by a vector load of at most
eight bytes, from a constant, from the caller's memory or from a place where a clean word was stored.
A wider vector load counts as any other load.
It takes the registers at an entry to be clean. It does not follow return addresses, and takes a
store to any other place to miss those places. A routine that is not entered is taken to use its first
two arguments as addresses (three if "mem" is in its name, none for Rust's "no_alloc_shim"), to return
a loaded word and to keep the rule for the registers that it saves. The script refuses an instruction
that it does not know. The count of instructions leaves out returns. It needs cc, objdump and readelf.
The exit status is 1 if a load is listed.
"""

import argparse
import collections
import pathlib
import platform
import re
import subprocess
import sys
import tempfile

GENERAL = {
    "rax": "eax ax al ah", "rbx": "ebx bx bl bh", "rcx": "ecx cx cl ch", "rdx": "edx dx dl dh",
    "rsi": "esi si sil", "rdi": "edi di dil", "rbp": "ebp bp bpl", "rsp": "esp sp spl",
} | {f"r{i}": f"r{i}d r{i}w r{i}b" for i in range(8, 16)}  # fmt: skip
NAMES = {part: whole for whole, parts in GENERAL.items() for part in (whole, *parts.split())}
NAMES |= {f"{x}mm{i}": f"v{i}" for i in range(32) for x in "xyz"} | {f"k{i}": f"k{i}" for i in range(8)}
# The carry flag, the overflow flag, and Z for the zero, sign and parity flags.
PLACES = [*sorted(set(NAMES.values())), *"COZ"]
SAVED = "rbx rbp rsp r12 r13 r14 r15".split()
SIZES = {"BYTE": 1, "WORD": 2, "DWORD": 4, "QWORD": 8, "XMMWORD": 16, "YMMWORD": 32, "ZMMWORD": 64}
CONDITIONS = {
    "b": "C", "ae": "C", "e": "Z", "ne": "Z", "s": "Z", "ns": "Z", "p": "Z", "np": "Z", "o": "O",
    "no": "O", "a": "CZ", "be": "CZ", "l": "OZ", "ge": "OZ", "le": "OZ", "g": "OZ",
}  # fmt: skip
PREFIX = re.compile(r"^(?:(?:\{evex\}|\{vex\}|[c-gs]s|data16|addr32|rex\S*|notrack|bnd|lock) )+")
MEMORY = re.compile(r"(?:(\w+) (?:PTR|BCST) )?(?:(\w+):)?\[(\w+(?![\w*]))?\+?(?:(\w+)\*\d)?([-+]0x\w+)?\]")
NOTHING = "nop|endbr64|vzeroupper|lfence|sfence|mfence|pause|ud2|int3|hlt|cld"
ACCESSES = r"prefetch\w+|v?ldmxcsr|v?stmxcsr|clflush\w*"
# Scalar instructions, by the flags that they write.
FLAGS = (
    ("add|sub|adc|sbb|cmp|neg|and|or|xor|test|andn|bzhi|bextr|bls[ir]|blsmsk|sh[lr]d?|sa[lr]|i?mul|i?div"
     "|[tl]zcnt|popcnt|bs[fr]|xadd|cmpxchg|rdrand|rdseed", "COZ"),
    ("inc|dec", "OZ"), ("adcx|clc|stc|cmc|bt[src]?", "C"), ("adox", "O"), ("r[co][lr]", "CO"),
    (r"mov|movabs|movzx|movsxd?|movbe|movnti|not|mulx|rorx|s[ah][lr]x|pdep|pext|cmov\w+|set\w+|xchg|bswap", ""),
)  # fmt: skip
# These do not read their target.
WHOLE = "mov|movabs|movzx|movsxd?|movbe|rorx|s[ah][lr]x|andn|bzhi|bextr|bls[ir]|blsmsk|pdep|pext|[tl]zcnt|popcnt|rdrand|rdseed"
FIXED = {
    "cqo": ("rdx", "rax"), "cdq": ("rdx", "rax"), "cdqe": ("rax", "rax"), "cwde": ("rax", "rax"),
    "cpuid": ("rax rbx rcx rdx", "rax rcx"), "xgetbv": ("rax rdx", "rcx"), "rdtsc": ("rax rdx", ""),
    "syscall": ("rax rcx r11", ""),
}  # fmt: skip
VECTOR = r"[vk]\w+|p(?!ush|op|ause|dep|ext$|refetch)\w+|mov([dq]|dq[au]|[au]p[sd]|s[sd]|[lh]p[sd]|ddup|mskp[sd])|aes\w+|sha\w+|\w+[ps][sd]|v?cvtt?[ps][sd]2si|v?cvtsi2[ps][sd]"
VECTOR_COMPARES = r"v?ptest|vtestp[sd]|kortest.|ktest.|v?u?comis[sd]"
# Vector instructions that do not read their target. Every other one is taken to read it.
# Note: legacy 2-operand `cvtsi2s[sd] xmm, r/m` preserves xmm[127:64] and therefore DOES read
# its target; only 3-operand VEX `vcvtsi2s[sd]` and `*2si` GPR-destination conversions do not.
VECTOR_WHOLE = (
    r"v?mov([dq]|dq[au]\d*|[au]p[sd]|ddup|mskp[sd])|v?pmov\w+|vp?broadcast\w+|v?pextr.|vextract\w+|kmov."
    r"|vp(add|sub|s[lr][la]|and|or|xor|cmp|unpck|insr|shuf|min|max)\w*|k(and|or|xn?or|not|shift|add)\w+"
    r"|v?cvtt?[ps][sd]2si|vcvtsi2[ps][sd]"
)
SHORT_LOADS = r"v?mov[dq]|v?movddup|vpbroadcast[bwdq]|v?pinsr[bwdq]|kmov."
ZEROING = r"v?pxor[dq]?|v?xorp[sd]|kxn?or.|v?pcmpeq.|v?psub."
CLEAN, UNWRITTEN = frozenset(), frozenset(["unwritten"])


def run(*command):
    return subprocess.run(command, check=True, stdout=subprocess.PIPE, text=True).stdout


def match(pattern, text):
    return re.fullmatch(pattern, text) is not None


class Effect:
    """What an instruction does. address: the places that make an address; moves: pairs of targets and
    sources; load: "scalar", "short", "wide" or None; store: the sources of what it stores; value: a
    target, a source and a number, where the target is then the source plus the number; at and size:
    its operand in memory, as a base and a displacement, which is None where it has an index."""

    def __init__(self, address=(), moves=(), load=None, store=None, value=None):
        self.address, self.moves, self.load, self.store, self.value = address, moves, load, store, value
        self.at, self.size = None, 8


def registers(operand):
    return [NAMES[word] for word in re.findall(r"\w+", operand) if word in NAMES]


def number(operand):
    return int(operand, 16) - (int(operand, 16) >> 63 << 64) if match(r"0x\w+", operand) else None


def vector_effect(name, rest, ops, address):
    memory = any("[" in op for op in ops)
    first = [] if "[" in ops[0] else registers(ops[0].split("{")[0])
    others = [r for op in ops[1:] if "[" not in op for r in registers(op)] + re.findall(r"\{(k\d)\}", rest)
    if "[" in ops[0]:
        whole = match("v?movq", name) and ("memory", others[0], 0)
        return Effect(address, store=others, value=whole)
    load = None if not memory else "short" if match(SHORT_LOADS, name) and "{k" not in rest else "wide"
    if match(VECTOR_COMPARES, name):
        return Effect(address, [("COZ", first + others)], load)
    if match(ZEROING, name) and ops[-1] == ops[-2] and "{" not in rest:
        return Effect(moves=[(first, [])])
    reads = not match(VECTOR_WHOLE, name) or "{k" in ops[0] and "{z}" not in ops[0]
    whole = match("v?movq|vpbroadcastq", name) and (first[0], others[0] if others else "memory", 0)
    return Effect(address, [(first, others + first * reads)], load, value=whole)


def scalar_effect(name, ops, address, flags):
    memory = any("[" in op or ":" in op for op in ops)
    stores = bool(ops) and "[" in ops[0] and not match("cmp|test|bt|i?mul|i?div", name)
    first = [] if not ops or "[" in ops[0] or ":" in ops[0] else registers(ops[0])
    others = [r for op in ops[1:] if "[" not in op for r in registers(op)]
    read = list("C" * match("adc|sbb|adcx|cmc|rc[lr]", name) + "O" * (name == "adox"))
    if found := re.fullmatch(r"(?:cmov|set)(\w+)", name):
        read = list(CONDITIONS[found[1]])
    load = "scalar" if memory and not (stores and match(r"mov|movbe|movnti|set\w+", name)) else None
    if match("cmp|test|bt", name):
        return Effect(address, [(flags, first + others)], load)
    if name == "mulx":
        return Effect(address, [(first + others[:1], ["rdx", *others[1:]])], load)
    if match("i?mul|i?div", name) and len(ops) == 1:
        return Effect(address, [(["rax", "rdx", *flags], ["rax", *first, *["rdx"] * ("div" in name)])], load)
    if match("xchg|xadd|cmpxchg", name):
        both = first + others + ["rax"] * (name == "cmpxchg")
        return Effect(address, [([*both, *flags], both)], load, both if stores else None)
    if match("xor|sub|sbb", name) and ops[0] == ops[1]:
        return Effect(moves=[([*first, *flags], read)])
    narrow = bool(first) and match(r"[a-d][lhx]|[sd]il?|[bs]pl?|r\d+[wb]", ops[0])
    whole = (match(WHOLE, name) or name == "imul" and len(ops) == 3) and not narrow
    value, long = None, [op in GENERAL or op.startswith("QWORD") for op in ops]
    if name == "mov" and all(long):
        value = first[0] if first else "memory", others[0] if others else "memory", 0
    elif match("add|sub", name) and first and long[0] and number(ops[1]) is not None:
        value = first[0], first[0], number(ops[1]) * (1 if name == "add" else -1)
    elif match("add|sub", name) and first and long[0]:
        value = first[0], first[0], None
    elif name == "and" and ops[0] == "rsp":
        value = "rsp", "aligned", 0
    # A shift by a count of zero keeps the flags.
    kept = list(flags) * (match(r"s[ah][lr]d?|r[co][lr]", name) and ops[-1] == "cl")
    sources = others + read + kept + first * (not whole)
    return Effect(address, [([*first, *flags], sources)], load, others + read if stores else None, value)


def effect(text):
    """The effect of an instruction other than a call, or None where it is not known."""
    name, _, rest = text.partition(" ")
    if match("rep|repn?z", name) or match("movs|stos", name):
        kind = rest.split()[0] if name[0] == "r" else name
        places = ["rdi", *["rsi"] * (kind == "movs"), *["rcx"] * (name[0] == "r")]
        return Effect(places, [(places, places)]) if match("movs|stos", kind) else None
    ops = rest.split(",") if rest else []
    address = [r for op in ops if "[" in op for r in registers(op)]
    if match(NOTHING, name) or name == "xchg" and ops[0] == ops[1]:
        return Effect()
    if name == "vzeroall":
        return Effect(moves=[([f"v{i}" for i in range(16)], [])])
    if name == "lea":
        made = Effect(moves=[(registers(ops[0]), address)], value=ops[0] in GENERAL and (ops[0], "lea", 0))
    elif name in FIXED:
        return Effect(moves=[(FIXED[name][0].split(), FIXED[name][1].split())])
    elif name == "ret":
        return Effect(["rsp"])
    elif name == "push":
        source = [] if address else registers(ops[0])
        made = Effect(["rsp", *address], load="scalar" if address else None, store=source)
        made.value = source and ("memory", source[0], 0)
        made.at = "rsp", -8
        return made
    elif name == "pop" and not address:
        made = Effect(["rsp"], [(registers(ops[0]), [])], "scalar", value=(ops[0], "memory", 0))
        made.at = "rsp", 0
        return made
    elif name == "leave":
        made = Effect(["rbp"], [(["rsp"], ["rbp"]), (["rbp"], None)], value=("rsp", "rbp", 8))
        return made
    elif match(ACCESSES, name):
        made = Effect(address, store=[] if "stmxcsr" in name else None)
    elif flags := [(written,) for names, written in FLAGS if match(names, name)]:
        made = scalar_effect(name, ops, address, flags[0][0])
    elif match(VECTOR, name) and ops and not match(r"vp?(gather|scatter)\w+|v?p?maskmov\w+|v?pcmp[ei]str.|cmps", name):
        made = vector_effect(name, rest, ops, address)
    else:
        return None
    if found := MEMORY.search(rest):
        size, segment, base, index, displacement = found.groups()
        made.size = SIZES.get(size, 8)
        if base and not segment:
            made.at = NAMES.get(base, base), int(displacement or "0", 16) if index in (None, "riz") else None
    return made


class Code:
    """The instructions of a linked object: address -> (symbol, text, next address, target or None)."""

    def __init__(self, path):
        table = {}
        for line in run("readelf", "-rW", path).split("\n"):
            if found := re.fullmatch(r"([0-9a-f]+) +\S+ +R_X86_64_RELATIVE +([0-9a-f]+)", line):
                table[int(found[1], 16)] = int(found[2], 16)
            elif found := re.match(r"([0-9a-f]+) +\S+ +R_X86_64_\w+ +[0-9a-f]+ ([^@ ]+)", line):
                table[int(found[1], 16)] = found[2]
        listing = run("objdump", "-d", "-w", "-C", "-M", "intel", path)
        # A label that is local, not a function and not called lies inside a routine.
        labels = set(re.findall(r"0*(\w+) +0 NOTYPE +LOCAL", run("readelf", "-sW", path)))
        labels -= set(re.findall(r"call +([0-9a-f]+) <", listing))
        self.at, self.symbols, name = {}, {}, None
        for line in listing.split("\n"):
            if found := re.fullmatch(r"0*([0-9a-f]+) <(.+)>:", line):
                name = name if found[1] in labels and name else found[2]
                self.symbols.setdefault(name, int(found[1], 16))
            elif found := re.fullmatch(r" *([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", line):
                a, text = int(found[1], 16), PREFIX.sub("", " ".join(found[3].split()))
                if text in ("repz ret", "rep ret"):
                    text = "ret"
                target = None
                if direct := re.match(r"(?:call|j\w+) ([0-9a-f]+) <(.*)>", text):
                    target = direct[2][:-4] if direct[2].endswith("@plt") else int(direct[1], 16)
                elif slot := re.match(r"(?:call |jmp |mov r\w+,)QWORD PTR \[rip.*# ([0-9a-f]+)", text):
                    target = table.get(int(slot[1], 16))
                self.at[a] = name, re.sub(r" *[#<].*", "", text), a + len(found[2].split()), target
        for a, (name, text, after, target) in self.at.items():
            self.at[a] = name, text, after, self.symbols.get(target, target)
        # Against load value injection, compilers return by a pop, a fence and a jump, and call by way
        # of a routine that is a fence and a jump to a register.
        for _, text, after, _ in list(self.at.values()):
            after = self.at[after][2] if self.at.get(after, (0, ""))[1] == "lfence" else after
            if text[:4] == "pop " and self.at.get(after, (0, ""))[1] == f"jmp {text[4:]}":
                self.at[after] = *self.at[after][:3], "return"
        self.thunks = {
            a: self.at[after][1][4:]
            for a in self.symbols.values()
            for _, text, after, _ in [self.at.get(a, (0, "", 0, 0))]
            if text == "lfence" and self.at[after][1][4:] in GENERAL
        }
        self.joins = {target for _, text, _, target in self.at.values() if text[0] == "j"}
        before = {after: text for _, text, after, _ in self.at.values()}
        # Where a jump through a table may land: code that no other jump reaches.
        self.cases = collections.defaultdict(list)
        for a, (name, text, _, _) in self.at.items():
            if a not in self.joins and match(r"jmp .*|ret|nop.*|int3|xchg ax,ax", before.get(a, "")):
                self.cases[name] += [a] * (a != self.symbols[name])
        self.joins.update(a for cases in self.cases.values() for a in cases)

    def name(self, target):
        return self.at[target][0] if target in self.at else str(target)


def lint(code, entries, cold=None, outside=None):
    """The loads that break the rule, each with what it reaches and where, and the edges of the code that ran.

    A state maps registers, flags and words of memory to their origins and their value. An origin is
    the address of a load, or a register or a word as the routine found it. A word is a base and an
    offset, None where it is not known, and so is a value. A base is a register at the entry, rip, or an alignment of rsp;
    "code" marks the address of a routine that was read from the table of the linker."""
    effects, summaries, found, edges = {}, {}, collections.defaultdict(dict), collections.defaultdict(set)

    def own(word):
        return not isinstance(word[0], str) or word[0] == "rsp" and (word[1] or 0) < 8

    def get(state, key):
        if key in state:
            return state[key]
        if isinstance(key, str):
            return frozenset([key]), (key, 0)
        return UNWRITTEN if own(key) else CLEAN if "fenced" in state else frozenset([key]), None

    def join(state, other):
        joined = {"fenced": True} if "fenced" in state and "fenced" in other else {}
        for key in {*state, *other} - {"fenced"}:
            (a, x), (b, y) = get(state, key), get(other, key)
            value = x if x == y else plus(x, None) if x and y and x[0] == y[0] else None
            joined[key] = a if a is b or b <= a else a | b, value
        return joined

    def plus(value, offset):
        if not value or value[0] == "code":
            return value if offset == 0 else None
        return value[0], None if None in (value[1], offset) else value[1] + offset

    def words(place, size):
        return [(place[0], offset) for offset in range(place[1] // 8 * 8, place[1] + size, 8)]

    def fetched(state, place, size, a):
        """The origins of what a short vector load at a finds at a place."""
        if not place or place[1] is None and own((place[0], 0)):
            return frozenset([a])
        if place[1] is None and place[0] != "rip":
            return get(state, place)[0].union(*(v[0] for k, v in state.items() if k[0] == place[0]))
        if place[0] == "rip":
            return CLEAN
        origins = CLEAN.union(*(get(state, word)[0] for word in words(place, size)))
        return origins - UNWRITTEN | {a} if UNWRITTEN <= origins else origins

    def fence(state):
        cleaned = {key: (CLEAN, get(state, key)[1]) for key in {*state, *PLACES} - {"fenced"}}
        return cleaned | {"fenced": True}

    def call(state, a, target, uses, tail):
        """The state after a call, or None if it does not return."""
        stack = get(state, "rsp")
        if target not in code.at or outside and re.search(outside, code.name(target)):
            name = code.name(target)
            arguments = ("rdi", "rsi", "rdx")[: 3 if "mem" in name else 0 if "no_alloc_shim" in name else 2]
            uses += [(get(state, r)[0], "call") for r in arguments]
            gone = [p for p in PLACES if p not in SAVED]
            return state | {p: (frozenset([a]) if p in ("rax", "rdx") else CLEAN, None) for p in gone}
        needs, out = summary(target)
        inside = state | {"rsp": (stack[0], plus(stack[1], 0 if tail else -8))}

        def there(value):
            if not value or value[0] in ("rip", "code"):
                return value
            return plus(get(inside, value[0])[1], value[1]) if isinstance(value[0], str) else None

        def here(origin):
            if isinstance(origin, int) or origin == "unwritten":
                return frozenset([origin])
            return get(inside, origin)[0] if isinstance(origin, str) else fetched(inside, there(origin), 8, a)

        uses += [(here(origin), kind) for origin, kinds in needs.items() for kind in kinds.items()]
        if out is None:
            return None
        new = {}
        for key, entry in out.items():
            place = key if isinstance(key, str) else there(key)
            if key != "fenced" and place and (isinstance(key, str) or (place[1] or 0) % 8 == 0):
                old = get(state, place)[0] - UNWRITTEN if place[-1] is None else CLEAN
                new[place] = old.union(*map(here, entry[0])), there(entry[1])
        state = (fence(state) if "fenced" in out else state) | new
        return state | {"rsp": (get(state, "rsp")[0], stack[1])}

    def step(state, a, text, made):
        base = made.at and (("rip", 0) if made.at[0] == "rip" else get(state, made.at[0])[1])
        place = base and base[0] != "code" and plus(base, made.at[1])
        exact = bool(place) and place[1] is not None
        loaded = CLEAN if made.load is None else frozenset([a])
        if made.load == "short":
            loaded = fetched(state, place, made.size, a)
        target = value = None
        if made.value:
            target, source, offset = made.value
            if code.at[a][3] is not None:
                value = "code", code.at[a][3]
            elif source == "memory":
                value = get(state, place)[1] if place and place[0] != "rip" and exact and place[1] % 8 == 0 else None
            else:
                value = {"lea": place, "aligned": (a, 0)}.get(source, plus(get(state, source)[1], offset))
        new = {}
        for targets, sources in made.moves:
            origins = frozenset([a]) if sources is None else loaded.union(*(get(state, r)[0] for r in sources))
            new |= {r: (origins, value if r == target else None) for r in targets}
        if made.store is not None and place and place[0] != "rip":
            origins = loaded.union(*(get(state, r)[0] for r in made.store))
            full = exact and place[1] % 8 == 0 and made.size >= 8 and "{k" not in text
            for word in words(place, made.size) if exact else [place]:
                old = get(state, word)[0] - UNWRITTEN
                new[word] = origins if full else origins | old, value if target == "memory" and full else None
        state = state | new
        if match("(push|pop) .*", text):
            stack = get(state, "rsp")
            state["rsp"] = stack[0], plus(stack[1], 8 if text[1] == "o" else -8)
        return fence(state) if text == "lfence" else state

    def summary(start):
        """What has to be clean at a call, and the state after it."""
        if start in summaries:
            return summaries[start]
        summaries[start] = {}, {}
        needs, after, seen, todo = collections.defaultdict(dict), None, {}, [(start, {})]
        while todo:
            a, state = todo.pop()
            while a in code.at:
                if a in code.joins:
                    if a in seen:
                        state = join(seen[a], state)
                        if state == seen[a]:
                            break
                    seen[a] = state
                symbol, text, following, target = code.at[a]
                name, _, operand = text.partition(" ")
                if match("call|jmp", name) and target in code.thunks:
                    state, operand = fence(state), code.thunks[target]
                if match("call|jmp", name) and operand in GENERAL and target != "return":
                    value = get(state, operand)[1]
                    target = value[1] if value and value[0] == "code" else None
                uses, successors, returns = [], [following], name == "ret"
                leaves = name == "jmp" and (target not in code.at or code.symbols.get(code.name(target)) == target)
                if name == "call" or name[0] == "j":
                    uses += [(get(state, flag)[0], "jump") for flag in CONDITIONS.get(name[1:], "")]
                    uses += [(get(state, "rcx")[0], "jump")] * match("j[er]cxz", name)
                    if not match("[0-9a-f]+", operand):
                        uses += [(get(state, r)[0], "jump") for r in registers(operand)]
                        uses += [(frozenset([a]), "jump")] * ("[" in operand)
                    uses += [(get(state, "rsp")[0], "address")] * (name == "call")
                if cold and name != "mov" and target is not None and re.search(cold, code.name(target)):
                    uses = uses * (name not in ("call", "jmp"))
                    successors = [following] * (name not in ("call", "jmp"))
                elif name == "jmp" and target == "return":
                    returns = True
                elif name == "jmp" and target is None:
                    successors = code.cases[symbol]
                    state, returns = (state, False) if successors else (call(state, a, None, uses, True), True)
                elif name == "call" or leaves:
                    edges[a].add(target)
                    state, returns = call(state, a, target, uses, leaves), leaves
                elif name[0] == "j":
                    successors = [target] + [following] * (name != "jmp")
                else:
                    if text not in effects:
                        effects[text] = effect(text)
                    if effects[text] is None:
                        found[a]["unknown instruction"] = a
                    else:
                        uses += [(get(state, r)[0], "address") for r in effects[text].address]
                        state = step(state, a, text, effects[text])
                for origins, kind in uses:
                    for origin in origins:
                        reached = (found if isinstance(origin, int) else needs)[origin]
                        reached.setdefault(*((kind, a) if isinstance(kind, str) else kind))
                if state is None or match("ud2|int3|hlt", name):
                    break
                if returns:
                    state = {k: v for k, v in state.items() if isinstance(k, str) or not own(k)}
                    after = state if after is None else join(after, state)
                    break
                edges[a].update(successors)
                todo += [(other, state) for other in successors[1:]]
                a = successors[0] if successors else None
        summaries[start] = needs, after
        return summaries[start]

    for entry in entries:
        after = summary(entry)[1] or {}
        for register in SAVED:
            for origin in get(after, register)[0]:
                if isinstance(origin, int):
                    found[origin]["return"] = entry
    return found, edges


def repeated(code, edges):
    """The instructions in a loop of their routine, and those that a call in a loop reaches."""
    index, low, stack, looped = {}, {}, [], set()
    inner = {a: [b for b in edges[a] if code.symbols.get(code.name(b)) != b] for a in list(edges)}
    for root in inner:
        work = [] if root in index else [(root, iter(inner[root]))]
        while work:
            a, rest = work[-1]
            if a not in index:
                index[a] = low[a] = len(index)
                stack.append(a)
            for b in rest:
                if b not in index:
                    work.append((b, iter(inner.get(b, ()))))
                    break
                low[a] = min(low[a], low[b])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[a])
                if low[a] == index[a]:
                    component = stack[stack.index(a) :]
                    del stack[stack.index(a) :]
                    looped.update(component if len(component) > 1 or a in inner.get(a, ()) else ())
                    low.update(dict.fromkeys(component, len(code.at)))
    under, todo = set(), [b for a in looped for b in edges[a] if b not in inner[a]]
    while todo:
        if (a := todo.pop()) not in under:
            under.add(a)
            todo += edges.get(a, ())
    return looped, under


def report(path, entry=None, cold=None, outside=None):
    """A line for each load that breaks the rule, and the count of instructions that were followed."""
    code = Code(path)
    names = code.symbols
    if entry is None:
        names = re.findall(r"FUNC +GLOBAL .* (\w+)$|NOTYPE +GLOBAL +\w+ +\d+ (\w+)$", run("readelf", "-sW", path), re.M)
        names = {a or b for a, b in names}
    entries = [code.symbols[n] for n in names if n in code.symbols and re.search(entry or "", n)]
    if not entries:
        sys.exit("lint.py: no entry")
    found, edges = lint(code, entries, cold, outside)
    looped, under = repeated(code, edges)
    lines = []

    def place(a):
        return f"{code.at[a][0]}+{a - code.symbols[code.at[a][0]]:#x}"

    for a in sorted(found):
        _, text, _, target = code.at[a]
        text += f" <{code.name(target)}>" * (target in code.at or isinstance(target, str))
        where = "in a loop" if a in looped else "under a loop" if a in under else "once"
        reached = ", ".join(f"{kind} at {place(b)}" for kind, b in sorted(found[a].items()))
        lines.append(f"{place(a)}: {text} ({where}; {reached})")
    return lines, len(entries), len(edges)


def linked(sources, folder):
    """The files as one object."""
    run("cc", "-nostdlib", "-static", "-no-pie", "-Wl,-e,0,-z,noexecstack,--unresolved-symbols=ignore-all", "-o", f"{folder}/a", *sources)
    return f"{folder}/a"


LOAD, USE, VIA = "mov 8(%rdi), %rax", "vmovq (%rax), %xmm0", "vmovq %xmm1, %rax"
SLOT = "vpbroadcastq -8(%rsp), %xmm1"
# Each instruction that has to be listed carries the mark "!".
CASES = [
    f"{LOAD}!; {USE}", f"{LOAD}; lfence; {USE}", f"{LOAD}; mov %rax, (%rsi)", f"{LOAD}; xor %eax, %eax; {USE}",
    f"mov %rsi, -8(%rsp); mov -8(%rsp), %rax!; {USE}", f"mov %rsi, -8(%rsp); {SLOT}; {VIA}; {USE}",
    f"mov %rsi, -8(%rsp); vmovq -8(%rsp), %xmm1; {VIA}; {USE}", f"{SLOT}!; {VIA}; {USE}",
    f"mov %rsi, -8(%rsp); vpbroadcastq -8(%rsp), %xmm21; vmovq %xmm21, %rax; {USE}",
    f"{LOAD}!; mov %rax, -8(%rsp); {SLOT}; {VIA}; {USE}", f"{LOAD}; mov %rax, -8(%rsp); lfence; {SLOT}; {VIA}; {USE}",
    f"mov %rsi, -8(%rsp); movzbl (%rdi), %eax!; mov %al, -7(%rsp); {SLOT}; {VIA}; {USE}",
    f"mov %rsi, -8(%rsp); vmovdqu (%rdi), %xmm2!; vmovdqu %xmm2, -16(%rsp); {SLOT}; {VIA}; {USE}",
    f"mov %rsi, -8(%rsp); sub $16, %rsp; vmovq 8(%rsp), %xmm1; add $16, %rsp; {VIA}; {USE}",
    f"mov %rsi, -8(%rsp); sub $16, %rsp; {SLOT}!; add $16, %rsp; {VIA}; {USE}",
    f"test %rdx, %rdx; je 1f; mov %rsi, -8(%rsp); 1: {SLOT}!; {VIA}; {USE}",
    f"vmovq 8(%rdi), %xmm1; {VIA}; {USE}", f"vmovdqu (%rdi), %xmm1!; {VIA}; {USE}",
    f"vmovq -64(%rsp,%rcx,8), %xmm1!; {VIA}; {USE}",
    f"vmovq (%rsi,%rcx,8), %xmm1; {VIA}; {USE}", f"1: vmovq (%rsi), %xmm1; {VIA}; {USE}; add $8, %rsi; dec %rcx; jne 1b",
    f"{LOAD}!; mov %rax, 16(%rsi); vmovq (%rsi,%rcx,8), %xmm1; {VIA}; {USE}",
    f"{LOAD}!; mov %rax, (%rsi,%rdx); vmovq (%rsi,%rcx,8), %xmm1; {VIA}; {USE}",
    f"lea -64(%rsp), %rsi; call 1f!; ret; 1: vmovq (%rsi,%rcx,8), %xmm1; {VIA}; {USE}",
    f"imul %rcx, %rsi; vmovq (%rsi), %xmm1!; {VIA}; {USE}", f"jmp inner; inner: mov %rsi, -8(%rsp); jmp next; next: {SLOT}; {VIA}; {USE}", f"vpaddq (%rdi), %xmm2, %xmm1!; {VIA}; {USE}",
    f"{LOAD}!; vmovq %rax, %xmm2; vpaddq %xmm2, %xmm3, %xmm3; vpextrq $1, %xmm3, %rax; {USE}",
    f"{LOAD}!; vmovq %rax, %xmm1; vpternlogq $0x96, %xmm2, %xmm3, %xmm1; {VIA}; {USE}",
    f"{LOAD}!; vmovq %rax, %xmm1; vpaddq %xmm2, %xmm3, %xmm1{{%k1}}; {VIA}; {USE}",
    f"{LOAD}!; movq %rax, %xmm1; paddq %xmm2, %xmm1; movq %xmm1, %rax; {USE}",
    f"{LOAD}!; lea 8(%rax,%rdi), %rdx; xor %eax, %eax; add %rdx, %rax; {USE}",
    f"{LOAD}!; mov %rsi, (%rdi,%rax,8)", f"{LOAD}!; prefetcht0 (%rax)", f"mov t(%rip), %rax!; {USE}",
    f"vmovdqu t(%rip), %xmm1!; {VIA}; {USE}", f"vpaddq t(%rip), %xmm2, %xmm1!; {VIA}; {USE}",
    f"vmovdqu64 t(%rip), %zmm1!; vpcmpuw $1, %zmm1, %zmm2, %k1; kmovd %k1, %eax; popcnt %eax, %eax; {USE}",
    "vmovdqu t(%rip), %ymm1!; vpmovmskb %ymm1, %eax; cmp $1, %eax; jne f0",
    f"vmovq t(%rip), %xmm1; {VIA}; {USE}", f"movb 8(%rdi), %al!; {USE}", f"{LOAD}!; mov $1, %al; {USE}",
    f"imul $3, 8(%rdi), %rax!; {USE}", f"mulx 8(%rdi), %rax, %rcx!; {USE}", f"mulq 8(%rdi)!; {USE}",
    f"xchg %rax, 8(%rdi)!; {USE}", f"cmpq $0, (%rdi)!; cmove %rsi, %rax; {USE}", f"cmpq $0, (%rdi)!; setb %al; {USE}",
    f"1: {USE}; {LOAD}!; dec %rcx; jne 1b", "1: decq 8(%rdi)!; jne 1b", "1: cmp 8(%rdi), %rsi!; jne 1b",
    "1: add 8(%rdi), %rax!; mulx %rdi, %rsi, %rdx; jb 1b", "1: adox 8(%rdi), %rax; dec %rcx; jne 1b",
    "1: adcx 8(%rdi), %rax!; dec %rcx; jb 1b", "1: xor 8(%rdi), %rax; cmp %rsi, %rdx; jne 1b",
    "1: test %rsi, (%rdi)!; shl %cl, %rdx; jne 1b", "1: vptest (%rdi), %xmm0!; jne 1b",
    "1: vpcmpeqq (%rdi), %zmm0, %k1!; kortestw %k1, %k1; jne 1b", "1: mov (%rdi), %rcx!; jrcxz 1b",
    f"{LOAD}!; jmp *%rax", "jmp *8(%rdi)!", "call *8(%rdi)!", "mov (%rsi), %rcx!; rep stosq",
    "push %rbx; pop %rbx!", "push %rbx; pop %rbx; lfence", "mov %r12, -8(%rsp); mov -8(%rsp), %r12!",
    f"mov %r12, -8(%rsp); {SLOT}; vmovq %xmm1, %r12", "mov 8(%rdi), %rsp!", "push %rbp; mov %rsp, %rbp; leave!",
    f"push %rsi; vmovq (%rsp), %xmm1; add $8, %rsp; {VIA}; {USE}",
    f"call 1f; {USE}; ret; 1: {LOAD}!", f"{LOAD}!; call 1f; ret; 1: {USE}", f"{LOAD}; call 1f; {USE}; ret; 1: lfence",
    f"{LOAD}!; call 1f; {USE}; ret; 1: je 2f; lfence; 2: nop", f"call 1f; {USE}; ret; 1: push %rax; pop %rax!",
    f"{LOAD}!; mov %rax, -16(%rsp); lea -24(%rsp), %rdi; call 1f; ret; 1: vmovq 8(%rdi), %xmm1; {VIA}; {USE}",
    f"lea -64(%rsp), %rsi; call 1f; vmovq -56(%rsp), %xmm1; {VIA}; {USE}; ret; 1: {LOAD}!; mov %rax, 8(%rsi)",
    f"mov %rsp, %r11; and $-32, %rsp; mov %rsi, -8(%rsp); {SLOT}; {VIA}; {USE}; mov %r11, %rsp",
    "push %rbx; pop %rbx; pop %rax; lfence; jmp *%rax", "push %rbx; pop %rbx!; pop %rax!; jmp *%rax",
    f"{LOAD}; call 1f; {USE}; ret; 1: lfence; jmp *%r11", "push %rbx; pop %rbx; shlq $0, (%rsp); lfence",
    "vpgatherqq %ymm2, (%rsi,%ymm1,8), %ymm0!", "xlatb!", "lodsq!", "repe cmpsb!", "cmpsb!", "popfq!", "fldl (%rdi)!",
    # Extension regression tests (repz ret, rdrand/rdseed, legacy 2-op cvtsi2s[sd] vs VEX vcvtsi2s[sd] & v?cvtsd2si):
    f"vmovdqu (%rdi), %xmm0!; cvtsi2sd %esi, %xmm0; vpextrq $1, %xmm0, %rax; {USE}",
    f"vmovdqu (%rdi), %xmm0!; cvtsi2ss %esi, %xmm0; vpextrq $1, %xmm0, %rax; {USE}",
    f"vmovdqu (%rdi), %xmm0; vcvtsi2sd %esi, %xmm1, %xmm0; vpextrq $1, %xmm0, %rax; {USE}",
    f"vmovdqu (%rdi), %xmm0!; vcvtsd2si %xmm0, %rax; {USE}",
    f"rdrand %rax; {USE}",
    f"rdseed %rax; {USE}",
    f"{LOAD}; lfence; repz ret",
]  # fmt: skip


def self_test():
    wrong = 0
    with tempfile.TemporaryDirectory() as folder:
        text = ""
        for i, case in enumerate(CASES):
            lines = [f".globl f{i}", f"f{i}:"]
            for j, line in enumerate(case.split("; ")):
                label, _, line = line.rpartition(": ")
                lines += [f"{label}:"] * bool(label) + [f".Lm{i}_{j}:", line.rstrip("!")]
                lines += [f".set mark{i}_{j}, .Lm{i}_{j} - f{i}"] * line.endswith("!")
            text += "\n".join([*lines, "ret", ""])
        pathlib.Path(folder, "t.s").write_text(text + ".section .rodata\nt: .quad 0\n")
        path = linked([f"{folder}/t.s"], folder)
        marks = re.findall(r"([0-9a-f]{16}) .* ABS mark(\d+)_", run("readelf", "-sW", path))
        want = {(int(i), int(offset, 16)) for offset, i in marks}
        got = {re.match(r"f(\d+)\+(\w+)", line).groups() for line in report(path)[0]}
        got = {(int(i), int(offset, 16)) for i, offset in got}
        for i in sorted({i for i, _ in want ^ got}):
            wrong += 1
            print(f"wrong answer: {CASES[i]}")
    planted = sum("!" in case for case in CASES)
    print(f"lint.py: {planted} planted violations, {len(CASES) - planted} clean cases, {wrong} wrong answers")
    return wrong > 0


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="+")
    parser.add_argument("--entry")
    parser.add_argument("--cold")
    parser.add_argument("--outside")
    args = parser.parse_args()
    sys.setrecursionlimit(100000)
    with tempfile.TemporaryDirectory() as folder:
        text = args.files[0].endswith((".s", ".S"))
        path = linked(args.files, folder) if text else args.files[0]
        lines, entries, count = report(path, args.entry, args.cold, args.outside)
    print("\n".join([*lines, f"lint.py: {entries} entries, {count} instructions, {len(lines)} listed"]))
    return bool(lines)


if __name__ == "__main__":
    sys.exit(main() if platform.machine() == "x86_64" else "lint.py runs on x86-64")
