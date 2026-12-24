#!/usr/bin/env python3
"""stale.py BUILD PROGRAM CALL...: loads that can take an old secret word if they pass a store; x86-64.  BUILD is the folder of build.sh, after aim.py.
stale.py BUILD PROGRAM --fence PROCEDURE OUT: copies the links of PROGRAM to OUT with lfence at the entry of PROCEDURE, for aim.py.

A call is stepped on two secrets side by side.  Listed is each pair of a store and a load of the binary, under 400 instructions apart, on a place that
held different words before the store and holds equal words after it, if the loaded word reaches an address or a comparison within 60 instructions.
Narrow stores count as eight bytes, and products, divisions and calls clear no register, so the list can hold false pairs."""
import collections, ctypes, os, re, struct, subprocess, sys

build, program, *calls = sys.argv[1:]
said = lambda *a: subprocess.run(a, check=True, capture_output=True, text=True).stdout
if calls[0] == "--fence":  # in the padding before the procedure, where its calls then go
    for link in range(8):
        so = f"{build}/{link}/{program}.so"
        text, data = said("objdump", "-d", "--no-show-raw-insn", so), bytearray(open(so, "rb").read())
        entry = int(re.search(rf"(?m)^(\w+) <m_{calls[1]}>:", text)[1], 16)
        offset, address = (int(x, 16) for x in re.search(r"LOAD +(0x\w+) (0x\w+).* R E", said("readelf", "-lW", so)).groups())
        at = lambda a: a - address + offset
        assert data[at(entry) - 3 : at(entry)] == b"\xcc" * 3
        data[at(entry) - 3 : at(entry)] = b"\x0f\xae\xe8"
        for c in re.findall(rf"(?m)^ +(\w+):\tcall +{entry:x} ", text):
            struct.pack_into("<i", data, at(int(c, 16)) + 1, entry - 3 - int(c, 16) - 5)
        os.makedirs(f"{calls[2]}/{link}", exist_ok=True)
        open(f"{calls[2]}/{link}/{program}.so", "wb").write(data)
    os.makedirs(calls[2] + "/calls", exist_ok=True)
    os.symlink(os.path.abspath(f"{build}/calls/{program}"), f"{calls[2]}/calls/{program}")
    sys.exit()

so = os.path.realpath(f"{build}/0/{program}.so")
libc = ctypes.CDLL(None)
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACEME, CONT, STEP, GETREGS = 0, 7, 9, 12
Regs = type("Regs", (ctypes.Structure,), {"_fields_": [(n, ctypes.c_ulong) for n in "r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig rip cs flags rsp ss fsb gsb ds es fs gs".split()]})
whole = lambda r: r if r[0] == "x" else re.match(r"r\d+", r)[0] if r[1].isdigit() else "r" + (r[0] + "x" if len(r) == 2 and r[1] in "lh" else r[:2] if r[-1] == "l" else r[-2:])

code, name = {}, None  # offset: procedure, mnemonic, operands, memory operand, stores, register written, registers read, registers of the address
for l in said("objdump", "-d", "--no-show-raw-insn", so).splitlines():
    if m := re.match(r"\w+ <(.*)>:", l):
        name, first = m[1], int(l.split()[0], 16)
    elif (m := re.match(r" +(\w+):\t(\S+) *([^#]*)", l)) and name.startswith(("m_", "moulin_")):
        op, args = m[2], m[3].strip()
        mem = None if "%rip" in args or op.startswith("nop") else re.search(r"(-?0x\w+)?\((%\w+)?(?:,(%\w+),(\d))?\)", args)
        bare = re.sub(r"[^,]*\([^)]*\)", "M", args).split(",")
        regs, reads = [whole(x[1:]) for x in bare if re.fullmatch(r"%\w\w+", x)], op.startswith(("cmp", "test", "call", "jmp", "push", "mul", "div"))
        to = whole(bare[-1][1:]) if re.fullmatch(r"%\w\w+", bare[-1]) and not reads else None
        fresh = op.startswith(("mov", "lea", "pop")) or (op.endswith("xor") and len(set(regs)) == 1)
        code[int(m[1], 16)] = (f"{name.partition('_')[2]}+{int(m[1], 16) - first:x}", op, mem, bool(mem) and bare[-1] == "M" and not reads, to,
                               regs[:-1] if to and fresh else regs, [whole(x[1:]) for x in (mem[2], mem[3]) if x] if mem else [], 16 if "dq" in op else 8)


def start(call, seed):
    if not (pid := os.fork()):
        libc.personality(0x40000)  # the same addresses in both processes
        libc.ptrace(TRACEME, 0, None, None)
        os.execv(build + "/aim", ["aim", f"{so}:{build}/calls/{program}", program, call, "0", seed])
    os.waitpid(pid, 0), libc.ptrace(CONT, pid, None, None), os.waitpid(pid, 0)
    return pid, os.open(f"/proc/{pid}/mem", os.O_RDONLY), Regs()


for call in calls:
    both = [start(call, seed) for seed in "12"]
    base = next(int(l.split("-")[0], 16) for l in open(f"/proc/{both[0][0]}/maps") if l.rstrip().endswith(so))
    differs = lambda a: os.pread(both[0][1], 8, a) != os.pread(both[1][1], 8, a)
    n, stored, live, found, r = 0, {}, {}, collections.defaultdict(lambda: [400, set(), set()]), both[0][2]
    while True:
        for pid, _, regs in both:
            libc.ptrace(GETREGS, pid, None, ctypes.byref(regs))
        if r.rip != both[1][2].rip:
            sys.exit(f"FAIL {call}: the paths part after {n} instructions")
        if c := code.get(r.rip - base):
            n += 1
            place, op, mem, stores, to, read, address, width = c
            live = {k: x for k, x in live.items() if n - x[0] <= 60}
            used = [("address", x) for x in address if op != "lea"] + [("comparison", x) for x in read if op.startswith(("cmp", "test"))]
            for how, x in used:
                if x in live:
                    _, pair, apart, when = live[x]
                    found[pair][0] = min(found[pair][0], apart)
                    found[pair][1].add(how), found[pair][2].add(when)
            carried = [live[x] for x in read + address * (op == "lea") if x in live]
            if to:
                live.pop(to, None)
                live.update({to: carried[0]} if carried else {})
            at = r.rsp - 8 if op == "push" else r.rsp if op == "pop" else None
            if mem and op != "lea":
                at = (int(mem[1] or "0", 16) + sum(getattr(r, x) * int(k) for x, k in zip(address, (1, mem[4]) if mem[2] else (mem[4],)))) % 2**64
            if at is not None and (stores or op == "push"):
                stored.update({a: (n, differs(a), place) for a in range(at & ~7, at + width, 8)})
            elif at is not None and to and at & ~7 in stored:
                when, old, by = stored[at & ~7]
                if old and n - when < 400 and not differs(at):
                    live[to] = (n, (by, place), n - when, n)
        for pid, *_ in both:
            libc.ptrace(STEP, pid, None, None)
        if not all([os.WIFSTOPPED(os.waitpid(pid, 0)[1]) for pid, *_ in both]):
            break
    print(f"{program} {call}: {n} instructions, {len(found)} pairs")
    for (by, place), (apart, how, times) in sorted(found.items(), key=lambda x: x[1][0]):
        print(f"    store {by}, load {place}, {apart} apart, {len(times)} times: {', '.join(sorted(how))}")
