//! Just enough JSON to read the test vectors, which have no escapes, signs or fractions.

use std::collections::HashMap;
use std::ops::Index;

#[derive(Debug, PartialEq)]
pub enum Json {
    Null,
    Number(usize),
    Text(&'static str),
    List(Vec<Json>),
    Object(HashMap<&'static str, Json>),
}

impl Json {
    pub fn parse(mut text: &'static str) -> Self {
        Self::next(&mut text).expect("a value")
    }

    /// Reads a value, or else a closing bracket. Commas and colons count as spaces.
    fn next(text: &mut &'static str) -> Option<Self> {
        let trimmed = text.trim_start_matches([' ', '\r', '\n', ',', ':']);
        let length = match trimmed.as_bytes()[0] {
            b'[' | b']' | b'{' | b'}' => 1,
            b'"' => trimmed[1..].find('"').unwrap() + 2,
            _ => trimmed.find(|c: char| !c.is_alphanumeric()).unwrap(),
        };
        let (token, rest) = trimmed.split_at(length);
        *text = rest;

        Some(match token {
            "]" | "}" => return None,
            "[" => Self::List(std::iter::from_fn(|| Self::next(text)).collect()),
            "{" => {
                let field = || Some((Self::next(text)?.text(), Self::next(text).unwrap()));
                Self::Object(std::iter::from_fn(field).collect())
            }
            "null" => Self::Null,
            _ if token.starts_with('"') => Self::Text(token.trim_matches('"')),
            _ => Self::Number(token.parse().unwrap()),
        })
    }

    pub fn get(&self, key: &str) -> Option<&Self> {
        let Self::Object(fields) = self else {
            panic!("not an object: {self:?}")
        };
        fields.get(key)
    }

    pub fn list(&self) -> &[Self] {
        let Self::List(items) = self else {
            panic!("not a list: {self:?}")
        };
        items
    }

    pub fn number(&self) -> usize {
        let Self::Number(number) = self else {
            panic!("not a number: {self:?}")
        };
        *number
    }

    pub fn text(&self) -> &'static str {
        let Self::Text(text) = self else {
            panic!("not a string: {self:?}")
        };
        text
    }

    /// Decodes a hexadecimal string.
    pub fn bytes(&self) -> Vec<u8> {
        let text = self.text();
        let byte_at = |i| u8::from_str_radix(&text[i..i + 2], 16).unwrap();
        (0..text.len()).step_by(2).map(byte_at).collect()
    }
}

impl Index<&str> for Json {
    type Output = Self;

    fn index(&self, key: &str) -> &Self {
        self.get(key).unwrap_or_else(|| panic!("no field {key}"))
    }
}
