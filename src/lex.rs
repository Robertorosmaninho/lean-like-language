// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Lexer shared by the surface syntax (Lean) and the core syntax of the prelude.

#[derive(Clone, PartialEq)]
pub enum Tok {
    Ident(String),
    Num(u64),
    Big(String), // literal that does not fit in u64
    Sym(String),
    Eof,
}

#[derive(Clone)]
pub struct Token {
    pub tok: Tok,
    pub line: usize,
    pub col: usize,
    pub first: bool, // first token of the line (Lean's layout depends on it)
}

const SYMS: [&str; 32] = [
    ".{", "{", "}", ":=", "=>", "::", "->", "<=", ">=", "==", "!=", "&&", "||", "→", "≤", "≥", "(", ")", "[", "]",
    ",", ":", "|", "+", "-", "*", "/", "%", "<", ">", "=", "!",
];

fn canon(s: &str) -> String {
    if s == "->" {
        "→".to_string()
    } else if s == "<=" {
        "≤".to_string()
    } else if s == ">=" {
        "≥".to_string()
    } else {
        s.to_string()
    }
}

fn starts_with_at(cs: &[char], i: usize, s: &str) -> bool {
    let mut j = i;
    for c in s.chars() {
        if j >= cs.len() || cs[j] != c {
            return false;
        }
        j += 1;
    }
    true
}

pub fn lex(src: &str) -> Result<Vec<Token>, String> {
    let cs: Vec<char> = src.chars().collect();
    let mut out: Vec<Token> = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let mut col = 0;
    let mut first = true;
    while i < cs.len() {
        let c = cs[i];
        if c == '\n' {
            i += 1;
            line += 1;
            col = 0;
            first = true;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            col += 1;
            continue;
        }
        if c == '-' && i + 1 < cs.len() && cs[i + 1] == '-' {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '/' && i + 1 < cs.len() && cs[i + 1] == '-' {
            let mut depth = 0;
            loop {
                if i + 1 >= cs.len() {
                    return Err(format!("line {}: unterminated comment", line));
                }
                if cs[i] == '/' && cs[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if cs[i] == '-' && cs[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if cs[i] == '\n' {
                        line += 1;
                        col = 0;
                        first = true;
                    } else {
                        col += 1;
                    }
                    i += 1;
                }
            }
            continue;
        }
        let start = col;
        let tok = if c.is_ascii_digit() {
            let mut digits = String::new();
            while i < cs.len() && cs[i].is_ascii_digit() {
                digits.push(cs[i]);
                i += 1;
                col += 1;
            }
            let mut n: u64 = 0;
            let mut fits = true;
            for d in digits.chars() {
                let v = (d as u32 - '0' as u32) as u64;
                match n.checked_mul(10).and_then(|m| m.checked_add(v)) {
                    Some(r) => n = r,
                    None => fits = false,
                }
            }
            if fits {
                Tok::Num(n)
            } else {
                Tok::Big(digits)
            }
        } else if c.is_alphabetic() || c == '_' {
            let mut s = String::new();
            while i < cs.len()
                && (cs[i].is_alphanumeric() || cs[i] == '_' || cs[i] == '.' || cs[i] == '\'')
            {
                // `Name.{u}`: the dot before `{` opens the universe list
                if cs[i] == '.' && i + 1 < cs.len() && cs[i + 1] == '{' {
                    break;
                }
                s.push(cs[i]);
                i += 1;
                col += 1;
            }
            Tok::Ident(s)
        } else {
            let mut found = String::new();
            for s in SYMS {
                if starts_with_at(&cs, i, s) {
                    found = s.to_string();
                    break;
                }
            }
            if found.is_empty() {
                return Err(format!("line {}:{}: unexpected character '{}'", line, col + 1, c));
            }
            let n = found.chars().count();
            i += n;
            col += n;
            Tok::Sym(canon(found.as_str()))
        };
        out.push(Token { tok, line, col: start, first });
        first = false;
    }
    out.push(Token { tok: Tok::Eof, line: line + 1, col: 0, first: true });
    Ok(out)
}

