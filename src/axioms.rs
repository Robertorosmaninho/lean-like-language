// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// The axioms a declaration depends on, as Lean's `#print axioms` (`Lean.Util.CollectAxioms`, Lean 4.38): a constant
// depends on what its type mentions, and also on what the value of a definition, theorem or opaque mentions, on an
// inductive type's constructors, and, for an axiom, on itself. Quotient constants depend on nothing.

use crate::kernel::*;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

// The constants `c` depends on directly.
fn deps(env: &Env, c: u32, seen: &mut HashMap<usize, ()>, out: &mut Vec<u32>) {
    let k = &env.consts[c as usize];
    seen.clear();
    match &k.kind {
        Kind::Quot(_) => {}
        Kind::Defn(v, _) | Kind::Thm(v) | Kind::Opaque(v) => {
            consts_in(&k.ty, seen, out);
            consts_in(v, seen, out);
        }
        Kind::Ind(iv) => {
            consts_in(&k.ty, seen, out);
            out.extend_from_slice(&iv.ctors);
        }
        Kind::Axiom | Kind::Ctor(..) | Kind::Rec(_) => consts_in(&k.ty, seen, out),
    }
}

// The constants a term mentions (Lean's `getUsedConstants`: a projection does not mention its structure), each shared
// subterm visited once.
fn consts_in(e: &E, seen: &mut HashMap<usize, ()>, out: &mut Vec<u32>) {
    let mut todo = vec![e.clone()];
    while let Some(e) = todo.pop() {
        if seen.insert(Rc::as_ptr(&e) as usize, ()).is_some() {
            continue;
        }
        match &e.k {
            K::Const(c, _) => out.push(*c),
            K::App(f, a) => {
                todo.push(f.clone());
                todo.push(a.clone());
            }
            K::Lam(t, b) | K::Pi(t, b) => {
                todo.push(t.clone());
                todo.push(b.clone());
            }
            K::Let(lx) => {
                todo.push(lx.0.clone());
                todo.push(lx.1.clone());
                todo.push(lx.2.clone());
            }
            K::Proj(_, _, x) => todo.push(x.clone()),
            _ => {}
        }
    }
}

// The axioms `root` depends on, transitively.
pub fn axioms_of(env: &Env, root: u32) -> Vec<u32> {
    let mut seen = HashMap::new();
    let mut visited = vec![false; env.consts.len()];
    let mut todo = vec![root];
    let mut d = Vec::new();
    let mut axs = Vec::new();
    while let Some(c) = todo.pop() {
        if visited[c as usize] {
            continue;
        }
        visited[c as usize] = true;
        if let Kind::Axiom = env.consts[c as usize].kind {
            axs.push(c);
        }
        d.clear();
        deps(env, c, &mut seen, &mut d);
        todo.extend_from_slice(&d);
    }
    axs.sort_by(|a, b| name_cmp(&env.consts[*a as usize].name, &env.consts[*b as usize].name));
    axs
}

// `#print axioms NAME`, in Lean's words.
pub fn print_axioms(env: &Env, name: &str) -> Result<String, String> {
    let c = env.find(name).ok_or_else(|| format!("unknown constant `{}`", name))?;
    let axs = axioms_of(env, c);
    if axs.is_empty() {
        return Ok(format!("'{}' does not depend on any axioms", name));
    }
    let ns: Vec<&str> = axs.iter().map(|a| env.consts[*a as usize].name.as_str()).collect();
    Ok(format!("'{}' depends on axioms: [{}]", name, ns.join(", ")))
}

// Every axiom of the environment, with how many of its theorems depend on it.
pub fn summary(env: &Env) -> String {
    let n = env.consts.len();
    let mut users: Vec<Vec<u32>> = vec![Vec::new(); n]; // the constants that depend directly on each
    let mut seen = HashMap::new();
    let mut d = Vec::new();
    for c in 0..n as u32 {
        d.clear();
        deps(env, c, &mut seen, &mut d);
        d.sort_unstable();
        d.dedup();
        for x in &d {
            users[*x as usize].push(c);
        }
    }
    let mut axs: Vec<u32> = (0..n as u32).filter(|c| matches!(env.consts[*c as usize].kind, Kind::Axiom)).collect();
    axs.sort_by(|a, b| name_cmp(&env.consts[*a as usize].name, &env.consts[*b as usize].name));
    let thms = env.consts.iter().filter(|k| matches!(k.kind, Kind::Thm(_))).count();
    let mut out = format!("{} axioms; theorems depending on each, of {}:", axs.len(), thms);
    let mut mark = vec![u32::MAX; n];
    for a in axs {
        let mut todo = vec![a];
        let mut count = 0;
        mark[a as usize] = a;
        while let Some(c) = todo.pop() {
            if let Kind::Thm(_) = env.consts[c as usize].kind {
                count += 1;
            }
            for u in &users[c as usize] {
                if mark[*u as usize] != a {
                    mark[*u as usize] = a;
                    todo.push(*u);
                }
            }
        }
        out.push_str(&format!("\n  {} {}", env.consts[a as usize].name, count));
    }
    out
}

// Lean's `Name.cmp`: the prefixes first, then the last components, numeric ones before strings.
pub fn name_cmp(a: &str, b: &str) -> Ordering {
    let x: Vec<&str> = if a.is_empty() { Vec::new() } else { a.split('.').collect() };
    let y: Vec<&str> = if b.is_empty() { Vec::new() } else { b.split('.').collect() };
    parts_cmp(&x, &y)
}

fn parts_cmp(x: &[&str], y: &[&str]) -> Ordering {
    match (x.split_last(), y.split_last()) {
        (None, None) => Ordering::Equal,
        (None, _) => Ordering::Less,
        (_, None) => Ordering::Greater,
        (Some((p, xs)), Some((q, ys))) => match parts_cmp(xs, ys) {
            Ordering::Equal => part_cmp(p, q),
            o => o,
        },
    }
}

fn part_cmp(p: &str, q: &str) -> Ordering {
    let num = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    match (num(p), num(q)) {
        (true, true) => p.len().cmp(&q.len()).then(p.cmp(q)),
        (true, false) => Ordering::Less,
        (false, true) => Ordering::Greater,
        (false, false) => p.cmp(q),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_name_order() {
        let mut v = vec!["Quot.sound", "Classical.choice", "propext"];
        v.sort_by(|a, b| name_cmp(a, b));
        assert_eq!(v, ["propext", "Classical.choice", "Quot.sound"]);
        assert_eq!(name_cmp("a.2", "a.10"), Ordering::Less);
        assert_eq!(name_cmp("a.9", "a.b"), Ordering::Less);
    }
}
