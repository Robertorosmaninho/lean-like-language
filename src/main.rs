// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// lll (lean-like-language): a subset of Lean 4, written in Rattle (a Rust dialect).
//
// Pipeline, as in Lean: lexer -> parser -> elaborator (types, pattern matching to casesOn, structural recursion
// to brecOn, `decide` to of_decide_eq_true) -> dependent type kernel, which checks every definition and every
// proof -> compilation to IR -> interpreter (`lll run`, like `lean --run`).
//
// Usage: lll check FILE [--no-proofs]   elaborates and checks everything in the kernel (without theorems with --no-proofs)
//        lll run FILE                   checks like `lean --run` (theorems included) and runs `main`
//        lll c FILE OUT.c               checks everything (with proofs, like `lean -c`) and emits C for `lllc`
//        lll prelude                    only checks the prelude
//        lll core FILE                  checks declarations in core syntax, after the prelude
//        lll export FILE.ndjson         checks a Lean environment exported by `leanexport` (Lean's own declarations)
//        lll olean MODULE...            checks the modules (names found in LEAN_PATH, or .olean files) and their imports
//
// The subset: `def` with parameters and equations (`| p, q => e`), `theorem name : a = b := by decide [+kernel]
// | by rfl | rfl`, the types Nat, Bool, List T and IO Unit, `if`, `match`, `do` with `IO.println (toString e)`.

mod axioms;
mod codegen;
mod elab;
mod export;
mod inductive;
mod interp;
mod kernel;
mod kparse;
mod leanprim;
mod leanrt;
mod lex;
// Rattle reads src/limbs.rt, with its contracts; rustc reads the same code without them.
#[cfg_attr(not(feature = "rattle"), path = "plain/limbs.rs")]
mod limbs;
mod machine;
mod nat;
mod olean;
mod prelude;
mod primitive;
mod syntax;

use lex::lex;
use syntax::Parser;

fn load_prelude() -> Result<kernel::Env, String> {
    let mut env = kernel::Env::new();
    env.trusted = true;
    // lll's own prelude is part of lll: its `String` is an axiom, and its literals are taken as they are
    env.lits_ok.set(kernel::LIT_NAT | kernel::LIT_BYTES | kernel::LIT_STR);
    let r = kparse::load(&mut env, prelude::PRELUDE);
    env.trusted = false;
    r?;
    // every operation the prelude defines must be computed natively, so must have passed `primitive.rs`
    for op in kernel::NAT_OPS {
        let ok = match env.find(op) {
            Some(c) => env.nat_ops.iter().any(|(x, _)| *x == c),
            None => true,
        };
        if !ok {
            return Err(format!("prelude: `{}` is not the standard operation", op));
        }
    }
    Ok(env)
}

// Elaborates and checks the declarations in file order; returns how many definitions and theorems passed.
fn check(prog: &syntax::Program, proofs: bool) -> Result<(usize, usize), String> {
    let mut env = load_prelude()?;
    let mut el = elab::Elab::new(&mut env)?;
    let (mut i, mut j) = (0, 0);
    while i < prog.funcs.len() || j < prog.thms.len() {
        let def_first = j == prog.thms.len() || (i < prog.funcs.len() && prog.funcs[i].line < prog.thms[j].line);
        if def_first {
            el.def(&prog.funcs[i])?;
            i += 1;
        } else {
            if proofs {
                el.theorem(&prog.thms[j])?;
            }
            j += 1;
        }
    }
    Ok((prog.funcs.len(), if proofs { prog.thms.len() } else { 0 }))
}

fn parse(src: &str) -> Result<syntax::Program, String> {
    let toks = lex(src)?;
    let mut parser = Parser { toks, pos: 0, stop_col: 0 };
    parser.program()
}

// `lll c`: the kernel checks everything (theorems included) before any code is emitted.
fn emit_c(src: &str, out: &str) -> Result<(), String> {
    let prog = parse(src)?;
    check(&prog, true)?;
    let c = codegen::emit(&prog)?;
    std::fs::write(out, c.as_bytes()).map_err(|_| format!("could not write {}", out))
}

fn drive(mode: &str, src: &str, no_proofs: bool) -> Result<(), String> {
    let prog = parse(src)?;
    if mode == "check" {
        let (d, t) = check(&prog, !no_proofs)?;
        println!("ok: {} definitions checked, {} theorems proved", d, t);
        Ok(())
    } else if mode == "run" {
        check(&prog, true)?;
        let ir = interp::compile(&prog)?;
        interp::run_main(&prog, &ir)
    } else {
        Err(format!("unknown mode `{}`", mode))
    }
}

fn fail(e: String) -> ! {
    eprintln!("error: {}", e);
    std::process::exit(1);
}

// The kernel recurses on terms, which can be deep (long application spines, nested lets, proofs built by tactics), so
// it runs on a large stack; the pages are only used as needed.
pub const STACK_SIZE: usize = 1 << 30;

fn main() {
    match std::thread::Builder::new().stack_size(STACK_SIZE).spawn(run) {
        Ok(h) => {
            if h.join().is_err() {
                std::process::exit(101);
            }
        }
        Err(_) => run(),
    }
}

fn run() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1].as_str() == "prelude" {
        match load_prelude() {
            Ok(env) => println!("ok: prelude with {} constants", env.consts.len()),
            Err(e) => fail(e),
        }
        return;
    }
    if args.len() < 3 {
        eprintln!("usage: lll check|run FILE [--no-proofs] | lll c FILE OUT.c | lll core FILE | lll export FILE.ndjson [-j N] [--axioms [NAME...]] | lll olean MODULE... [-j N] [--axioms [NAME...]] | lll prelude");
        std::process::exit(2);
    }
    if args[1].as_str() == "export" || args[1].as_str() == "olean" {
        let export = args[1].as_str() == "export";
        let usage = if export {
            "usage: lll export FILE.ndjson [-j N] [--axioms [NAME...]], N >= 1"
        } else {
            "usage: lll olean MODULE|FILE.olean... [-j N] [--axioms [NAME...]], N >= 1 (modules are found in LEAN_PATH)"
        };
        let mut jobs = 1;
        let mut axioms = None;
        let mut targets = vec![args[2].clone()];
        let mut i = 3;
        while i < args.len() {
            if args[i].as_str() == "-j" && axioms.is_none() {
                jobs = match args.get(i + 1).and_then(|n| n.parse::<usize>().ok()) {
                    Some(n) if n >= 1 => n,
                    _ => fail(usage.to_string()),
                };
                i += 2;
            } else if args[i].as_str() == "--axioms" && axioms.is_none() {
                axioms = Some(args[i + 1..].to_vec());
                break;
            } else if !export && !args[i].starts_with('-') {
                targets.push(args[i].clone());
                i += 1;
            } else {
                fail(usage.to_string());
            }
        }
        if targets[0].starts_with('-') {
            fail(usage.to_string());
        }
        let r = if export {
            export::check_file(args[2].as_str(), jobs, axioms)
        } else {
            olean::check(targets, jobs, axioms)
        };
        match r {
            Ok((n, report)) => {
                println!("ok: {} declarations checked", n);
                if !report.is_empty() {
                    println!("{}", report);
                }
            }
            Err(e) => fail(e),
        }
        return;
    }
    if args[1].as_str() == "run" && args[2].as_str() == "--primitives" && args.len() == 4 {
        if let Err(e) = leanrt::list_primitives(args[3].as_str()) {
            fail(e);
        }
        return;
    }
    if args[1].as_str() == "run" && args[2].as_str() == "--ir" && args.len() >= 4 {
        if let Err(e) = leanrt::show_ir(args[3].as_str(), &args[4..]) {
            fail(e);
        }
        return;
    }
    if args[1].as_str() == "run" && !args[2].ends_with(".lean") {
        match leanrt::run_main(args[2].as_str(), args[3..].to_vec()) {
            Ok(code) => std::process::exit(code),
            Err(e) => fail(e),
        }
    }
    let src = match std::fs::read_to_string(args[2].as_str()) {
        Ok(s) => s,
        Err(_) => fail(format!("could not read {}", args[2])),
    };
    if args[1].as_str() == "core" {
        match load_prelude().and_then(|mut env| kparse::load(&mut env, src.as_str()).map(|_| env)) {
            Ok(env) => println!("ok: {} constants", env.consts.len()),
            Err(e) => fail(e),
        }
        return;
    }
    if args[1].as_str() == "c" {
        if args.len() != 4 {
            fail("usage: lll c FILE OUT.c".to_string());
        }
        if let Err(e) = emit_c(src.as_str(), args[3].as_str()) {
            fail(e);
        }
        return;
    }
    let no_proofs = args.len() > 3 && args[3].as_str() == "--no-proofs";
    if let Err(e) = drive(args[1].as_str(), src.as_str(), no_proofs) {
        fail(e);
    }
}
