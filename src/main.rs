// lll (lean-like-language): um subconjunto do Lean 4, escrito em Rattle (dialeto Rust).
//
// Pipeline, como no Lean: léxico -> parser -> elaborador (tipos, casamento de padrões para casesOn, recursão
// estrutural para brecOn, `decide` para of_decide_eq_true) -> kernel de tipos dependentes, que checa cada definição
// e cada prova -> compilação para IR -> interpretador (`lll run`, como `lean --run`).
//
// Uso: lll check ARQUIVO [--no-proofs]   elabora e checa tudo no kernel (sem os teoremas com --no-proofs)
//      lll run ARQUIVO                   checa como `lean --run` (inclusive os teoremas) e executa `main`
//      lll c ARQUIVO SAIDA.c             checa tudo (com as provas, como `lean -c`) e gera C para o `lllc`
//      lll prelude                       só checa o prelúdio
//      lll core ARQUIVO                  checa declarações na sintaxe core, depois do prelúdio
//
// O subconjunto: `def` com parâmetros e equações (`| p, q => e`), `theorem nome : a = b := by decide [+kernel]
// | by rfl | rfl`, os tipos Nat, Bool, List T e IO Unit, `if`, `match`, `do` com `IO.println (toString e)`.

mod codegen;
mod elab;
mod interp;
mod kernel;
mod kparse;
mod lex;
mod machine;
mod nat;
mod prelude;
mod syntax;

use lex::lex;
use syntax::Parser;

fn load_prelude() -> Result<kernel::Env, String> {
    let mut env = kernel::Env::new();
    kparse::load(&mut env, prelude::PRELUDE)?;
    Ok(env)
}

// Elabora e checa as declarações na ordem do arquivo; devolve quantas definições e teoremas passaram.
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

// `lll c`: o kernel checa tudo (inclusive os teoremas) antes de qualquer código ser gerado.
fn emit_c(src: &str, out: &str) -> Result<(), String> {
    let prog = parse(src)?;
    check(&prog, true)?;
    let c = codegen::emit(&prog)?;
    std::fs::write(out, c.as_bytes()).map_err(|_| format!("não consegui escrever {}", out))
}

fn drive(mode: &str, src: &str, no_proofs: bool) -> Result<(), String> {
    let prog = parse(src)?;
    if mode == "check" {
        let (d, t) = check(&prog, !no_proofs)?;
        println!("ok: {} definições checadas, {} teoremas provados", d, t);
        Ok(())
    } else if mode == "run" {
        check(&prog, true)?;
        let ir = interp::compile(&prog)?;
        interp::run_main(&prog, &ir)
    } else {
        Err(format!("modo desconhecido `{}`", mode))
    }
}

fn fail(e: String) -> ! {
    eprintln!("erro: {}", e);
    std::process::exit(1);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1].as_str() == "prelude" {
        match load_prelude() {
            Ok(env) => println!("ok: prelúdio com {} constantes", env.consts.len()),
            Err(e) => fail(e),
        }
        return;
    }
    if args.len() < 3 {
        eprintln!("uso: lll check|run ARQUIVO [--no-proofs] | lll c ARQUIVO SAIDA.c | lll core ARQUIVO | lll prelude");
        std::process::exit(2);
    }
    let src = match std::fs::read_to_string(args[2].as_str()) {
        Ok(s) => s,
        Err(_) => fail(format!("não consegui ler {}", args[2])),
    };
    if args[1].as_str() == "core" {
        match load_prelude().and_then(|mut env| kparse::load(&mut env, src.as_str()).map(|_| env)) {
            Ok(env) => println!("ok: {} constantes", env.consts.len()),
            Err(e) => fail(e),
        }
        return;
    }
    if args[1].as_str() == "c" {
        if args.len() != 4 {
            fail("uso: lll c ARQUIVO SAIDA.c".to_string());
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
