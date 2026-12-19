// Caminho rápido do kernel para igualdade de termos fechados: uma máquina de Krivine preguiçosa (call-by-need).
//
// O kernel reduz por substituição: cada β instancia o corpo, recriando o termo, e o cache de whnf faz o papel de
// memoização, guardando todo termo intermediário. Para termos fechados (as provas por `decide`), esta máquina
// avalia com ambientes e thunks memoizados, sem substituir nada, como a redução preguiçosa do Coq (CClosure) e os
// verificadores por NbE (smalltt). Um argumento é avaliado no máximo uma vez, e as tabelas `below` da `brecOn` são
// compartilhadas de graça. A continuação fica numa pilha explícita no heap, então a profundidade da recursão é
// limitada pela memória, não pela pilha nativa.
//
// Ela faz as mesmas reduções do kernel: δ (definições), β, ι (recursores, inclusive sobre literais Nat), projeção,
// ζ (let) e as operações de Nat em literais (as mesmas extensões do kernel). Cada definição é compilada uma vez
// para `C`, com as constantes resolvidas e cada subtermo fechado virando um thunk compartilhado: um termo fechado
// tem sempre o mesmo valor, então ele é avaliado no máximo uma vez por verificação.
//
// Correção: a máquina responde "iguais" só quando os dois lados reduzem ao mesmo literal, ou ao mesmo construtor
// sem parâmetros com argumentos recursivamente iguais: congruência sobre reduções válidas. Responde "diferentes"
// só quando reduzem a literais diferentes, ou a construtores diferentes de um tipo que não é `Prop` (em `Prop`, a
// irrelevância de provas iguala quaisquer dois). Em qualquer outro caso ela desiste (`Err`), e quem decide é o
// kernel normal: tipos, λ como dado, construtores com parâmetros, axiomas, teoremas, termo travado.

use crate::kernel::*;
use crate::nat::Nat;
use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;

// Código compilado: um termo do kernel com os argumentos separados e os subtermos fechados já compartilhados.
enum C {
    Var(u32),
    Shared(Th),
    Lam(Rc<C>),
    Let(Rc<C>, Rc<C>),
    App(Rc<C>, Vec<Rc<C>>),
    Proj(u32, u32, Rc<C>), // estrutura, campo, valor
    Stuck, // Sort, Pi, FVar: não são dados
}

#[derive(Clone)]
enum Val {
    Lit(Nat),
    Ctor(u32, Rc<Vec<Th>>),                // construtor com todos os argumentos (parâmetros e campos)
    Clo(Rc<C>, Env),                       // corpo de um λ e o ambiente dele
    Pap(u32, Rc<Vec<Level>>, Rc<Vec<Th>>), // construtor, recursor ou operação de Nat esperando argumentos
}

enum Ts {
    Todo(Rc<C>, Env),
    Const(u32, Rc<Vec<Level>>), // o valor de uma constante, compilado quando for pedido
    Busy,                       // em avaliação: reentrar seria um ciclo
    Done(Val),
}

type Th = Rc<Cell<Ts>>;

// Um quadro do ambiente: os argumentos de uma aplicação, o último é a variável 0.
struct Node {
    ths: Vec<Th>,
    next: Env,
}

type Env = Option<Rc<Node>>;

type R<T> = Result<T, ()>;

fn push(env: &Env, ths: Vec<Th>) -> Env {
    Some(Rc::new(Node { ths, next: env.clone() }))
}

fn lookup(env: &Env, i: u32) -> R<Th> {
    let mut cur = env;
    let mut k = i as usize;
    loop {
        match cur {
            Some(n) => {
                let len = n.ths.len();
                if k < len {
                    return Ok(n.ths[len - 1 - k].clone());
                }
                k -= len;
                cur = &n.next;
            }
            None => return Err(()),
        }
    }
}

fn thunk(t: Ts) -> Th {
    Rc::new(Cell::new(t))
}

type Env0 = crate::kernel::Env;

struct Machine<'a> {
    env: &'a Env0,
    consts: HashMap<u32, Vec<(Rc<Vec<Level>>, Th)>>, // por constante e universos: o thunk do valor
    rules: Vec<Vec<(u32, Rc<Vec<Level>>, Rc<C>)>>, // por recursor: (construtor, universos, regra compilada)
    stack: Vec<Frame>,
}

// O que fazer com o valor que acabou de ser calculado.
enum Frame {
    Update(Th),                          // guardar no thunk (call-by-need)
    Args(Vec<Th>),                       // aplicar a estes argumentos
    Proj(u32, u32),                      // projetar o campo (estrutura, campo)
    Succ,                                // Nat.succ do literal
    Rec(u32, Rc<Vec<Level>>, Vec<Th>),   // ι do recursor com esta premissa maior
    NatX(u32, Th),                       // primeiro operando de uma operação de Nat; o segundo vem depois
    NatY(u32, Nat),                      // segundo operando
}

enum St {
    Eval(Rc<C>, Env),
    Force(Th),
    Ret(Val),
}

impl<'a> Machine<'a> {
    fn compile(&mut self, e: &E) -> Rc<C> {
        Rc::new(match &e.k {
            K::BVar(i) => C::Var(*i),
            K::Lam(_, b) => C::Lam(self.compile(b)),
            K::Let(_, v, b) => C::Let(self.compile_arg(v), self.compile(b)),
            K::App(_, _) => {
                let mut args: Vec<Rc<C>> = Vec::new();
                let mut h = e;
                while let K::App(f, a) = &h.k {
                    args.push(self.compile_arg(a));
                    h = f;
                }
                args.reverse();
                C::App(self.compile_arg(h), args)
            }
            K::Proj(st, i, x) => C::Proj(*st, *i, self.compile(x)),
            K::Lit(n) => C::Shared(thunk(Ts::Done(Val::Lit(n.clone())))),
            K::Const(c, ls) => C::Shared(self.const_thunk(*c, ls)),
            _ => C::Stuck,
        })
    }

    // Um subtermo fechado vira um thunk compartilhado por todas as avaliações deste código.
    fn compile_arg(&mut self, e: &E) -> Rc<C> {
        let shareable = e.lbr == 0 && matches!(e.k, K::App(_, _) | K::Let(_, _, _) | K::Proj(_, _, _) | K::Lam(_, _));
        if !shareable {
            return self.compile(e);
        }
        let c = self.compile(e);
        Rc::new(C::Shared(match &*c {
            C::Lam(b) => thunk(Ts::Done(Val::Clo(b.clone(), None))),
            _ => thunk(Ts::Todo(c, None)),
        }))
    }

    fn const_thunk(&mut self, c: u32, ls: &Rc<Vec<Level>>) -> Th {
        let list = match self.consts.get_mut(&c) {
            Some(list) => list,
            None => {
                self.consts.insert(c, Vec::new());
                match self.consts.get_mut(&c) {
                    Some(list) => list,
                    None => return thunk(Ts::Const(c, ls.clone())),
                }
            }
        };
        for (l, th) in list.iter() {
            if Rc::ptr_eq(l, ls) || **l == **ls {
                return th.clone();
            }
        }
        let th = thunk(Ts::Const(c, ls.clone()));
        list.push((ls.clone(), th.clone()));
        th
    }

    fn delay(&mut self, a: &Rc<C>, env: &Env) -> R<Th> {
        match &**a {
            C::Var(i) => lookup(env, *i),
            C::Shared(th) => Ok(th.clone()),
            _ => Ok(thunk(Ts::Todo(a.clone(), env.clone()))),
        }
    }

    // O laço da máquina: a continuação fica em `self.stack` (no heap), então a profundidade da avaliação não
    // depende da pilha nativa. Volta quando a pilha retorna à altura em que começou.
    fn run(&mut self, start: St) -> R<Val> {
        let base = self.stack.len();
        let mut st = start;
        loop {
            st = match st {
                St::Eval(t, env) => self.step(&t, &env)?,
                St::Force(th) => match th.replace(Ts::Busy) {
                    Ts::Done(v) => {
                        let _ = th.replace(Ts::Done(v.clone()));
                        St::Ret(v)
                    }
                    Ts::Todo(t, env) => {
                        self.stack.push(Frame::Update(th));
                        St::Eval(t, env)
                    }
                    Ts::Const(c, ls) => {
                        self.stack.push(Frame::Update(th));
                        self.constant(c, &ls)?
                    }
                    Ts::Busy => return Err(()), // reentrar seria um ciclo
                },
                St::Ret(v) => {
                    if self.stack.len() == base {
                        return Ok(v);
                    }
                    let fr = match self.stack.pop() {
                        Some(fr) => fr,
                        None => return Err(()),
                    };
                    match fr {
                        Frame::Update(th) => {
                            let _ = th.replace(Ts::Done(v.clone()));
                            St::Ret(v)
                        }
                        Frame::Args(args) => self.apply(v, args)?,
                        Frame::Proj(sid, i) => self.proj(sid, i, v)?,
                        Frame::Succ => match v {
                            Val::Lit(n) => St::Ret(Val::Lit(n.succ())),
                            _ => return Err(()),
                        },
                        Frame::Rec(c, ls, args) => self.iota(c, &ls, args, v)?,
                        Frame::NatX(op, y) => match v {
                            Val::Lit(x) => {
                                self.stack.push(Frame::NatY(op, x));
                                St::Force(y)
                            }
                            _ => return Err(()),
                        },
                        Frame::NatY(op, x) => match v {
                            Val::Lit(y) => St::Ret(self.nat(op, &x, &y)),
                            _ => return Err(()),
                        },
                    }
                }
            };
        }
    }

    fn step(&mut self, t: &Rc<C>, env: &Env) -> R<St> {
        Ok(match &**t {
            C::Var(i) => St::Force(lookup(env, *i)?),
            C::Shared(th) => St::Force(th.clone()),
            C::Lam(b) => St::Ret(Val::Clo(b.clone(), env.clone())),
            C::Let(v, b) => {
                let th = self.delay(v, env)?;
                St::Eval(b.clone(), push(env, vec![th]))
            }
            C::App(h, args) => {
                let mut ths: Vec<Th> = Vec::with_capacity(args.len());
                for a in args.iter() {
                    ths.push(self.delay(a, env)?);
                }
                self.stack.push(Frame::Args(ths));
                St::Eval(h.clone(), env.clone())
            }
            C::Proj(sid, i, x) => {
                self.stack.push(Frame::Proj(*sid, *i));
                St::Eval(x.clone(), env.clone())
            }
            C::Stuck => return Err(()),
        })
    }

    fn proj(&mut self, sid: u32, i: u32, v: Val) -> R<St> {
        match v {
            Val::Ctor(c, args) => {
                let np = match &self.env.consts[c as usize].kind {
                    Kind::Ctor(ind, _, np, _) => {
                        if *ind != sid {
                            return Err(());
                        }
                        *np
                    }
                    _ => return Err(()),
                };
                match args.get(np + i as usize) {
                    Some(th) => Ok(St::Force(th.clone())),
                    None => Err(()),
                }
            }
            _ => Err(()),
        }
    }

    // Aplica `f` aos `args`: λs seguidos viram um só quadro do ambiente, e um construtor, recursor ou operação
    // de Nat dispara assim que tem todos os argumentos. O que sobrar é aplicado ao resultado.
    fn apply(&mut self, f: Val, mut args: Vec<Th>) -> R<St> {
        let n = args.len();
        match f {
            Val::Clo(b0, env0) => {
                let mut k = 1;
                let mut b = &b0;
                while k < n {
                    match &**b {
                        C::Lam(b2) => {
                            k += 1;
                            b = b2;
                        }
                        _ => break,
                    }
                }
                if k < n {
                    let rest = args.split_off(k);
                    self.stack.push(Frame::Args(rest));
                }
                Ok(St::Eval(b.clone(), push(&env0, args)))
            }
            Val::Pap(c, ls, pargs) => {
                let arity = self.arity(c);
                let mut full: Vec<Th> = if pargs.is_empty() {
                    args
                } else {
                    let mut v: Vec<Th> = Vec::with_capacity(pargs.len() + n);
                    v.extend(pargs.iter().cloned());
                    v.extend(args.into_iter());
                    v
                };
                if full.len() < arity {
                    return Ok(St::Ret(Val::Pap(c, ls, Rc::new(full))));
                }
                if full.len() > arity {
                    let rest = full.split_off(arity);
                    self.stack.push(Frame::Args(rest));
                }
                self.fire(c, &ls, full)
            }
            _ => Err(()),
        }
    }

    fn nat_op(&self, c: u32) -> Option<u32> {
        for (cc, o) in self.env.nat_ops.iter() {
            if *cc == c {
                return Some(*o);
            }
        }
        None
    }

    fn constant(&mut self, c: u32, ls: &Rc<Vec<Level>>) -> R<St> {
        let env = self.env;
        Ok(match &env.consts[c as usize].kind {
            Kind::Defn(v, _) => {
                if self.nat_op(c).is_some() {
                    return Ok(St::Ret(Val::Pap(c, ls.clone(), Rc::new(Vec::new()))));
                }
                let body = if ls.is_empty() || !v.lp { v.clone() } else { inst_lparams(v, ls) };
                St::Eval(self.compile(&body), None)
            }
            Kind::Ctor(_, _, np, nf) => {
                if c == env.nat_zero {
                    St::Ret(Val::Lit(Nat::zero()))
                } else if np + nf == 0 {
                    St::Ret(Val::Ctor(c, Rc::new(Vec::new())))
                } else {
                    St::Ret(Val::Pap(c, ls.clone(), Rc::new(Vec::new())))
                }
            }
            Kind::Rec(_, _, _, _, _) => St::Ret(Val::Pap(c, ls.clone(), Rc::new(Vec::new()))),
            _ => return Err(()), // axiomas, teoremas e tipos: o kernel normal cuida
        })
    }

    fn arity(&self, c: u32) -> usize {
        match &self.env.consts[c as usize].kind {
            Kind::Ctor(_, _, np, nf) => np + nf,
            Kind::Rec(_, np, ni, nm, _) => np + 1 + nm + ni + 1,
            _ => 2, // operações binárias de Nat
        }
    }

    fn fire(&mut self, c: u32, ls: &Rc<Vec<Level>>, args: Vec<Th>) -> R<St> {
        let env = self.env;
        match &env.consts[c as usize].kind {
            Kind::Ctor(_, _, _, _) => {
                if c == env.nat_succ {
                    self.stack.push(Frame::Succ);
                    return Ok(St::Force(args[0].clone()));
                }
                Ok(St::Ret(Val::Ctor(c, Rc::new(args))))
            }
            Kind::Rec(_, np, ni, nm, _) => {
                let major = args[np + 1 + nm + ni].clone();
                self.stack.push(Frame::Rec(c, ls.clone(), args));
                Ok(St::Force(major))
            }
            _ => match self.nat_op(c) {
                Some(op) => {
                    self.stack.push(Frame::NatX(op, args[1].clone()));
                    Ok(St::Force(args[0].clone()))
                }
                None => Err(()),
            },
        }
    }

    fn nat(&self, op: u32, x: &Nat, y: &Nat) -> Val {
        let env = self.env;
        let b = |t: bool| Val::Ctor(if t { env.bool_true } else { env.bool_false }, Rc::new(Vec::new()));
        match op {
            0 => Val::Lit(x.add(y)),
            1 => Val::Lit(x.sub(y)),
            2 => Val::Lit(x.mul(y)),
            3 => Val::Lit(x.div(y)),
            4 => Val::Lit(x.rem(y)),
            5 => b(x.eq(y)),
            _ => b(x.le(y)),
        }
    }

    // ι: o recursor `c` com a premissa maior já avaliada para `major`.
    fn iota(&mut self, c: u32, ls: &Rc<Vec<Level>>, args: Vec<Th>, major: Val) -> R<St> {
        let env = self.env;
        let (ind, np, nm, rules) = match &env.consts[c as usize].kind {
            Kind::Rec(ind, np, _, nm, rules) => (*ind, *np, *nm, rules),
            _ => return Err(()),
        };
        // os argumentos da regra: parâmetros, motivo, menores e os campos do construtor
        let mut all: Vec<Th> = Vec::with_capacity(np + 1 + nm + 2);
        all.extend(args[..np + 1 + nm].iter().cloned());
        let cidx: usize = match major {
            Val::Lit(n) => {
                if ind != env.nat {
                    return Err(());
                }
                if n.is_zero() {
                    0
                } else {
                    all.push(thunk(Ts::Done(Val::Lit(n.pred()))));
                    1
                }
            }
            Val::Ctor(cc, cargs) => match &env.consts[cc as usize].kind {
                Kind::Ctor(ci, idx, cnp, _) => {
                    if *ci != ind || cargs.len() < *cnp {
                        return Err(());
                    }
                    all.extend(cargs[*cnp..].iter().cloned());
                    *idx
                }
                _ => return Err(()),
            },
            _ => return Err(()),
        };
        let rule = match rules.get(cidx) {
            Some(r) => r,
            None => return Err(()),
        };
        if all.len() != np + 1 + nm + rule.nfields {
            return Err(());
        }
        let mut found: Option<Rc<C>> = None;
        for (ci, l, code) in self.rules[c as usize].iter() {
            if *ci == cidx as u32 && (Rc::ptr_eq(l, ls) || **l == **ls) {
                found = Some(code.clone());
                break;
            }
        }
        let code = match found {
            Some(code) => code,
            None => {
                let rhs = if ls.is_empty() || !rule.rhs.lp { rule.rhs.clone() } else { inst_lparams(&rule.rhs, ls) };
                let code = self.compile(&rhs);
                self.rules[c as usize].push((cidx as u32, ls.clone(), code.clone()));
                code
            }
        };
        self.stack.push(Frame::Args(all));
        Ok(St::Eval(code, None))
    }

    // Os dois valores são o mesmo dado de primeira ordem? `true` só com certeza; o resto é `Err` ou `false`.
    fn same(&mut self, a: Val, b: Val) -> R<bool> {
        let mut work: Vec<(Th, Th)> = Vec::new();
        let mut x = a;
        let mut y = b;
        loop {
            match (x, y) {
                (Val::Lit(p), Val::Lit(q)) => {
                    if !p.eq(&q) {
                        return Ok(false);
                    }
                }
                (Val::Ctor(c, xs), Val::Ctor(d, ys)) => {
                    if c != d || xs.len() != ys.len() {
                        return Ok(false);
                    }
                    match &self.env.consts[c as usize].kind {
                        Kind::Ctor(_, _, 0, _) => {}
                        _ => return Err(()), // com parâmetros (tipos): o kernel normal compara
                    }
                    let mut i = 0;
                    while i < xs.len() {
                        work.push((xs[i].clone(), ys[i].clone()));
                        i += 1;
                    }
                }
                _ => return Err(()),
            }
            match work.pop() {
                Some((p, q)) => {
                    x = self.run(St::Force(p))?;
                    y = self.run(St::Force(q))?;
                }
                None => return Ok(true),
            }
        }
    }
}

impl<'a> Machine<'a> {
    // O indutivo vive em `Type`, nunca em `Prop`? Só nesse caso construtores diferentes provam que dois termos
    // são diferentes: em `Prop` a irrelevância de provas iguala quaisquer dois.
    fn in_type(&self, ind: u32) -> bool {
        let mut t = &self.env.consts[ind as usize].ty;
        while let K::Pi(_, b) = &t.k {
            t = b;
        }
        match &t.k {
            K::Sort(l) => level_never_zero(l),
            _ => false,
        }
    }

    fn ind_of(&self, c: u32) -> Option<u32> {
        match &self.env.consts[c as usize].kind {
            Kind::Ctor(ind, _, _, _) => Some(*ind),
            _ => None,
        }
    }
}

// `a` e `b` são fechados (sem variáveis livres, ligadas soltas ou universos abertos).
// `Some(true)`: os dois reduzem ao mesmo dado. `Some(false)`: reduzem a literais diferentes, ou a construtores
// diferentes de um tipo que não é `Prop`, e o kernel chegaria à mesma resposta. `None`: não sei, quem decide é o
// kernel normal.
pub fn closed_def_eq(env: &Env0, a: &E, b: &E) -> Option<bool> {
    let mut rules = Vec::with_capacity(env.consts.len());
    rules.resize_with(env.consts.len(), Vec::new);
    let mut m = Machine { env, consts: HashMap::new(), rules, stack: Vec::new() };
    let ca = m.compile(a);
    let cb = m.compile(b);
    let x = match m.run(St::Eval(ca, None)) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let y = match m.run(St::Eval(cb, None)) {
        Ok(v) => v,
        Err(_) => return None,
    };
    match (&x, &y) {
        (Val::Lit(p), Val::Lit(q)) => return Some(p.eq(q)),
        (Val::Ctor(c, _), Val::Ctor(d, _)) => {
            if c != d {
                let (ic, id) = (m.ind_of(*c), m.ind_of(*d));
                if let (Some(ic), Some(id)) = (ic, id) {
                    if ic == id && m.in_type(ic) {
                        return Some(false);
                    }
                }
                return None;
            }
        }
        _ => {}
    }
    match m.same(x, y) {
        Ok(true) => Some(true),
        _ => None,
    }
}
