// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// The interpreter behind `lll run` (the equivalent of `lean --run`): compiles the AST to a slot-based IR and executes it.

use crate::nat::Nat;
use crate::syntax::*;
use std::rc::Rc;

const NONE: usize = usize::MAX;

// ------------------------------------------------------------------------------------------ values

#[derive(Clone)]
enum Value {
    Nat(Nat),
    Bool(bool),
    Nil,
    Cons(Rc<Cell>),
    Str(String),
    Unit,
}

struct Cell {
    head: Value,
    tail: Value,
}

fn val_eq(a: &Value, b: &Value) -> bool {
    let mut x = a;
    let mut y = b;
    loop {
        match (x, y) {
            (Value::Nat(p), Value::Nat(q)) => return p.eq(q),
            (Value::Bool(p), Value::Bool(q)) => return *p == *q,
            (Value::Nil, Value::Nil) => return true,
            (Value::Cons(c), Value::Cons(d)) => {
                if !val_eq(&c.head, &d.head) {
                    return false;
                }
                x = &c.tail;
                y = &d.tail;
            }
            _ => return false,
        }
    }
}

fn show(v: &Value) -> String {
    match v {
        Value::Nat(n) => n.to_decimal(),
        Value::Bool(b) => {
            if *b {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        Value::Str(s) => s.clone(),
        Value::Unit => "()".to_string(),
        _ => {
            let mut s = "[".to_string();
            let mut x = v;
            let mut first = true;
            while let Value::Cons(c) = x {
                if !first {
                    s.push_str(", ");
                }
                s.push_str(show(&c.head).as_str());
                first = false;
                x = &c.tail;
            }
            s.push(']');
            s
        }
    }
}

fn as_bool(v: &Value) -> Result<bool, String> {
    match v {
        Value::Bool(b) => Ok(*b),
        _ => Err("expected a Bool".to_string()),
    }
}

fn arith(op: Op, x: &Value, y: &Value) -> Result<Value, String> {
    if op == Op::Eq {
        return Ok(Value::Bool(val_eq(x, y)));
    }
    if op == Op::Ne {
        return Ok(Value::Bool(!val_eq(x, y)));
    }
    let (a, b) = match (x, y) {
        (Value::Nat(a), Value::Nat(b)) => (a, b),
        _ => return Err("arithmetic on something that is not a Nat".to_string()),
    };
    match op {
        Op::Add => Ok(Value::Nat(a.add(b))),
        Op::Sub => Ok(Value::Nat(a.sub(b))),
        Op::Mul => Ok(Value::Nat(a.mul(b))),
        Op::Div => Ok(Value::Nat(a.div(b))),
        Op::Mod => Ok(Value::Nat(a.rem(b))),
        Op::Le => Ok(Value::Bool(a.le(b))),
        Op::Lt => Ok(Value::Bool(!b.le(a))),
        Op::Ge => Ok(Value::Bool(b.le(a))),
        Op::Gt => Ok(Value::Bool(!a.le(b))),
        _ => Err("unexpected operator".to_string()),
    }
}

// ------------------------------------------------------------------------------- compilation to IR

enum Ir {
    Nat(Nat),
    Bool(bool),
    Nil,
    Local(usize),
    Call(usize, Vec<Ir>),
    Cons(Box<Ir>, Box<Ir>),
    Bin(Op, Box<Ir>, Box<Ir>),
    Not(Box<Ir>),
    If(Box<Ir>, Box<Ir>, Box<Ir>),
    Match(Vec<Ir>, Vec<IrArm>),
    ToString(Box<Ir>),
    Println(Box<Ir>),
    Seq(Vec<Ir>),
}

struct IrArm {
    pats: Vec<IrPat>,
    body: Ir,
}

enum IrPat {
    Any,
    Bind(usize),
    Nat(u64),
    Succ(usize, u64), // slot (or NONE) and k
    Nil,
    Cons(Box<IrPat>, Box<IrPat>),
    Bool(bool),
}

pub struct IrFunc {
    nslots: usize,
    body: Ir,
}

struct Compiler<'a> {
    funcs: &'a [Func],
    scope: Vec<(String, usize)>,
    next: usize,
    max: usize,
}

impl<'a> Compiler<'a> {
    fn bind(&mut self, n: &str) -> usize {
        let s = self.next;
        self.next += 1;
        if self.next > self.max {
            self.max = self.next;
        }
        self.scope.push((n.to_string(), s));
        s
    }

    fn pat(&mut self, p: &Pat) -> IrPat {
        match p {
            Pat::Wild => IrPat::Any,
            Pat::Var(v) => IrPat::Bind(self.bind(v.as_str())),
            Pat::Num(k) => IrPat::Nat(*k),
            Pat::Succ(v, k) => {
                let s = if v.as_str() == "_" { NONE } else { self.bind(v.as_str()) };
                IrPat::Succ(s, *k)
            }
            Pat::Nil => IrPat::Nil,
            Pat::Cons(h, t) => {
                let hp = self.pat(h);
                let tp = self.pat(t);
                IrPat::Cons(Box::new(hp), Box::new(tp))
            }
            Pat::Bool(b) => IrPat::Bool(*b),
        }
    }

    fn boxed(&mut self, e: &Expr) -> Result<Box<Ir>, String> {
        Ok(Box::new(self.expr(e)?))
    }

    fn expr(&mut self, e: &Expr) -> Result<Ir, String> {
        match e {
            Expr::Num(n) => Ok(Ir::Nat(Nat::Small(*n))),
            Expr::BigNum(d) => Ok(Ir::Nat(Nat::from_decimal(d.as_str()))),
            Expr::Bool(b) => Ok(Ir::Bool(*b)),
            Expr::Nil => Ok(Ir::Nil),
            Expr::Cons(h, t) => Ok(Ir::Cons(self.boxed(h)?, self.boxed(t)?)),
            Expr::Bin(op, a, b) => Ok(Ir::Bin(*op, self.boxed(a)?, self.boxed(b)?)),
            Expr::Not(a) => Ok(Ir::Not(self.boxed(a)?)),
            Expr::If(c, t, f) => Ok(Ir::If(self.boxed(c)?, self.boxed(t)?, self.boxed(f)?)),
            Expr::Do(stmts) => {
                let mut out = Vec::new();
                for s in stmts {
                    out.push(self.expr(s)?);
                }
                Ok(Ir::Seq(out))
            }
            Expr::App(name, args) => {
                if args.is_empty() {
                    let mut i = self.scope.len();
                    while i > 0 {
                        i -= 1;
                        if self.scope[i].0.as_str() == name.as_str() {
                            return Ok(Ir::Local(self.scope[i].1));
                        }
                    }
                }
                if name.as_str() == "toString" {
                    return Ok(Ir::ToString(self.boxed(&args[0])?));
                }
                if name.as_str() == "IO.println" {
                    return Ok(Ir::Println(self.boxed(&args[0])?));
                }
                let funcs = self.funcs;
                let mut idx = NONE;
                let mut i = 0;
                while i < funcs.len() {
                    if funcs[i].name.as_str() == name.as_str() {
                        idx = i;
                    }
                    i += 1;
                }
                if idx == NONE {
                    return Err(format!("unknown name `{}`", name));
                }
                let mut out = Vec::new();
                for a in args {
                    out.push(self.expr(a)?);
                }
                Ok(Ir::Call(idx, out))
            }
            Expr::Match(scruts, arms) => {
                let mut ss = Vec::new();
                for s in scruts {
                    ss.push(self.expr(s)?);
                }
                let mut out = Vec::new();
                for arm in arms {
                    let mark = self.scope.len();
                    let next = self.next;
                    let mut pats = Vec::new();
                    for p in &arm.pats {
                        pats.push(self.pat(p));
                    }
                    let body = self.expr(&arm.body)?;
                    self.scope.truncate(mark);
                    self.next = next;
                    out.push(IrArm { pats, body });
                }
                Ok(Ir::Match(ss, out))
            }
        }
    }
}

pub fn compile(p: &Program) -> Result<Vec<IrFunc>, String> {
    let mut out = Vec::new();
    for f in &p.funcs {
        let mut c = Compiler { funcs: &p.funcs, scope: Vec::new(), next: 0, max: 0 };
        for param in &f.params {
            c.bind(param.0.as_str());
        }
        let body = c.expr(&f.body)?;
        out.push(IrFunc { nslots: c.max, body });
    }
    Ok(out)
}

// ------------------------------------------------------------------------------------- interpreter

struct Vm<'a> {
    funcs: &'a [IrFunc],
    stack: Vec<Value>,
}

impl<'a> Vm<'a> {
    fn pmatch(&mut self, p: &IrPat, v: &Value, base: usize) -> bool {
        match p {
            IrPat::Any => true,
            IrPat::Bind(s) => {
                self.stack[base + *s] = v.clone();
                true
            }
            IrPat::Nat(k) => match v {
                Value::Nat(x) => x.eq(&Nat::Small(*k)),
                _ => false,
            },
            IrPat::Succ(s, k) => match v {
                Value::Nat(x) => {
                    let k = Nat::Small(*k);
                    if !k.le(x) {
                        return false;
                    }
                    if *s != NONE {
                        self.stack[base + *s] = Value::Nat(x.sub(&k));
                    }
                    true
                }
                _ => false,
            },
            IrPat::Nil => match v {
                Value::Nil => true,
                _ => false,
            },
            IrPat::Cons(h, t) => match v {
                Value::Cons(c) => self.pmatch(h, &c.head, base) && self.pmatch(t, &c.tail, base),
                _ => false,
            },
            IrPat::Bool(b) => match v {
                Value::Bool(x) => *x == *b,
                _ => false,
            },
        }
    }

    fn run(&mut self, ir: &'a Ir, base: usize) -> Result<Value, String> {
        match ir {
            Ir::Nat(n) => Ok(Value::Nat(n.clone())),
            Ir::Bool(b) => Ok(Value::Bool(*b)),
            Ir::Nil => Ok(Value::Nil),
            Ir::Local(s) => Ok(self.stack[base + *s].clone()),
            Ir::Cons(h, t) => {
                let head = self.run(h, base)?;
                let tail = self.run(t, base)?;
                Ok(Value::Cons(Rc::new(Cell { head, tail })))
            }
            Ir::Call(f, args) => {
                let funcs = self.funcs;
                let func = &funcs[*f];
                let nb = self.stack.len();
                for a in args {
                    let v = self.run(a, base)?;
                    self.stack.push(v);
                }
                while self.stack.len() < nb + func.nslots {
                    self.stack.push(Value::Unit);
                }
                let r = self.run(&func.body, nb);
                self.stack.truncate(nb);
                r
            }
            Ir::Not(a) => {
                let x = self.run(a, base)?;
                Ok(Value::Bool(!as_bool(&x)?))
            }
            Ir::Bin(op, a, b) => {
                let x = self.run(a, base)?;
                if *op == Op::And {
                    return if as_bool(&x)? { self.run(b, base) } else { Ok(Value::Bool(false)) };
                }
                if *op == Op::Or {
                    return if as_bool(&x)? { Ok(Value::Bool(true)) } else { self.run(b, base) };
                }
                let y = self.run(b, base)?;
                arith(*op, &x, &y)
            }
            Ir::If(c, t, f) => {
                let cv = self.run(c, base)?;
                if as_bool(&cv)? {
                    self.run(t, base)
                } else {
                    self.run(f, base)
                }
            }
            Ir::Match(scruts, arms) => {
                if scruts.len() == 1 {
                    let v = self.run(&scruts[0], base)?;
                    for arm in arms {
                        if self.pmatch(&arm.pats[0], &v, base) {
                            return self.run(&arm.body, base);
                        }
                    }
                } else {
                    let mut vals = Vec::with_capacity(scruts.len());
                    for s in scruts {
                        vals.push(self.run(s, base)?);
                    }
                    for arm in arms {
                        let mut ok = true;
                        let mut k = 0;
                        while k < vals.len() {
                            if !self.pmatch(&arm.pats[k], &vals[k], base) {
                                ok = false;
                                break;
                            }
                            k += 1;
                        }
                        if ok {
                            return self.run(&arm.body, base);
                        }
                    }
                }
                Err("no pattern matched".to_string())
            }
            Ir::ToString(x) => {
                let v = self.run(x, base)?;
                Ok(Value::Str(show(&v)))
            }
            Ir::Println(x) => {
                let v = self.run(x, base)?;
                println!("{}", show(&v));
                Ok(Value::Unit)
            }
            Ir::Seq(items) => {
                for it in items {
                    self.run(it, base)?;
                }
                Ok(Value::Unit)
            }
        }
    }
}

pub fn run_main(p: &Program, ir: &[IrFunc]) -> Result<(), String> {
    let mut idx = NONE;
    let mut i = 0;
    while i < p.funcs.len() {
        if p.funcs[i].name.as_str() == "main" {
            idx = i;
        }
        i += 1;
    }
    if idx == NONE {
        return Err("the file has no `main`".to_string());
    }
    let mut vm = Vm { funcs: ir, stack: Vec::new() };
    while vm.stack.len() < ir[idx].nslots {
        vm.stack.push(Value::Unit);
    }
    vm.run(&ir[idx].body, 0)?;
    Ok(())
}

