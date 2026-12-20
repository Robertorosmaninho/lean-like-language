// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Elaborator: translates the surface AST into kernel terms, like the Lean 4 elaborator.
//
// - Operators go through the same classes as in Lean (`a + b` becomes HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat)
//   a b, `a == b` becomes BEq.beq with instBEqOfDecidableEq, `if` becomes ite with the Decidable instance).
// - Pattern matching becomes casesOn trees (Maranget's compilation, column by column).
// - Recursion becomes brecOn: recursive calls are projections of `below`, which only exist for structural
//   subterms. If no argument works, the definition is rejected (lll has no well-founded recursion).
// - A theorem `a = b := by decide` becomes of_decide_eq_true P inst (Eq.refl true), and the kernel evaluates `decide`.
// Each elaborated definition goes through the kernel before the next one.

use crate::kernel::{
    abstract_fvars, lnum, mk_app, mk_app_n, mk_const, mk_const0, mk_fvar, mk_lam, mk_lit, mk_pi, mk_proj, Env, Level,
    E, K,
};
use crate::nat::Nat;
use crate::syntax::*;
use std::collections::HashMap;
use std::rc::Rc;

// Prelude constants used by the elaborator.
struct Ids {
    nat: u32,
    bool_: u32,
    btrue: u32,
    bfalse: u32,
    list: u32,
    nil: u32,
    cons: u32,
    eq: u32,
    eq_refl: u32,
    of_decide: u32,
    decide: u32,
    ite: u32,
    band: u32,
    bor: u32,
    bne: u32,
    bnot: u32,
    beq: u32,
    beq_inst: u32,
    dec_eq_nat: u32,
    dec_eq_bool: u32,
    nat_le: u32,
    nat_lt: u32,
    dec_le: u32,
    dec_lt: u32,
    hops: [u32; 5],  // HAdd.hAdd, HSub.hSub, HMul.hMul, HDiv.hDiv, HMod.hMod
    hinst: [u32; 5], // instHAdd ...
    ninst: [u32; 5], // instAddNat, instSubNat, instMulNat, Nat.instDiv, Nat.instMod
    of_nat: u32,
    of_nat_inst: u32,
    nat_cases: u32,
    bool_cases: u32,
    list_cases: u32,
    nat_below: u32,
    nat_brec: u32,
    list_below: u32,
    list_brec: u32,
    pprod: u32,
    io: u32,
    unit: u32,
    string: u32,
    io_println: u32,
    io_seq: u32,
    nat_repr: u32,
    bool_to_string: u32,
}

fn id(env: &Env, name: &str) -> Result<u32, String> {
    match env.find(name) {
        Some(c) => Ok(c),
        None => Err(format!("the prelude does not define `{}`", name)),
    }
}

impl Ids {
    fn new(env: &Env) -> Result<Ids, String> {
        Ok(Ids {
            nat: id(env, "Nat")?,
            bool_: id(env, "Bool")?,
            btrue: id(env, "Bool.true")?,
            bfalse: id(env, "Bool.false")?,
            list: id(env, "List")?,
            nil: id(env, "List.nil")?,
            cons: id(env, "List.cons")?,
            eq: id(env, "Eq")?,
            eq_refl: id(env, "Eq.refl")?,
            of_decide: id(env, "of_decide_eq_true")?,
            decide: id(env, "Decidable.decide")?,
            ite: id(env, "ite")?,
            band: id(env, "Bool.and")?,
            bor: id(env, "Bool.or")?,
            bne: id(env, "bne")?,
            bnot: id(env, "Bool.not")?,
            beq: id(env, "BEq.beq")?,
            beq_inst: id(env, "instBEqOfDecidableEq")?,
            dec_eq_nat: id(env, "instDecidableEqNat")?,
            dec_eq_bool: id(env, "instDecidableEqBool")?,
            nat_le: id(env, "Nat.le")?,
            nat_lt: id(env, "Nat.lt")?,
            dec_le: id(env, "Nat.decLe")?,
            dec_lt: id(env, "Nat.decLt")?,
            hops: [
                id(env, "HAdd.hAdd")?,
                id(env, "HSub.hSub")?,
                id(env, "HMul.hMul")?,
                id(env, "HDiv.hDiv")?,
                id(env, "HMod.hMod")?,
            ],
            hinst: [
                id(env, "instHAdd")?,
                id(env, "instHSub")?,
                id(env, "instHMul")?,
                id(env, "instHDiv")?,
                id(env, "instHMod")?,
            ],
            ninst: [
                id(env, "instAddNat")?,
                id(env, "instSubNat")?,
                id(env, "instMulNat")?,
                id(env, "Nat.instDiv")?,
                id(env, "Nat.instMod")?,
            ],
            of_nat: id(env, "OfNat.ofNat")?,
            of_nat_inst: id(env, "instOfNatNat")?,
            nat_cases: id(env, "Nat.casesOn")?,
            bool_cases: id(env, "Bool.casesOn")?,
            list_cases: id(env, "List.casesOn")?,
            nat_below: id(env, "Nat.below")?,
            nat_brec: id(env, "Nat.brecOn")?,
            list_below: id(env, "List.below")?,
            list_brec: id(env, "List.brecOn")?,
            pprod: id(env, "PProd")?,
            io: id(env, "IO")?,
            unit: id(env, "Unit")?,
            string: id(env, "String")?,
            io_println: id(env, "IO.println")?,
            io_seq: id(env, "IO.seq")?,
            nat_repr: id(env, "Nat.repr")?,
            bool_to_string: id(env, "Bool.toString")?,
        })
    }
}

fn c0(c: u32) -> E {
    mk_const0(c)
}

fn cl(c: u32, ls: &[u64]) -> E {
    let mut v: Vec<Level> = Vec::new();
    for l in ls {
        v.push(lnum(*l));
    }
    mk_const(c, Rc::new(v))
}

fn app(f: E, args: &[E]) -> E {
    mk_app_n(&f, args)
}

#[derive(Clone)]
struct Row<'p> {
    pats: Vec<MP>,
    binds: Vec<(String, Ty, E)>,
    body: &'p Expr,
}

struct Local {
    name: String,
    ty: Ty,
    term: E,
}

// The structural recursion in progress.
struct Rec {
    name: String,
    nparams: usize,
    fixed: Vec<(usize, u32)>, // (position, fvar) of the fixed parameters
    rec_pos: usize,
    varying: Vec<usize>, // positions that go into the motive (except the recursive one)
    motive: E,
    elem: Option<E>, // element type, if recursing over a list
}

pub struct Elab<'a> {
    pub env: &'a mut Env,
    ids: Ids,
    sigs: HashMap<String, (Vec<Ty>, Ty, u32)>,
    fvty: Vec<E>,
    locals: Vec<Local>,
    rec: Option<Rec>,
    rec_result: HashMap<u32, E>, // structural fvar -> result of the recursive call on it
    below_of: HashMap<u32, E>,   // structural fvar -> its `below`
    parent: HashMap<u32, u32>,   // n -> m when m = succ n
    rec_sig: (Vec<Ty>, Ty),      // parameters and return type of the recursive function being elaborated
    nonstructural: bool,
}

impl<'a> Elab<'a> {
    pub fn new(env: &'a mut Env) -> Result<Elab<'a>, String> {
        let ids = Ids::new(env)?;
        Ok(Elab {
            env,
            ids,
            sigs: HashMap::new(),
            fvty: Vec::new(),
            locals: Vec::new(),
            rec: None,
            rec_result: HashMap::new(),
            below_of: HashMap::new(),
            parent: HashMap::new(),
            rec_sig: (Vec::new(), Ty::Nat),
            nonstructural: false,
        })
    }

    // -------------------------------------------------------------------------------- types

    fn kty(&self, t: &Ty) -> E {
        match t {
            Ty::Nat => c0(self.ids.nat),
            Ty::Bool => c0(self.ids.bool_),
            Ty::List(e) => mk_app(cl(self.ids.list, &[0]), self.kty(e)),
            Ty::Arrow(a, b) => mk_pi(self.kty(a), self.kty(b)),
            Ty::Io => mk_app(c0(self.ids.io), c0(self.ids.unit)),
            Ty::Str => c0(self.ids.string),
        }
    }

    fn new_fv(&mut self, ty: E) -> u32 {
        self.fvty.push(ty);
        (self.fvty.len() - 1) as u32
    }

    fn lam_fvars(&self, fvs: &[u32], body: &E) -> E {
        let mut r = abstract_fvars(body, fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.fvty[fvs[k] as usize], &fvs[..k]);
            r = mk_lam(d, r);
        }
        r
    }

    fn reset(&mut self) {
        self.fvty.clear();
        self.locals.clear();
        self.rec = None;
        self.rec_result.clear();
        self.below_of.clear();
        self.parent.clear();
    }

    fn lookup(&self, name: &str) -> Option<(Ty, E)> {
        let mut i = self.locals.len();
        while i > 0 {
            i -= 1;
            if self.locals[i].name.as_str() == name {
                return Some((self.locals[i].ty.clone(), self.locals[i].term.clone()));
            }
        }
        None
    }

    // ------------------------------------------------------------------------- declarations

    pub fn def(&mut self, f: &Func) -> Result<(), String> {
        let ctx = format!("in `{}` (line {})", f.name, f.line);
        if self.sigs.contains_key(f.name.as_str()) || self.env.find(f.name.as_str()).is_some() {
            return Err(format!("{}: `{}` is already defined", ctx, f.name));
        }
        if f.name.as_str() == "main" && (!f.params.is_empty() || f.ret != Ty::Io) {
            return Err(format!("{}: `main` must have type IO Unit", ctx));
        }
        let mut fty = self.kty(&f.ret);
        let mut k = f.params.len();
        while k > 0 {
            k -= 1;
            fty = mk_pi(self.kty(&f.params[k].1), fty);
        }
        let mut calls: Vec<&Vec<Expr>> = Vec::new();
        find_calls(&f.body, f.name.as_str(), &mut calls);
        let val = if calls.is_empty() { self.nonrec(f) } else { self.recursive(f, &calls) };
        let val = match val {
            Ok(v) => v,
            Err(e) => return Err(format!("{}: {}", ctx, e)),
        };
        let c = match self.env.add_defn(f.name.as_str(), Vec::new(), fty, val, false, true) {
            Ok(c) => c,
            Err(e) => return Err(format!("{}: the kernel rejected the definition: {}", ctx, e)),
        };
        let ptys: Vec<Ty> = f.params.iter().map(|p| p.1.clone()).collect();
        self.sigs.insert(f.name.clone(), (ptys, f.ret.clone(), c));
        Ok(())
    }

    fn nonrec(&mut self, f: &Func) -> Result<E, String> {
        self.reset();
        let mut fvs: Vec<u32> = Vec::new();
        for (n, t) in &f.params {
            let fv = self.new_fv(self.kty(t));
            fvs.push(fv);
            self.locals.push(Local { name: n.clone(), ty: t.clone(), term: mk_fvar(fv) });
        }
        let body = self.expr(&f.body, Some(&f.ret))?.0;
        Ok(self.lam_fvars(&fvs, &body))
    }

    fn recursive(&mut self, f: &Func, calls: &[&Vec<Expr>]) -> Result<E, String> {
        let n = f.params.len();
        // Fixed prefix: the named parameters that every recursive call passes through unchanged.
        let mut fixed = 0;
        while fixed < n && !f.params[fixed].0.starts_with('#') {
            let name = f.params[fixed].0.as_str();
            let same = calls.iter().all(|args| {
                args.len() == n && matches!(&args[fixed], Expr::App(v, a) if v.as_str() == name && a.is_empty())
            });
            if !same {
                break;
            }
            fixed += 1;
        }
        let mut last = String::new();
        let mut pos = fixed;
        while pos < n {
            let ok_ty = matches!(f.params[pos].1, Ty::Nat | Ty::List(_));
            if ok_ty {
                self.nonstructural = false;
                match self.rec_attempt(f, fixed, pos) {
                    Ok(v) => return Ok(v),
                    Err(e) => {
                        if !self.nonstructural {
                            return Err(e);
                        }
                        last = e;
                    }
                }
            }
            pos += 1;
        }
        if last.is_empty() {
            last = "no argument is a Nat or a List".to_string();
        }
        Err(format!(
            "could not show that `{}` terminates by structural recursion ({}); lll has no well-founded recursion",
            f.name, last
        ))
    }

    fn below(&self, motive: &E, elem: &Option<E>, t: E) -> E {
        match elem {
            None => app(cl(self.ids.nat_below, &[1]), &[motive.clone(), t]),
            Some(a) => app(cl(self.ids.list_below, &[1, 0]), &[a.clone(), motive.clone(), t]),
        }
    }

    fn rec_attempt(&mut self, f: &Func, nfixed: usize, rec_pos: usize) -> Result<E, String> {
        self.reset();
        let n = f.params.len();
        let mut outer: Vec<u32> = Vec::new();
        let mut fixed: Vec<(usize, u32)> = Vec::new();
        let mut i = 0;
        while i < n {
            let fv = self.new_fv(self.kty(&f.params[i].1));
            outer.push(fv);
            if i < nfixed {
                fixed.push((i, fv));
                let (nm, t) = (f.params[i].0.clone(), f.params[i].1.clone());
                self.locals.push(Local { name: nm, ty: t, term: mk_fvar(fv) });
            }
            i += 1;
        }
        let varying: Vec<usize> = (nfixed..n).filter(|j| *j != rec_pos).collect();
        let rec_ty = self.kty(&f.params[rec_pos].1);
        let elem = match &f.params[rec_pos].1 {
            Ty::List(e) => Some(self.kty(e)),
            _ => None,
        };
        // motive := fun (_ : T) => Π varying, R   (non-dependent)
        let mut mbody = self.kty(&f.ret);
        let mut k = varying.len();
        while k > 0 {
            k -= 1;
            mbody = mk_pi(self.kty(&f.params[varying[k]].1), mbody);
        }
        let motive = mk_lam(rec_ty.clone(), mbody);
        // F := fun (y : T) (b : below motive y) (varying...) => body
        let y = self.new_fv(rec_ty);
        let bty = self.below(&motive, &elem, mk_fvar(y));
        let b = self.new_fv(bty);
        let mut inner: Vec<u32> = vec![y, b];
        let (rn, rt) = (f.params[rec_pos].0.clone(), f.params[rec_pos].1.clone());
        self.locals.push(Local { name: rn, ty: rt, term: mk_fvar(y) });
        for j in &varying {
            let fv = self.new_fv(self.kty(&f.params[*j].1));
            inner.push(fv);
            let (nm, t) = (f.params[*j].0.clone(), f.params[*j].1.clone());
            self.locals.push(Local { name: nm, ty: t, term: mk_fvar(fv) });
        }
        self.below_of.insert(y, mk_fvar(b));
        self.rec_sig = (f.params.iter().map(|p| p.1.clone()).collect(), f.ret.clone());
        self.rec = Some(Rec {
            name: f.name.clone(),
            nparams: n,
            fixed,
            rec_pos,
            varying: varying.clone(),
            motive: motive.clone(),
            elem: elem.clone(),
        });
        let body = self.expr(&f.body, Some(&f.ret))?.0;
        self.rec = None;
        let functional = self.lam_fvars(&inner, &body);
        let major = mk_fvar(outer[rec_pos]);
        let brec = match &elem {
            None => app(cl(self.ids.nat_brec, &[1]), &[motive, major, functional]),
            Some(a) => app(cl(self.ids.list_brec, &[1, 0]), &[a.clone(), motive, major, functional]),
        };
        let vargs: Vec<E> = varying.iter().map(|j| mk_fvar(outer[*j])).collect();
        let call = app(brec, &vargs);
        Ok(self.lam_fvars(&outer, &call))
    }

    pub fn theorem(&mut self, t: &Thm) -> Result<(), String> {
        let ctx = format!("in theorem `{}` (line {})", t.name, t.line);
        self.reset();
        let r = self.theorem_term(t);
        let (stmt, proof) = match r {
            Ok(x) => x,
            Err(e) => return Err(format!("{}: {}", ctx, e)),
        };
        match self.env.add_defn(t.name.as_str(), Vec::new(), stmt, proof, true, true) {
            Ok(_) => Ok(()),
            Err(e) => {
                let why = if t.by_rfl {
                    "the two sides are not definitionally equal"
                } else {
                    "`decide` evaluated to `false`"
                };
                Err(format!("{}: the kernel rejected the proof ({}): {}", ctx, why, first_line(&e)))
            }
        }
    }

    fn theorem_term(&mut self, t: &Thm) -> Result<(E, E), String> {
        let (l, ty) = self.expr(&t.lhs, None)?;
        let (r, _) = self.expr(&t.rhs, Some(&ty))?;
        let kt = self.kty(&ty);
        let stmt = app(cl(self.ids.eq, &[1]), &[kt.clone(), l.clone(), r.clone()]);
        if t.by_rfl {
            return Ok((stmt, app(cl(self.ids.eq_refl, &[1]), &[kt, l])));
        }
        let inst = match ty {
            Ty::Nat => app(c0(self.ids.dec_eq_nat), &[l, r]),
            Ty::Bool => app(c0(self.ids.dec_eq_bool), &[l, r]),
            _ => return Err(format!("`decide` cannot decide equality on {}", show_ty(&ty))),
        };
        let refl_true = app(cl(self.ids.eq_refl, &[1]), &[c0(self.ids.bool_), c0(self.ids.btrue)]);
        let proof = app(c0(self.ids.of_decide), &[stmt.clone(), inst, refl_true]);
        Ok((stmt, proof))
    }

    // -------------------------------------------------------------------------- expressions

    fn expect(&self, got: &Ty, want: Option<&Ty>) -> Result<(), String> {
        if let Some(w) = want {
            if w != got {
                return Err(format!("expected {}, but the expression has type {}", show_ty(w), show_ty(got)));
            }
        }
        Ok(())
    }

    fn expr(&mut self, e: &Expr, want: Option<&Ty>) -> Result<(E, Ty), String> {
        let (t, ty) = self.expr_core(e, want)?;
        self.expect(&ty, want)?;
        Ok((t, ty))
    }

    fn num(&self, lit: E) -> E {
        // Lean: OfNat.ofNat Nat n (instOfNatNat n)
        app(cl(self.ids.of_nat, &[0]), &[c0(self.ids.nat), lit.clone(), app(c0(self.ids.of_nat_inst), &[lit])])
    }

    fn expr_core(&mut self, e: &Expr, want: Option<&Ty>) -> Result<(E, Ty), String> {
        match e {
            Expr::Num(n) => Ok((self.num(mk_lit(Nat::Small(*n))), Ty::Nat)),
            Expr::BigNum(d) => Ok((self.num(mk_lit(Nat::from_decimal(d.as_str()))), Ty::Nat)),
            Expr::Bool(b) => Ok((c0(if *b { self.ids.btrue } else { self.ids.bfalse }), Ty::Bool)),
            Expr::Nil => match want {
                Some(Ty::List(t)) => Ok((app(cl(self.ids.nil, &[0]), &[self.kty(t)]), Ty::List(t.clone()))),
                _ => Err("cannot infer the type of `[]` here".to_string()),
            },
            Expr::Cons(h, t) => {
                let want_elem = match want {
                    Some(Ty::List(x)) => Some((**x).clone()),
                    _ => None,
                };
                let (hv, ht) = self.expr(h, want_elem.as_ref())?;
                let lt = Ty::List(Box::new(ht.clone()));
                let (tv, _) = self.expr(t, Some(&lt))?;
                Ok((app(cl(self.ids.cons, &[0]), &[self.kty(&ht), hv, tv]), lt))
            }
            Expr::App(name, args) => self.app(name.as_str(), args),
            Expr::Bin(op, a, b) => self.bin(*op, a, b),
            Expr::Not(b) => {
                let (x, t) = self.expr(b, Some(&Ty::Bool))?;
                if t != Ty::Bool {
                    return Err(format!("`!` expects Bool, got {}", show_ty(&t)));
                }
                Ok((app(c0(self.ids.bnot), &[x]), Ty::Bool))
            }
            Expr::If(c, t, f) => {
                let (p, inst) = self.cond(c)?;
                let (tv, tt) = self.expr(t, want)?;
                let (fv, _) = self.expr(f, Some(&tt))?;
                Ok((app(cl(self.ids.ite, &[1]), &[self.kty(&tt), p, inst, tv, fv]), tt))
            }
            Expr::Match(scruts, arms) => {
                let ret = match want {
                    Some(w) => w.clone(),
                    None => return Err("cannot infer the type of this `match`; annotate the expected type".to_string()),
                };
                let mut occs: Vec<(E, Ty)> = Vec::new();
                for s in scruts {
                    occs.push(self.expr(s, None)?);
                }
                let mut rows: Vec<Row> = Vec::new();
                for arm in arms {
                    if arm.pats.len() != occs.len() {
                        return Err("number of patterns differs from the number of arguments".to_string());
                    }
                    let mut pats = Vec::new();
                    for p in &arm.pats {
                        pats.push(to_mp(p)?);
                    }
                    rows.push(Row { pats, binds: Vec::new(), body: &arm.body });
                }
                let t = self.compile(occs, rows, &ret)?;
                Ok((t, ret))
            }
            Expr::Do(stmts) => {
                let mut terms: Vec<E> = Vec::new();
                for s in stmts {
                    terms.push(self.expr(s, Some(&Ty::Io))?.0);
                }
                // Lean: `do` uses the IO monad's bind; here, a sequencing primitive.
                let mut r = match terms.pop() {
                    Some(t) => t,
                    None => return Err("empty `do`".to_string()),
                };
                while let Some(t) = terms.pop() {
                    r = app(c0(self.ids.io_seq), &[t, r]);
                }
                Ok((r, Ty::Io))
            }
        }
    }

    // The condition of an `if` as (proposition, Decidable instance), as Lean elaborates it.
    fn cond(&mut self, c: &Expr) -> Result<(E, E), String> {
        if let Expr::Bin(op, a, b) = c {
            if let Some((p, inst)) = self.compare(*op, a, b)? {
                return Ok((p, inst));
            }
        }
        let (b, _) = self.expr(c, Some(&Ty::Bool))?;
        let p = app(cl(self.ids.eq, &[1]), &[c0(self.ids.bool_), b.clone(), c0(self.ids.btrue)]);
        Ok((p, app(c0(self.ids.dec_eq_bool), &[b, c0(self.ids.btrue)])))
    }

    // `a ≤ b` and friends: the proposition and the instance.
    fn compare(&mut self, op: Op, a: &Expr, b: &Expr) -> Result<Option<(E, E)>, String> {
        let (rel, dec, swap) = match op {
            Op::Le => (self.ids.nat_le, self.ids.dec_le, false),
            Op::Lt => (self.ids.nat_lt, self.ids.dec_lt, false),
            Op::Ge => (self.ids.nat_le, self.ids.dec_le, true),
            Op::Gt => (self.ids.nat_lt, self.ids.dec_lt, true),
            _ => return Ok(None),
        };
        let (x, _) = self.expr(a, Some(&Ty::Nat))?;
        let (y, _) = self.expr(b, Some(&Ty::Nat))?;
        let (x, y) = if swap { (y, x) } else { (x, y) };
        Ok(Some((app(c0(rel), &[x.clone(), y.clone()]), app(c0(dec), &[x, y]))))
    }

    fn bin(&mut self, op: Op, a: &Expr, b: &Expr) -> Result<(E, Ty), String> {
        let arith = match op {
            Op::Add => Some(0),
            Op::Sub => Some(1),
            Op::Mul => Some(2),
            Op::Div => Some(3),
            Op::Mod => Some(4),
            _ => None,
        };
        if let Some(k) = arith {
            let (x, _) = self.expr(a, Some(&Ty::Nat))?;
            let (y, _) = self.expr(b, Some(&Ty::Nat))?;
            let nat = c0(self.ids.nat);
            let inst = app(cl(self.ids.hinst[k], &[0]), &[nat.clone(), c0(self.ids.ninst[k])]);
            let f = cl(self.ids.hops[k], &[0, 0, 0]);
            return Ok((app(f, &[nat.clone(), nat.clone(), nat, inst, x, y]), Ty::Nat));
        }
        if let Some((p, inst)) = self.compare(op, a, b)? {
            // in a boolean context, `decide (a ≤ b)`
            return Ok((app(c0(self.ids.decide), &[p, inst]), Ty::Bool));
        }
        match op {
            Op::And | Op::Or => {
                let (x, _) = self.expr(a, Some(&Ty::Bool))?;
                let (y, _) = self.expr(b, Some(&Ty::Bool))?;
                let f = if op == Op::And { self.ids.band } else { self.ids.bor };
                Ok((app(c0(f), &[x, y]), Ty::Bool))
            }
            Op::Eq | Op::Ne => {
                let (x, tx) = self.expr(a, None)?;
                let (y, _) = self.expr(b, Some(&tx))?;
                let dec = match tx {
                    Ty::Nat => self.ids.dec_eq_nat,
                    Ty::Bool => self.ids.dec_eq_bool,
                    _ => return Err(format!("`==` is not defined for {}", show_ty(&tx))),
                };
                let kt = self.kty(&tx);
                let inst = app(cl(self.ids.beq_inst, &[0]), &[kt.clone(), c0(dec)]);
                let f = if op == Op::Eq { self.ids.beq } else { self.ids.bne };
                Ok((app(cl(f, &[0]), &[kt, inst, x, y]), Ty::Bool))
            }
            _ => Err("`=` may only appear in a theorem statement".to_string()),
        }
    }

    fn app(&mut self, name: &str, args: &[Expr]) -> Result<(E, Ty), String> {
        if let Some((ty, term)) = self.lookup(name) {
            if !args.is_empty() {
                return Err(format!("`{}` is a variable and cannot be applied", name));
            }
            return Ok((term, ty));
        }
        if name == "toString" || name == "IO.println" {
            if args.len() != 1 {
                return Err(format!("`{}` takes one argument", name));
            }
            if name == "IO.println" {
                let (s, _) = self.expr(&args[0], Some(&Ty::Str))?;
                return Ok((app(c0(self.ids.io_println), &[s]), Ty::Io));
            }
            let (v, t) = self.expr(&args[0], None)?;
            let f = match t {
                Ty::Nat => self.ids.nat_repr,
                Ty::Bool => self.ids.bool_to_string,
                _ => return Err(format!("`toString` does not accept {}", show_ty(&t))),
            };
            return Ok((app(c0(f), &[v]), Ty::Str));
        }
        if self.rec.as_ref().map(|r| r.name.as_str() == name).unwrap_or(false) {
            return self.rec_call(name, args);
        }
        let (ptys, ret, c) = match self.sigs.get(name) {
            Some((p, r, c)) => (p.clone(), r.clone(), *c),
            None => return Err(format!("unknown name `{}`", name)),
        };
        if ptys.len() != args.len() {
            return Err(format!(
                "`{}` expects {} arguments but got {} (partial application is not supported)",
                name,
                ptys.len(),
                args.len()
            ));
        }
        let mut terms: Vec<E> = Vec::new();
        let mut k = 0;
        while k < args.len() {
            terms.push(self.expr(&args[k], Some(&ptys[k]))?.0);
            k += 1;
        }
        Ok((app(c0(c), &terms), ret))
    }

    fn rec_call(&mut self, name: &str, args: &[Expr]) -> Result<(E, Ty), String> {
        let (nparams, fixed, rec_pos, varying) = {
            let r = self.rec.as_ref().unwrap();
            (r.nparams, r.fixed.clone(), r.rec_pos, r.varying.clone())
        };
        if args.len() != nparams {
            return Err(format!("`{}` expects {} arguments but got {}", name, nparams, args.len()));
        }
        for (pos, fv) in &fixed {
            let same = match &args[*pos] {
                Expr::App(v, a) if a.is_empty() => match self.lookup(v.as_str()) {
                    Some((_, t)) => matches!(&t.k, K::FVar(x) if *x == *fv),
                    None => false,
                },
                _ => false,
            };
            if !same {
                self.nonstructural = true;
                return Err(format!("the recursive call changes fixed parameter {}", pos + 1));
            }
        }
        let target = self.structural(&args[rec_pos]);
        let result = match target.and_then(|t| self.rec_result.get(&t).cloned()) {
            Some(r) => r,
            None => {
                self.nonstructural = true;
                return Err(format!("argument {} of the recursive call is not a structural subterm", rec_pos + 1));
            }
        };
        let ptys: Vec<Ty> = {
            let mut v = Vec::new();
            for j in &varying {
                v.push(self.param_ty(*j));
            }
            v
        };
        let mut vargs: Vec<E> = Vec::new();
        let mut k = 0;
        while k < varying.len() {
            vargs.push(self.expr(&args[varying[k]], Some(&ptys[k]))?.0);
            k += 1;
        }
        let ret = self.ret_ty();
        Ok((app(result, &vargs), ret))
    }

    fn param_ty(&self, j: usize) -> Ty {
        // the parameter types come from the signature recorded at the start of the recursion
        self.rec_sig.0[j].clone()
    }

    fn ret_ty(&self) -> Ty {
        self.rec_sig.1.clone()
    }

    // The fvar that `e` is a copy of: `x`, or `x + k` going up k successors.
    fn structural(&self, e: &Expr) -> Option<u32> {
        match e {
            Expr::App(v, a) if a.is_empty() => match self.lookup(v.as_str()) {
                Some((_, t)) => match &t.k {
                    K::FVar(x) => Some(*x),
                    _ => None,
                },
                None => None,
            },
            Expr::Bin(Op::Add, a, b) => {
                let k = match &**b {
                    Expr::Num(k) => *k,
                    _ => return None,
                };
                let mut x = self.structural(a)?;
                let mut i = 0;
                while i < k {
                    x = *self.parent.get(&x)?;
                    i += 1;
                }
                Some(x)
            }
            _ => None,
        }
    }

    // ----------------------------------------------------------------------------- matching

    fn compile(&mut self, occs: Vec<(E, Ty)>, rows: Vec<Row>, ret: &Ty) -> Result<E, String> {
        if rows.is_empty() {
            return Err("the pattern match does not cover all cases".to_string());
        }
        let col = rows[0].pats.iter().position(|p| !matches!(p, MP::Wild | MP::Var(_)));
        let c = match col {
            Some(c) => c,
            None => {
                // the first row matches everything: bind the variables and elaborate the body
                let mark = self.locals.len();
                for (n, t, v) in &rows[0].binds {
                    self.locals.push(Local { name: n.clone(), ty: t.clone(), term: v.clone() });
                }
                let mut k = 0;
                while k < occs.len() {
                    if let MP::Var(n) = &rows[0].pats[k] {
                        self.locals.push(Local { name: n.clone(), ty: occs[k].1.clone(), term: occs[k].0.clone() });
                    }
                    k += 1;
                }
                let r = self.expr(rows[0].body, Some(ret));
                self.locals.truncate(mark);
                return Ok(r?.0);
            }
        };
        let (x, xty) = occs[c].clone();
        let kr = self.kty(ret);
        let kx = self.kty(&xty);
        let xid = match &x.k {
            K::FVar(i) => Some(*i),
            _ => None,
        };
        let gen = xid.and_then(|i| self.below_of.get(&i).cloned());
        let rinfo = self.rec.as_ref().map(|r| (r.motive.clone(), r.elem.clone()));
        // motive := fun (y : T) => [below motive y →] R
        let motive = match (&gen, &rinfo) {
            (Some(_), Some((rm, el))) => {
                let y = self.new_fv(kx.clone());
                let body = mk_pi(self.below(rm, el, mk_fvar(y)), kr.clone());
                self.lam_fvars(&[y], &body)
            }
            _ => mk_lam(kx.clone(), kr.clone()),
        };
        // one branch: new fields replace column c; with `gen`, the branch's below becomes an extra binder
        let ctors: Vec<u8> = match xty {
            Ty::Bool => vec![0, 1],
            Ty::Nat => vec![2, 3],
            Ty::List(_) => vec![4, 5],
            _ => return Err(format!("cannot pattern-match on {}", show_ty(&xty))),
        };
        let mut minors: Vec<E> = Vec::new();
        for k in ctors {
            let mut fields: Vec<(u32, Ty)> = Vec::new();
            if k == 3 {
                fields.push((self.new_fv(c0(self.ids.nat)), Ty::Nat));
            } else if k == 5 {
                let et = match &xty {
                    Ty::List(e) => (**e).clone(),
                    _ => Ty::Nat,
                };
                let h = self.new_fv(self.kty(&et));
                fields.push((h, et));
                let t = self.new_fv(kx.clone());
                fields.push((t, xty.clone()));
            }
            let mut binders: Vec<u32> = fields.iter().map(|f| f.0).collect();
            if k == 3 {
                if let Some(p) = xid {
                    self.parent.insert(fields[0].0, p);
                }
            }
            if let (Some(_), Some((rm, el))) = (&gen, &rinfo) {
                let ctor_term = self.ctor_term(k, &xty, &fields);
                let g = self.new_fv(self.below(rm, el, ctor_term));
                binders.push(g);
                // the recursive subterm: its result is .1 of the below; its own below, .2
                let rec_field = if k == 3 {
                    Some(fields[0].0)
                } else if k == 5 {
                    Some(fields[1].0)
                } else {
                    None
                };
                if let Some(t) = rec_field {
                    let pp = self.ids.pprod;
                    self.rec_result.insert(t, mk_proj(pp, 0, mk_fvar(g)));
                    self.below_of.insert(t, mk_proj(pp, 1, mk_fvar(g)));
                }
            }
            let mut new_rows: Vec<Row> = Vec::new();
            for row in &rows {
                if let Some(r) = specialize(row, c, k, &x, &xty)? {
                    new_rows.push(r);
                }
            }
            let mut new_occs: Vec<(E, Ty)> = Vec::new();
            let mut j = 0;
            while j < occs.len() {
                if j == c {
                    for (fv, t) in &fields {
                        new_occs.push((mk_fvar(*fv), t.clone()));
                    }
                } else {
                    new_occs.push(occs[j].clone());
                }
                j += 1;
            }
            let body = self.compile(new_occs, new_rows, ret)?;
            minors.push(self.lam_fvars(&binders, &body));
        }
        let cases = match xty {
            Ty::Bool => app(cl(self.ids.bool_cases, &[1]), &[motive, x]),
            Ty::Nat => app(cl(self.ids.nat_cases, &[1]), &[motive, x]),
            _ => {
                let el = match &xty {
                    Ty::List(e) => self.kty(e),
                    _ => c0(self.ids.nat),
                };
                app(cl(self.ids.list_cases, &[1, 0]), &[el, motive, x])
            }
        };
        let mut r = app(cases, &minors);
        if let Some(g) = gen {
            if rinfo.is_some() {
                r = mk_app(r, g);
            }
        }
        Ok(r)
    }

    fn ctor_term(&self, k: u8, xty: &Ty, fields: &[(u32, Ty)]) -> E {
        match k {
            2 => c0(self.env.nat_zero),
            3 => mk_app(c0(self.env.nat_succ), mk_fvar(fields[0].0)),
            4 => {
                let el = match xty {
                    Ty::List(e) => self.kty(e),
                    _ => c0(self.ids.nat),
                };
                app(cl(self.ids.nil, &[0]), &[el])
            }
            _ => {
                let el = match xty {
                    Ty::List(e) => self.kty(e),
                    _ => c0(self.ids.nat),
                };
                app(cl(self.ids.cons, &[0]), &[el, mk_fvar(fields[0].0), mk_fvar(fields[1].0)])
            }
        }
    }
}

// Constructors: 0 false, 1 true, 2 zero, 3 succ, 4 nil, 5 cons.
fn specialize<'p>(row: &Row<'p>, c: usize, k: u8, x: &E, xty: &Ty) -> Result<Option<Row<'p>>, String> {
    let arity = match k {
        3 => 1,
        5 => 2,
        _ => 0,
    };
    let mut r = row.clone();
    let p = r.pats.remove(c);
    let mut sub: Vec<MP> = Vec::new();
    let family_ok = match (&p, xty) {
        (MP::Wild, _) | (MP::Var(_), _) => true,
        (MP::Bool(_), Ty::Bool) => true,
        (MP::Zero, Ty::Nat) | (MP::Succ(_), Ty::Nat) => true,
        (MP::Nil, Ty::List(_)) | (MP::Cons(_, _), Ty::List(_)) => true,
        _ => false,
    };
    if !family_ok {
        return Err(format!("pattern of the wrong type for {}", show_ty(xty)));
    }
    match p {
        MP::Wild => {
            let mut i = 0;
            while i < arity {
                sub.push(MP::Wild);
                i += 1;
            }
        }
        MP::Var(v) => {
            r.binds.push((v, xty.clone(), x.clone()));
            let mut i = 0;
            while i < arity {
                sub.push(MP::Wild);
                i += 1;
            }
        }
        MP::Bool(b) => {
            if (b && k != 1) || (!b && k != 0) {
                return Ok(None);
            }
        }
        MP::Zero => {
            if k != 2 {
                return Ok(None);
            }
        }
        MP::Succ(q) => {
            if k != 3 {
                return Ok(None);
            }
            sub.push(*q);
        }
        MP::Nil => {
            if k != 4 {
                return Ok(None);
            }
        }
        MP::Cons(h, t) => {
            if k != 5 {
                return Ok(None);
            }
            sub.push(*h);
            sub.push(*t);
        }
    }
    let mut i = sub.len();
    while i > 0 {
        i -= 1;
        r.pats.insert(c, sub.remove(i));
    }
    Ok(Some(r))
}

fn find_calls<'e>(e: &'e Expr, name: &str, out: &mut Vec<&'e Vec<Expr>>) {
    match e {
        Expr::App(f, args) => {
            if f.as_str() == name {
                out.push(args);
            }
            for a in args {
                find_calls(a, name, out);
            }
        }
        Expr::Cons(a, b) | Expr::Bin(_, a, b) => {
            find_calls(a, name, out);
            find_calls(b, name, out);
        }
        Expr::Not(a) => find_calls(a, name, out),
        Expr::If(c, t, f) => {
            find_calls(c, name, out);
            find_calls(t, name, out);
            find_calls(f, name, out);
        }
        Expr::Match(s, arms) => {
            for x in s {
                find_calls(x, name, out);
            }
            for a in arms {
                find_calls(&a.body, name, out);
            }
        }
        Expr::Do(st) => {
            for x in st {
                find_calls(x, name, out);
            }
        }
        _ => {}
    }
}

fn first_line(s: &str) -> String {
    match s.lines().next() {
        Some(l) => l.to_string(),
        None => String::new(),
    }
}
