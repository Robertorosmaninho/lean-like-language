// O kernel do lll: uma teoria de tipos dependentes no estilo do kernel do Lean 4.
//
// Universos com parâmetros, Π, λ, let, constantes, tipos indutivos com recursores gerados, redução beta, delta,
// iota e zeta, igualdade definicional com delta preguiçoso, eta e irrelevância de provas, e literais Nat com as
// operações aceleradas (como o GMP no kernel do Lean). Toda definição, inclusive as do prelúdio, passa por aqui.

use crate::nat::Nat;
use std::collections::HashMap;
use std::rc::Rc;

// ------------------------------------------------------------------------------------------- universos

#[derive(Clone, PartialEq)]
pub enum Level {
    Zero,
    Succ(Rc<Level>),
    Max(Rc<Level>, Rc<Level>),
    IMax(Rc<Level>, Rc<Level>),
    Param(u32),
}

pub fn lsucc(l: &Level) -> Level {
    Level::Succ(Rc::new(l.clone()))
}

pub fn lmax(a: &Level, b: &Level) -> Level {
    Level::Max(Rc::new(a.clone()), Rc::new(b.clone()))
}

pub fn limax(a: &Level, b: &Level) -> Level {
    Level::IMax(Rc::new(a.clone()), Rc::new(b.clone()))
}

pub fn lnum(n: u64) -> Level {
    let mut l = Level::Zero;
    let mut i = 0;
    while i < n {
        l = lsucc(&l);
        i += 1;
    }
    l
}

fn ldepth(l: &Level) -> u64 {
    match l {
        Level::Zero => 0,
        Level::Param(_) => 0,
        Level::Succ(a) => 1 + ldepth(a),
        Level::Max(a, b) => ldepth(a) + ldepth(b),
        Level::IMax(a, b) => ldepth(a) + ldepth(b),
    }
}

fn lnparams(l: &Level) -> u32 {
    match l {
        Level::Zero => 0,
        Level::Param(i) => *i + 1,
        Level::Succ(a) => lnparams(a),
        Level::Max(a, b) => {
            let x = lnparams(a);
            let y = lnparams(b);
            if x > y {
                x
            } else {
                y
            }
        }
        Level::IMax(a, b) => {
            let x = lnparams(a);
            let y = lnparams(b);
            if x > y {
                x
            } else {
                y
            }
        }
    }
}

fn leval(l: &Level, assign: &[u64]) -> u64 {
    match l {
        Level::Zero => 0,
        Level::Param(i) => assign[*i as usize],
        Level::Succ(a) => leval(a, assign) + 1,
        Level::Max(a, b) => {
            let x = leval(a, assign);
            let y = leval(b, assign);
            if x > y {
                x
            } else {
                y
            }
        }
        Level::IMax(a, b) => {
            let y = leval(b, assign);
            if y == 0 {
                0
            } else {
                let x = leval(a, assign);
                if x > y {
                    x
                } else {
                    y
                }
            }
        }
    }
}

// Compara dois universos em todas as atribuições dos parâmetros em 0..=K+1, onde K limita os sucessores. Como os
// níveis são funções lineares por partes com quebras em diferenças <= K, isso decide a relação.
// mode 0: a == b; mode 1: a >= b.
fn lcompare(a: &Level, b: &Level, mode: u32) -> bool {
    let np = {
        let x = lnparams(a);
        let y = lnparams(b);
        if x > y {
            x
        } else {
            y
        }
    } as usize;
    let k = ldepth(a) + ldepth(b) + 1;
    let mut assign: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < np {
        assign.push(0);
        i += 1;
    }
    loop {
        let x = leval(a, &assign);
        let y = leval(b, &assign);
        let ok = if mode == 0 { x == y } else { x >= y };
        if !ok {
            return false;
        }
        // próxima atribuição
        let mut j = 0;
        loop {
            if j == np {
                return true;
            }
            if assign[j] < k {
                assign[j] += 1;
                break;
            }
            assign[j] = 0;
            j += 1;
        }
    }
}

pub fn level_eq(a: &Level, b: &Level) -> bool {
    if a == b {
        return true;
    }
    lcompare(a, b, 0)
}

pub fn level_geq(a: &Level, b: &Level) -> bool {
    lcompare(a, b, 1)
}

pub fn level_is_zero(l: &Level) -> bool {
    level_eq(l, &Level::Zero)
}

pub fn level_never_zero(l: &Level) -> bool {
    level_geq(l, &lsucc(&Level::Zero))
}

pub fn level_inst(l: &Level, s: &[Level]) -> Level {
    match l {
        Level::Zero => Level::Zero,
        Level::Param(i) => {
            if (*i as usize) < s.len() {
                s[*i as usize].clone()
            } else {
                l.clone()
            }
        }
        Level::Succ(a) => lsucc(&level_inst(a, s)),
        Level::Max(a, b) => lmax(&level_inst(a, s), &level_inst(b, s)),
        Level::IMax(a, b) => limax(&level_inst(a, s), &level_inst(b, s)),
    }
}

fn lhash(l: &Level) -> u64 {
    match l {
        Level::Zero => 7,
        Level::Param(i) => mix(11, *i as u64),
        Level::Succ(a) => mix(13, lhash(a)),
        Level::Max(a, b) => mix(mix(17, lhash(a)), lhash(b)),
        Level::IMax(a, b) => mix(mix(19, lhash(a)), lhash(b)),
    }
}

pub fn show_level(l: &Level, names: &[String]) -> String {
    match l {
        Level::Zero => "0".to_string(),
        Level::Param(i) => {
            if (*i as usize) < names.len() {
                names[*i as usize].clone()
            } else {
                format!("u{}", i)
            }
        }
        Level::Succ(a) => format!("{}+1", show_level(a, names)),
        Level::Max(a, b) => format!("(max {} {})", show_level(a, names), show_level(b, names)),
        Level::IMax(a, b) => format!("(imax {} {})", show_level(a, names), show_level(b, names)),
    }
}

// ------------------------------------------------------------------------------------------- termos

fn mix(h: u64, x: u64) -> u64 {
    let v = h ^ x.wrapping_add(0x9e37_79b9_7f4a_7c15).wrapping_add(h << 6).wrapping_add(h >> 2);
    v.wrapping_mul(0x0100_0000_01b3)
}

pub type E = Rc<Expr>;

pub struct Expr {
    pub k: K,
    pub lbr: u32,    // 1 + o maior índice de de Bruijn solto
    pub fv: bool,    // tem variável livre (FVar)
    pub lp: bool,    // tem parâmetro de universo
    pub hash: u64,
}

pub enum K {
    BVar(u32),
    FVar(u32),
    Sort(Level),
    Const(u32, Rc<Vec<Level>>),
    App(E, E),
    Lam(E, E),
    Pi(E, E),
    Let(E, E, E),
    Lit(Nat),
    Proj(u32, u32, E), // campo i de uma estrutura (indutivo de um construtor, sem índices)
}

fn level_has_param(l: &Level) -> bool {
    lnparams(l) > 0
}

pub fn mk_bvar(i: u32) -> E {
    Rc::new(Expr { k: K::BVar(i), lbr: i + 1, fv: false, lp: false, hash: mix(23, i as u64) })
}

pub fn mk_fvar(i: u32) -> E {
    Rc::new(Expr { k: K::FVar(i), lbr: 0, fv: true, lp: false, hash: mix(29, i as u64) })
}

pub fn mk_sort(l: Level) -> E {
    let h = mix(31, lhash(&l));
    let lp = level_has_param(&l);
    Rc::new(Expr { k: K::Sort(l), lbr: 0, fv: false, lp, hash: h })
}

pub fn mk_const(c: u32, ls: Rc<Vec<Level>>) -> E {
    let mut h = mix(37, c as u64);
    let mut lp = false;
    for l in ls.iter() {
        h = mix(h, lhash(l));
        if level_has_param(l) {
            lp = true;
        }
    }
    Rc::new(Expr { k: K::Const(c, ls), lbr: 0, fv: false, lp, hash: h })
}

pub fn mk_const0(c: u32) -> E {
    mk_const(c, Rc::new(Vec::new()))
}

fn umax(a: u32, b: u32) -> u32 {
    if a > b {
        a
    } else {
        b
    }
}

fn under(b: u32) -> u32 {
    if b > 0 {
        b - 1
    } else {
        0
    }
}

pub fn mk_app(f: E, a: E) -> E {
    let lbr = umax(f.lbr, a.lbr);
    let fv = f.fv || a.fv;
    let lp = f.lp || a.lp;
    let h = mix(mix(41, f.hash), a.hash);
    Rc::new(Expr { k: K::App(f, a), lbr, fv, lp, hash: h })
}

pub fn mk_lam(t: E, b: E) -> E {
    let lbr = umax(t.lbr, under(b.lbr));
    let fv = t.fv || b.fv;
    let lp = t.lp || b.lp;
    let h = mix(mix(43, t.hash), b.hash);
    Rc::new(Expr { k: K::Lam(t, b), lbr, fv, lp, hash: h })
}

pub fn mk_pi(t: E, b: E) -> E {
    let lbr = umax(t.lbr, under(b.lbr));
    let fv = t.fv || b.fv;
    let lp = t.lp || b.lp;
    let h = mix(mix(47, t.hash), b.hash);
    Rc::new(Expr { k: K::Pi(t, b), lbr, fv, lp, hash: h })
}

pub fn mk_let(t: E, v: E, b: E) -> E {
    let lbr = umax(umax(t.lbr, v.lbr), under(b.lbr));
    let fv = t.fv || v.fv || b.fv;
    let lp = t.lp || v.lp || b.lp;
    let h = mix(mix(mix(53, t.hash), v.hash), b.hash);
    Rc::new(Expr { k: K::Let(t, v, b), lbr, fv, lp, hash: h })
}

pub fn mk_lit(n: Nat) -> E {
    let h = match &n {
        Nat::Small(x) => mix(59, *x),
        Nat::Big(v) => mix(61, v.len() as u64),
    };
    Rc::new(Expr { k: K::Lit(n), lbr: 0, fv: false, lp: false, hash: h })
}

pub fn mk_proj(s: u32, i: u32, e: E) -> E {
    let h = mix(mix(mix(67, s as u64), i as u64), e.hash);
    let (lbr, fv, lp) = (e.lbr, e.fv, e.lp);
    Rc::new(Expr { k: K::Proj(s, i, e), lbr, fv, lp, hash: h })
}

pub fn mk_app_n(f: &E, args: &[E]) -> E {
    let mut r = f.clone();
    for a in args {
        r = mk_app(r, a.clone());
    }
    r
}

// f a1 .. an  ->  (f, [a1, .., an])
pub fn spine(e: &E) -> (E, Vec<E>) {
    let mut n = 0;
    let mut p = e;
    while let K::App(f, _) = &p.k {
        n += 1;
        p = f;
    }
    let mut args: Vec<E> = Vec::with_capacity(n);
    let mut cur = e.clone();
    loop {
        let next = match &cur.k {
            K::App(f, a) => {
                args.push(a.clone());
                f.clone()
            }
            _ => break,
        };
        cur = next;
    }
    args.reverse();
    (cur, args)
}

pub fn head_const(e: &E) -> Option<u32> {
    let mut cur = e;
    loop {
        match &cur.k {
            K::App(f, _) => cur = f,
            K::Const(c, _) => return Some(*c),
            _ => return None,
        }
    }
}

pub fn expr_eq(a: &E, b: &E) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    if a.hash != b.hash {
        return false;
    }
    match (&a.k, &b.k) {
        (K::BVar(x), K::BVar(y)) => x == y,
        (K::FVar(x), K::FVar(y)) => x == y,
        (K::Sort(x), K::Sort(y)) => x == y,
        (K::Const(x, xs), K::Const(y, ys)) => {
            if x != y || xs.len() != ys.len() {
                return false;
            }
            let mut i = 0;
            while i < xs.len() {
                if xs[i] != ys[i] {
                    return false;
                }
                i += 1;
            }
            true
        }
        (K::App(f, x), K::App(g, y)) => expr_eq(f, g) && expr_eq(x, y),
        (K::Lam(t, x), K::Lam(u, y)) => expr_eq(t, u) && expr_eq(x, y),
        (K::Pi(t, x), K::Pi(u, y)) => expr_eq(t, u) && expr_eq(x, y),
        (K::Let(t, v, x), K::Let(u, w, y)) => expr_eq(t, u) && expr_eq(v, w) && expr_eq(x, y),
        (K::Lit(x), K::Lit(y)) => x.eq(y),
        (K::Proj(s, i, x), K::Proj(t, j, y)) => s == t && i == j && expr_eq(x, y),
        _ => false,
    }
}

// Substitui as variáveis ligadas 0..n-1 (acima de `off`) por vals; vals[n-1] é a de índice 0. vals são fechados.
fn inst_core(e: &E, off: u32, vals: &[E]) -> E {
    if e.lbr <= off {
        return e.clone();
    }
    let n = vals.len() as u32;
    match &e.k {
        K::BVar(i) => {
            let i = *i;
            if i < off {
                e.clone()
            } else if i - off < n {
                vals[(n - 1 - (i - off)) as usize].clone()
            } else {
                mk_bvar(i - n)
            }
        }
        K::App(f, a) => mk_app(inst_core(f, off, vals), inst_core(a, off, vals)),
        K::Lam(t, b) => mk_lam(inst_core(t, off, vals), inst_core(b, off + 1, vals)),
        K::Pi(t, b) => mk_pi(inst_core(t, off, vals), inst_core(b, off + 1, vals)),
        K::Let(t, v, b) => mk_let(inst_core(t, off, vals), inst_core(v, off, vals), inst_core(b, off + 1, vals)),
        K::Proj(s, i, x) => mk_proj(*s, *i, inst_core(x, off, vals)),
        _ => e.clone(),
    }
}

pub fn instantiate(e: &E, vals: &[E]) -> E {
    if vals.is_empty() {
        return e.clone();
    }
    inst_core(e, 0, vals)
}

pub fn instantiate1(e: &E, v: &E) -> E {
    let vals = vec![v.clone()];
    inst_core(e, 0, &vals)
}

// Troca as FVars fvs[j] por BVar(off + n - 1 - j).
fn abst_core(e: &E, off: u32, fvs: &[u32]) -> E {
    if !e.fv {
        return e.clone();
    }
    match &e.k {
        K::FVar(id) => {
            let n = fvs.len();
            let mut j = n;
            while j > 0 {
                j -= 1;
                if fvs[j] == *id {
                    return mk_bvar(off + (n - 1 - j) as u32);
                }
            }
            e.clone()
        }
        K::App(f, a) => mk_app(abst_core(f, off, fvs), abst_core(a, off, fvs)),
        K::Lam(t, b) => mk_lam(abst_core(t, off, fvs), abst_core(b, off + 1, fvs)),
        K::Pi(t, b) => mk_pi(abst_core(t, off, fvs), abst_core(b, off + 1, fvs)),
        K::Let(t, v, b) => mk_let(abst_core(t, off, fvs), abst_core(v, off, fvs), abst_core(b, off + 1, fvs)),
        K::Proj(s, i, x) => mk_proj(*s, *i, abst_core(x, off, fvs)),
        _ => e.clone(),
    }
}

pub fn abstract_fvars(e: &E, fvs: &[u32]) -> E {
    abst_core(e, 0, fvs)
}

pub fn inst_lparams(e: &E, s: &[Level]) -> E {
    if !e.lp || s.is_empty() {
        return e.clone();
    }
    match &e.k {
        K::Sort(l) => mk_sort(level_inst(l, s)),
        K::Const(c, ls) => {
            let mut v = Vec::with_capacity(ls.len());
            for l in ls.iter() {
                v.push(level_inst(l, s));
            }
            mk_const(*c, Rc::new(v))
        }
        K::App(f, a) => mk_app(inst_lparams(f, s), inst_lparams(a, s)),
        K::Lam(t, b) => mk_lam(inst_lparams(t, s), inst_lparams(b, s)),
        K::Pi(t, b) => mk_pi(inst_lparams(t, s), inst_lparams(b, s)),
        K::Let(t, v, b) => mk_let(inst_lparams(t, s), inst_lparams(v, s), inst_lparams(b, s)),
        K::Proj(st, i, x) => mk_proj(*st, *i, inst_lparams(x, s)),
        _ => e.clone(),
    }
}

fn mentions_const(e: &E, c: u32) -> bool {
    match &e.k {
        K::Const(x, _) => *x == c,
        K::App(f, a) => mentions_const(f, c) || mentions_const(a, c),
        K::Lam(t, b) => mentions_const(t, c) || mentions_const(b, c),
        K::Pi(t, b) => mentions_const(t, c) || mentions_const(b, c),
        K::Let(t, v, b) => mentions_const(t, c) || mentions_const(v, c) || mentions_const(b, c),
        K::Proj(_, _, x) => mentions_const(x, c),
        _ => false,
    }
}

// ------------------------------------------------------------------------------------------- ambiente

pub struct RecRule {
    pub nfields: usize,
    pub rhs: E, // λ params motive minors fields, ...
}

pub enum Kind {
    Axiom,                     // `extern`: constante sem valor (primitivas de IO, String)
    Defn(E, u32),              // valor e altura
    Thm(E),
    Ind(usize, usize, Vec<u32>), // nparams, nindices, construtores
    Ctor(u32, usize, usize, usize), // indutivo, índice, nparams, nfields
    Rec(u32, usize, usize, usize, Vec<RecRule>), // indutivo, nparams, nindices, nminors, regras
}

pub struct Const {
    pub name: String,
    pub lparams: Vec<String>,
    pub ty: E,
    pub kind: Kind,
}

pub struct Env {
    pub consts: Vec<Const>,
    pub names: HashMap<String, u32>,
    pub nat: u32,
    pub nat_zero: u32,
    pub nat_succ: u32,
    pub nat_ops: Vec<(u32, u32)>, // (constante, operação): 0 add 1 sub 2 mul 3 div 4 mod 5 beq 6 ble
    pub bool_true: u32,
    pub bool_false: u32,
}

pub const NONE: u32 = u32::MAX;

impl Env {
    pub fn new() -> Env {
        Env {
            consts: Vec::new(),
            names: HashMap::new(),
            nat: NONE,
            nat_zero: NONE,
            nat_succ: NONE,
            nat_ops: Vec::new(),
            bool_true: NONE,
            bool_false: NONE,
        }
    }

    pub fn find(&self, name: &str) -> Option<u32> {
        match self.names.get(name) {
            Some(i) => Some(*i),
            None => None,
        }
    }

    // Registra um nome provisório para que os construtores de um indutivo o citem antes de ele existir.
    pub fn reserve(&mut self, name: &str, lparams: Vec<String>, ty: E) -> u32 {
        let id = self.consts.len() as u32;
        self.names.insert(name.to_string(), id);
        self.consts.push(Const { name: name.to_string(), lparams, ty, kind: Kind::Axiom });
        id
    }

    pub fn unreserve(&mut self, id: u32) {
        let c = self.consts.pop();
        if let Some(c) = c {
            self.names.remove(c.name.as_str());
        }
        let _ = id;
    }

    fn push(&mut self, c: Const) -> Result<u32, String> {
        if self.names.contains_key(c.name.as_str()) {
            return Err(format!("`{}` já foi declarada", c.name));
        }
        let id = self.consts.len() as u32;
        self.names.insert(c.name.clone(), id);
        let name = c.name.clone();
        self.consts.push(c);
        self.register_special(name.as_str(), id);
        Ok(id)
    }

    fn register_special(&mut self, name: &str, id: u32) {
        if name == "Nat" {
            self.nat = id;
        } else if name == "Nat.zero" {
            self.nat_zero = id;
        } else if name == "Nat.succ" {
            self.nat_succ = id;
        } else if name == "Bool.true" {
            self.bool_true = id;
        } else if name == "Bool.false" {
            self.bool_false = id;
        } else if name == "Nat.add" {
            self.nat_ops.push((id, 0));
        } else if name == "Nat.sub" {
            self.nat_ops.push((id, 1));
        } else if name == "Nat.mul" {
            self.nat_ops.push((id, 2));
        } else if name == "Nat.div" {
            self.nat_ops.push((id, 3));
        } else if name == "Nat.mod" {
            self.nat_ops.push((id, 4));
        } else if name == "Nat.beq" {
            self.nat_ops.push((id, 5));
        } else if name == "Nat.ble" {
            self.nat_ops.push((id, 6));
        }
    }

    fn height_of(&self, e: &E) -> u32 {
        match &e.k {
            K::Const(c, _) => match &self.consts[*c as usize].kind {
                Kind::Defn(_, h) => *h,
                _ => 0,
            },
            K::App(f, a) => umax(self.height_of(f), self.height_of(a)),
            K::Lam(t, b) => umax(self.height_of(t), self.height_of(b)),
            K::Pi(t, b) => umax(self.height_of(t), self.height_of(b)),
            K::Let(t, v, b) => umax(umax(self.height_of(t), self.height_of(v)), self.height_of(b)),
            K::Proj(_, _, x) => self.height_of(x),
            _ => 0,
        }
    }

    pub fn add_axiom(&mut self, name: &str, lparams: Vec<String>, ty: E, check: bool) -> Result<u32, String> {
        if check {
            let mut tc = Tc::new(self, lparams.len() as u32);
            tc.ensure_type(&ty)?;
        }
        self.push(Const { name: name.to_string(), lparams, ty, kind: Kind::Axiom })
    }

    pub fn add_defn(
        &mut self,
        name: &str,
        lparams: Vec<String>,
        ty: E,
        val: E,
        is_thm: bool,
        check: bool,
    ) -> Result<u32, String> {
        if check {
            let mut tc = Tc::new(self, lparams.len() as u32);
            let s = tc.ensure_type(&ty)?;
            if is_thm && !level_is_zero(&s) {
                return Err(format!("o tipo do teorema `{}` não é uma proposição", name));
            }
            let vt = tc.infer(&val, false)?;
            if !tc.is_def_eq(&vt, &ty) {
                return Err(format!(
                    "o valor de `{}` tem tipo\n  {}\nmas era esperado\n  {}",
                    name,
                    self.show(&vt),
                    self.show(&ty)
                ));
            }
        }
        let kind = if is_thm {
            Kind::Thm(val)
        } else {
            let h = self.height_of(&val) + 1;
            Kind::Defn(val, h)
        };
        self.push(Const { name: name.to_string(), lparams, ty, kind })
    }

    // Um tipo indutivo (não mútuo, não aninhado). `ty` = Π params, Π índices, Sort l; cada construtor tem tipo
    // Π params, Π campos, I params índices. Gera I, os construtores, I.rec e I.casesOn.
    pub fn add_inductive(
        &mut self,
        name: &str,
        lparams: Vec<String>,
        nparams: usize,
        ty: E,
        ctors: Vec<(String, E)>,
        check: bool,
    ) -> Result<(), String> {
        let nl = lparams.len() as u32;
        let ind_id = self.consts.len() as u32;
        let first_ctor = ind_id + 1;
        let rec_id = first_ctor + ctors.len() as u32;
        // Pré-registra o indutivo para que os tipos dos construtores possam checar.
        let ctor_ids: Vec<u32> = {
            let mut v = Vec::new();
            let mut i = 0;
            while i < ctors.len() {
                v.push(first_ctor + i as u32);
                i += 1;
            }
            v
        };
        if check {
            let mut tc = Tc::new(self, nl);
            tc.ensure_type(&ty)?;
        }
        let nindices;
        {
            // conta índices e acha o universo
            let mut cur = ty.clone();
            let mut n = 0;
            loop {
                let next = match &cur.k {
                    K::Pi(_, b) => b.clone(),
                    _ => break,
                };
                cur = next;
                n += 1;
            }
            if n < nparams {
                return Err(format!("`{}` tem menos binders que parâmetros", name));
            }
            nindices = n - nparams;
        }
        self.push(Const {
            name: name.to_string(),
            lparams: lparams.clone(),
            ty: ty.clone(),
            kind: Kind::Ind(nparams, nindices, ctor_ids.clone()),
        })?;
        // construtores (checados com o indutivo já no ambiente)
        let mut infos: Vec<(usize, Vec<bool>)> = Vec::new(); // nfields, recursivo?
        let mut idx = 0;
        for (cname, cty) in &ctors {
            if check {
                let mut tc = Tc::new(self, nl);
                tc.ensure_type(cty)?;
            }
            let info = self.ctor_shape(name, ind_id, nparams, cty, check, &ty)?;
            infos.push(info);
            let full = format!("{}.{}", name, cname);
            let nf = infos[idx].0;
            self.push(Const {
                name: full,
                lparams: lparams.clone(),
                ty: cty.clone(),
                kind: Kind::Ctor(ind_id, idx, nparams, nf),
            })?;
            idx += 1;
        }
        // recursor
        let (rec_lparams, rec_ty, rules, elim_large) =
            self.build_rec(name, &lparams, ind_id, nparams, nindices, &ty, &ctors, &infos, rec_id)?;
        let nminors = ctors.len();
        self.push(Const {
            name: format!("{}.rec", name),
            lparams: rec_lparams.clone(),
            ty: rec_ty.clone(),
            kind: Kind::Rec(ind_id, nparams, nindices, nminors, rules),
        })?;
        // casesOn: motive, índices, alvo, menores sem hipóteses de indução
        let (cty, cval) = self.build_cases_on(ind_id, rec_id, nparams, nindices, &infos, &rec_ty, elim_large);
        self.add_defn(&format!("{}.casesOn", name), rec_lparams, cty, cval, false, check)?;
        Ok(())
    }

    // Abre os binders de um tipo de construtor e devolve (nº de campos, quais são recursivos).
    fn ctor_shape(
        &self,
        name: &str,
        ind: u32,
        nparams: usize,
        cty: &E,
        check: bool,
        ind_ty: &E,
    ) -> Result<(usize, Vec<bool>), String> {
        let mut tc = Tc::new(self, 0);
        let mut fvs: Vec<u32> = Vec::new();
        let mut cur = cty.clone();
        let mut ind_cur = ind_ty.clone();
        let mut i = 0;
        let mut recs: Vec<bool> = Vec::new();
        loop {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &tc.fvar_exprs(&fvs));
            if i < nparams {
                if check {
                    let pd = match &ind_cur.k {
                        K::Pi(pd, pb) => {
                            let r = instantiate(pd, &tc.fvar_exprs(&fvs));
                            ind_cur = pb.clone();
                            r
                        }
                        _ => return Err(format!("parâmetros inconsistentes em `{}`", name)),
                    };
                    if !expr_eq(&pd, &d) {
                        return Err(format!("os parâmetros de um construtor de `{}` não batem", name));
                    }
                }
            } else {
                // campo: recursivo se for I ...; senão não pode mencionar I (positividade estrita)
                let is_rec = head_const(&d) == Some(ind);
                if !is_rec && mentions_const(&d, ind) {
                    return Err(format!("`{}` ocorre de forma não positiva num construtor", name));
                }
                recs.push(is_rec);
            }
            let fv = tc.new_fvar(d);
            fvs.push(fv);
            cur = b;
            i += 1;
        }
        if i < nparams {
            return Err(format!("construtor de `{}` com poucos parâmetros", name));
        }
        let res = instantiate(&cur, &tc.fvar_exprs(&fvs));
        if head_const(&res) != Some(ind) {
            return Err(format!("um construtor de `{}` não devolve `{}`", name, name));
        }
        if check {
            let (_, args) = spine(&res);
            let mut j = 0;
            while j < nparams {
                match &args[j].k {
                    K::FVar(x) if *x == fvs[j] => {}
                    _ => return Err(format!("um construtor de `{}` muda um parâmetro", name)),
                }
                j += 1;
            }
        }
        Ok((i - nparams, recs))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_rec(
        &self,
        name: &str,
        lparams: &[String],
        ind: u32,
        nparams: usize,
        nindices: usize,
        ind_ty: &E,
        ctors: &[(String, E)],
        infos: &[(usize, Vec<bool>)],
        rec_id: u32,
    ) -> Result<(Vec<String>, E, Vec<RecRule>, bool), String> {
        let nl = lparams.len();
        // universo do indutivo
        let mut cur = ind_ty.clone();
        let mut tc = Tc::new(self, nl as u32 + 1);
        let mut pfv: Vec<u32> = Vec::new();
        let mut ifv_types: Vec<E> = Vec::new();
        let mut k = 0;
        // Níveis do indutivo dentro do recursor: Param(i) vira Param(i+1) se houver o nível do motivo.
        let shift: Vec<Level> = {
            let mut v = Vec::new();
            let mut i = 0;
            while i < nl {
                v.push(Level::Param(i as u32 + 1));
                i += 1;
            }
            v
        };
        let ind_sort;
        loop {
            match &cur.k {
                K::Pi(d, b) => {
                    let d = instantiate(d, &tc.fvar_exprs(&pfv));
                    if k < nparams {
                        let f = tc.new_fvar(inst_lparams(&d, &shift));
                        pfv.push(f);
                    } else {
                        ifv_types.push(d);
                    }
                    let b = b.clone();
                    cur = b;
                    k += 1;
                    if k == nparams {
                        // os índices são abertos depois, por motivo
                    }
                }
                K::Sort(l) => {
                    ind_sort = l.clone();
                    break;
                }
                _ => return Err(format!("o tipo de `{}` não termina em Sort", name)),
            }
        }
        // Eliminação grande?
        let mut elim_large = level_never_zero(&ind_sort);
        if !elim_large {
            if ctors.is_empty() {
                elim_large = true;
            } else if ctors.len() == 1 {
                elim_large = self.prop_ctor_allows_large(&ctors[0].1, nparams);
            }
        }
        let (rec_lparams, elim_level, ind_levels) = if elim_large {
            let mut names = vec!["u_motive".to_string()];
            for n in lparams {
                names.push(n.clone());
            }
            (names, Level::Param(0), shift.clone())
        } else {
            let mut v = Vec::new();
            let mut i = 0;
            while i < nl {
                v.push(Level::Param(i as u32));
                i += 1;
            }
            (lparams.to_vec(), Level::Zero, v)
        };
        if !elim_large {
            // sem nível do motivo: refaz os parâmetros sem deslocar
            tc = Tc::new(self, nl as u32);
            pfv.clear();
            let mut cur2 = ind_ty.clone();
            let mut j = 0;
            while j < nparams {
                let (d, b) = match &cur2.k {
                    K::Pi(d, b) => (d.clone(), b.clone()),
                    _ => break,
                };
                let d = instantiate(&d, &tc.fvar_exprs(&pfv));
                let f = tc.new_fvar(d);
                pfv.push(f);
                cur2 = b;
                j += 1;
            }
        }
        let ind_c = mk_const(ind, Rc::new(ind_levels.clone()));
        let params_e = tc.fvar_exprs(&pfv);
        let ind_app_params = mk_app_n(&ind_c, &params_e);
        // índices do tipo, instanciados com os params
        let mut ind_rest = ind_ty.clone();
        let mut j = 0;
        while j < nparams {
            let b = match &ind_rest.k {
                K::Pi(_, b) => b.clone(),
                _ => break,
            };
            ind_rest = b;
            j += 1;
        }
        let ind_rest = inst_lparams(&instantiate(&ind_rest, &params_e), &ind_levels);
        // motivo: Π índices, Π (x : I params índices), Sort elim
        let motive_ty = {
            let mut ifs: Vec<u32> = Vec::new();
            let mut cur = ind_rest.clone();
            let mut t = 0;
            while t < nindices {
                let (d, b) = match &cur.k {
                    K::Pi(d, b) => (d.clone(), b.clone()),
                    _ => break,
                };
                let d = instantiate(&d, &tc.fvar_exprs(&ifs));
                let f = tc.new_fvar(d);
                ifs.push(f);
                cur = b;
                t += 1;
            }
            let major_ty = mk_app_n(&ind_app_params, &tc.fvar_exprs(&ifs));
            let mf = tc.new_fvar(major_ty);
            ifs.push(mf);
            tc.mk_pi_fvars(&ifs, &mk_sort(elim_level.clone()))
        };
        let motive = tc.new_fvar(motive_ty);
        let motive_e = mk_fvar(motive);
        // menores
        let mut minors: Vec<u32> = Vec::new();
        let mut rule_parts: Vec<(Vec<u32>, E)> = Vec::new(); // (campos, corpo) por construtor
        let mut ci = 0;
        while ci < ctors.len() {
            let cty = inst_lparams(&ctors[ci].1, &ind_levels);
            let ctor_c = mk_const(rec_id - ctors.len() as u32 + ci as u32, Rc::new(ind_levels.clone()));
            // instancia params
            let mut cur = cty.clone();
            let mut j = 0;
            while j < nparams {
                let b = match &cur.k {
                    K::Pi(_, b) => b.clone(),
                    _ => break,
                };
                cur = b;
                j += 1;
            }
            let mut cur = instantiate(&cur, &params_e);
            let mut fields: Vec<u32> = Vec::new();
            let mut f = 0;
            while f < infos[ci].0 {
                let (d, b) = match &cur.k {
                    K::Pi(d, b) => (d.clone(), b.clone()),
                    _ => break,
                };
                let fv = tc.new_fvar(d);
                fields.push(fv);
                cur = instantiate1(&b, &mk_fvar(fv));
                f += 1;
            }
            // cur = I params idx
            let (_, res_args) = spine(&cur);
            let res_idx: Vec<E> = res_args[nparams..].to_vec();
            let ctor_app = mk_app_n(&mk_app_n(&ctor_c, &params_e), &tc.fvar_exprs(&fields));
            let mut ihs: Vec<u32> = Vec::new();
            let mut f = 0;
            while f < fields.len() {
                if infos[ci].1[f] {
                    let fty = tc.lctx[fields[f] as usize].clone();
                    let (_, fargs) = spine(&fty);
                    let idx: Vec<E> = fargs[nparams..].to_vec();
                    let mut a = idx.clone();
                    a.push(mk_fvar(fields[f]));
                    let ih = tc.new_fvar(mk_app_n(&motive_e, &a));
                    ihs.push(ih);
                }
                f += 1;
            }
            let mut ra = res_idx.clone();
            ra.push(ctor_app);
            let concl = mk_app_n(&motive_e, &ra);
            let mut binders = fields.clone();
            for h in &ihs {
                binders.push(*h);
            }
            let minor_ty = tc.mk_pi_fvars(&binders, &concl);
            let m = tc.new_fvar(minor_ty);
            minors.push(m);
            rule_parts.push((fields, mk_fvar(m)));
            ci += 1;
        }
        // índices e alvo
        let mut ifs: Vec<u32> = Vec::new();
        let mut cur = ind_rest.clone();
        let mut t = 0;
        while t < nindices {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &tc.fvar_exprs(&ifs));
            let f = tc.new_fvar(d);
            ifs.push(f);
            cur = b;
            t += 1;
        }
        let major = tc.new_fvar(mk_app_n(&ind_app_params, &tc.fvar_exprs(&ifs)));
        let mut concl_args = tc.fvar_exprs(&ifs);
        concl_args.push(mk_fvar(major));
        let concl = mk_app_n(&motive_e, &concl_args);
        let mut all: Vec<u32> = pfv.clone();
        all.push(motive);
        for m in &minors {
            all.push(*m);
        }
        for i in &ifs {
            all.push(*i);
        }
        all.push(major);
        let rec_ty = tc.mk_pi_fvars(&all, &concl);
        // regras: λ params motive minors campos, minor campos (rec params motive minors idx campo)...
        let rec_levels: Vec<Level> = {
            let mut v = Vec::new();
            let mut i = 0;
            while i < rec_lparams.len() {
                v.push(Level::Param(i as u32));
                i += 1;
            }
            v
        };
        let rec_c = mk_const(rec_id, Rc::new(rec_levels));
        let mut prefix: Vec<E> = params_e.clone();
        prefix.push(motive_e.clone());
        for m in &minors {
            prefix.push(mk_fvar(*m));
        }
        let rec_prefix = mk_app_n(&rec_c, &prefix);
        let mut rules: Vec<RecRule> = Vec::new();
        let mut ci = 0;
        while ci < rule_parts.len() {
            let (fields, minor) = (&rule_parts[ci].0, &rule_parts[ci].1);
            let mut args = tc.fvar_exprs(fields);
            let mut f = 0;
            while f < fields.len() {
                if infos[ci].1[f] {
                    let fty = tc.lctx[fields[f] as usize].clone();
                    let (_, fargs) = spine(&fty);
                    let mut a: Vec<E> = fargs[nparams..].to_vec();
                    a.push(mk_fvar(fields[f]));
                    args.push(mk_app_n(&rec_prefix, &a));
                }
                f += 1;
            }
            let body = mk_app_n(minor, &args);
            let mut binders: Vec<u32> = pfv.clone();
            binders.push(motive);
            for m in &minors {
                binders.push(*m);
            }
            for x in fields {
                binders.push(*x);
            }
            let rhs = tc.mk_lam_fvars(&binders, &body);
            rules.push(RecRule { nfields: fields.len(), rhs });
            ci += 1;
        }
        Ok((rec_lparams, rec_ty, rules, elim_large))
    }

    // Uma proposição de um só construtor elimina para qualquer universo se cada campo for prova ou aparecer
    // nos índices do resultado.
    fn prop_ctor_allows_large(&self, cty: &E, nparams: usize) -> bool {
        let mut tc = Tc::new(self, 64);
        let mut fvs: Vec<u32> = Vec::new();
        let mut cur = cty.clone();
        let mut i = 0;
        loop {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &tc.fvar_exprs(&fvs));
            let f = tc.new_fvar(d);
            fvs.push(f);
            cur = b;
            i += 1;
        }
        let res = instantiate(&cur, &tc.fvar_exprs(&fvs));
        let (_, args) = spine(&res);
        let mut j = nparams;
        while j < i {
            let fty = tc.lctx[fvs[j] as usize].clone();
            let is_prop = match tc.infer(&fty, true) {
                Ok(s) => match &tc.whnf(&s).k {
                    K::Sort(l) => level_is_zero(l),
                    _ => false,
                },
                Err(_) => false,
            };
            let mut in_idx = false;
            let mut a = nparams;
            while a < args.len() {
                if let K::FVar(x) = &args[a].k {
                    if *x == fvs[j] {
                        in_idx = true;
                    }
                }
                a += 1;
            }
            if !is_prop && !in_idx {
                return false;
            }
            j += 1;
        }
        true
    }

    // casesOn params motive índices alvo menores := rec params motive (λ campos ihs, menor campos) índices alvo
    fn build_cases_on(
        &self,
        _ind: u32,
        rec_id: u32,
        nparams: usize,
        nindices: usize,
        infos: &[(usize, Vec<bool>)],
        rec_ty: &E,
        _elim_large: bool,
    ) -> (E, E) {
        let nminors = infos.len();
        let mut tc = Tc::new(self, 64);
        // abre o tipo do recursor
        let mut fvs: Vec<u32> = Vec::new();
        let mut cur = rec_ty.clone();
        loop {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &tc.fvar_exprs(&fvs));
            let f = tc.new_fvar(d);
            fvs.push(f);
            cur = b;
        }
        let concl = instantiate(&cur, &tc.fvar_exprs(&fvs));
        let params: Vec<u32> = fvs[..nparams].to_vec();
        let motive = fvs[nparams];
        let rec_minors: Vec<u32> = fvs[nparams + 1..nparams + 1 + nminors].to_vec();
        let idx_major: Vec<u32> = fvs[nparams + 1 + nminors..].to_vec();
        let _ = nindices;
        // menores do casesOn: o tipo do menor do rec sem as hipóteses de indução
        let mut cminors: Vec<u32> = Vec::new();
        let mut lam_minors: Vec<E> = Vec::new();
        let mut ci = 0;
        while ci < nminors {
            let mty = tc.lctx[rec_minors[ci] as usize].clone();
            // abre campos e ihs
            let nf = infos[ci].0;
            let mut nih = 0;
            for r in &infos[ci].1 {
                if *r {
                    nih += 1;
                }
            }
            let mut ffs: Vec<u32> = Vec::new();
            let mut cur = mty.clone();
            let mut j = 0;
            while j < nf + nih {
                let (d, b) = match &cur.k {
                    K::Pi(d, b) => (d.clone(), b.clone()),
                    _ => break,
                };
                let d = instantiate(&d, &tc.fvar_exprs(&ffs));
                let f = tc.new_fvar(d);
                ffs.push(f);
                cur = b;
                j += 1;
            }
            let concl_m = instantiate(&cur, &tc.fvar_exprs(&ffs));
            let fields: Vec<u32> = ffs[..nf].to_vec();
            let cm_ty = tc.mk_pi_fvars(&fields, &concl_m);
            let cm = tc.new_fvar(cm_ty);
            cminors.push(cm);
            // λ campos ihs, cm campos
            let body = mk_app_n(&mk_fvar(cm), &tc.fvar_exprs(&fields));
            lam_minors.push(tc.mk_lam_fvars(&ffs, &body));
            ci += 1;
        }
        let rec_levels: Vec<Level> = match &self.consts.get(rec_id as usize) {
            Some(c) => {
                let mut v = Vec::new();
                let mut i = 0;
                while i < c.lparams.len() {
                    v.push(Level::Param(i as u32));
                    i += 1;
                }
                v
            }
            None => Vec::new(),
        };
        let rec_c = mk_const(rec_id, Rc::new(rec_levels));
        let mut args = tc.fvar_exprs(&params);
        args.push(mk_fvar(motive));
        for m in &lam_minors {
            args.push(m.clone());
        }
        for x in &idx_major {
            args.push(mk_fvar(*x));
        }
        let body = mk_app_n(&rec_c, &args);
        let mut binders: Vec<u32> = params.clone();
        binders.push(motive);
        for x in &idx_major {
            binders.push(*x);
        }
        for m in &cminors {
            binders.push(*m);
        }
        let ty = tc.mk_pi_fvars(&binders, &concl);
        let val = tc.mk_lam_fvars(&binders, &body);
        (ty, val)
    }

    pub fn show(&self, e: &E) -> String {
        let mut names: Vec<String> = Vec::new();
        self.show_core(e, &mut names, 0)
    }

    fn show_core(&self, e: &E, names: &mut Vec<String>, prec: u32) -> String {
        let s = match &e.k {
            K::BVar(i) => {
                let i = *i as usize;
                if i < names.len() {
                    names[names.len() - 1 - i].clone()
                } else {
                    format!("#{}", i)
                }
            }
            K::FVar(i) => format!("_x{}", i),
            K::Sort(l) => {
                if *l == Level::Zero {
                    "Prop".to_string()
                } else {
                    format!("Sort {}", show_level(l, &[]))
                }
            }
            K::Const(c, ls) => {
                let mut s = self.consts[*c as usize].name.clone();
                if !ls.is_empty() {
                    s.push_str(".{");
                    let mut first = true;
                    for l in ls.iter() {
                        if !first {
                            s.push_str(", ");
                        }
                        s.push_str(show_level(l, &[]).as_str());
                        first = false;
                    }
                    s.push('}');
                }
                return s;
            }
            K::App(_, _) => {
                let (f, args) = spine(e);
                let mut s = self.show_core(&f, names, 2);
                for a in &args {
                    s.push(' ');
                    s.push_str(self.show_core(a, names, 2).as_str());
                }
                if prec >= 2 {
                    return format!("({})", s);
                }
                return s;
            }
            K::Lam(t, b) => {
                let n = format!("x{}", names.len());
                let ts = self.show_core(t, names, 0);
                names.push(n.clone());
                let bs = self.show_core(b, names, 0);
                names.pop();
                format!("fun ({} : {}) => {}", n, ts, bs)
            }
            K::Pi(t, b) => {
                let n = format!("x{}", names.len());
                let ts = self.show_core(t, names, 1);
                names.push(n.clone());
                let bs = self.show_core(b, names, 0);
                names.pop();
                if b.lbr == 0 {
                    format!("{} → {}", ts, bs)
                } else {
                    format!("({} : {}) → {}", n, ts, bs)
                }
            }
            K::Let(t, v, b) => {
                let n = format!("x{}", names.len());
                let ts = self.show_core(t, names, 0);
                let vs = self.show_core(v, names, 0);
                names.push(n.clone());
                let bs = self.show_core(b, names, 0);
                names.pop();
                format!("let {} : {} := {}; {}", n, ts, vs, bs)
            }
            K::Lit(n) => return n.to_decimal(),
            K::Proj(_, i, x) => return format!("{}.{}", self.show_core(x, names, 2), i + 1),
        };
        if prec >= 1 {
            format!("({})", s)
        } else {
            s
        }
    }
}

// ----------------------------------------------------------------------------------- checador de tipos

pub struct Tc<'a> {
    pub env: &'a Env,
    pub lctx: Vec<E>,
    nlparams: u32,
    whnf_cache: KMap<E>,
    infer_cache: KMap<E>,
    infer_only_cache: KMap<E>,
    eq_cache: HashMap<(EKey, EKey), (), std::hash::BuildHasherDefault<KeyHasher>>,
    lp_cache: HashMap<(u32, u32), Vec<(Rc<Vec<Level>>, E)>>,
}

// Chave de cache estrutural (como os `expr_map` do kernel do Lean): termos iguais compartilham o resultado mesmo
// quando foram construídos separadamente, o que memoiza a avaliação dos `brecOn`.
#[derive(Clone)]
pub struct EKey(pub E);

impl PartialEq for EKey {
    fn eq(&self, other: &EKey) -> bool {
        expr_eq(&self.0, &other.0)
    }
}

impl Eq for EKey {}

impl std::hash::Hash for EKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.hash);
    }
}

// Os termos já carregam um hash bom; o mapa só precisa repassá-lo (o SipHash padrão custa caro aqui).
#[derive(Default)]
pub struct KeyHasher(u64);

impl std::hash::Hasher for KeyHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = self.0.rotate_left(8) ^ (*b as u64);
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = self.0.rotate_left(29) ^ x;
    }
}

type KMap<V> = HashMap<EKey, V, std::hash::BuildHasherDefault<KeyHasher>>;

fn key(e: &E) -> EKey {
    EKey(e.clone())
}

impl<'a> Tc<'a> {
    pub fn new(env: &'a Env, nlparams: u32) -> Tc<'a> {
        Tc {
            env,
            lctx: Vec::new(),
            nlparams,
            whnf_cache: HashMap::default(),
            infer_cache: HashMap::default(),
            infer_only_cache: HashMap::default(),
            eq_cache: HashMap::default(),
            lp_cache: HashMap::new(),
        }
    }

    pub fn new_fvar(&mut self, ty: E) -> u32 {
        let id = self.lctx.len() as u32;
        self.lctx.push(ty);
        id
    }

    pub fn fvar_exprs(&self, fvs: &[u32]) -> Vec<E> {
        let mut v = Vec::with_capacity(fvs.len());
        for f in fvs {
            v.push(mk_fvar(*f));
        }
        v
    }

    pub fn mk_pi_fvars(&self, fvs: &[u32], body: &E) -> E {
        let mut r = abstract_fvars(body, fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.lctx[fvs[k] as usize], &fvs[..k]);
            r = mk_pi(d, r);
        }
        r
    }

    pub fn mk_lam_fvars(&self, fvs: &[u32], body: &E) -> E {
        let mut r = abstract_fvars(body, fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.lctx[fvs[k] as usize], &fvs[..k]);
            r = mk_lam(d, r);
        }
        r
    }

    fn nat_lit_to_ctor(&self, n: &Nat) -> E {
        if n.is_zero() {
            mk_const0(self.env.nat_zero)
        } else {
            mk_app(mk_const0(self.env.nat_succ), mk_lit(n.pred()))
        }
    }

    // ----------------------------------------------------------------------------------- whnf

    fn beta(&self, f: &E, args: &[E]) -> E {
        let mut body = f.clone();
        let mut n = 0;
        while n < args.len() {
            let next = match &body.k {
                K::Lam(_, b) => b.clone(),
                _ => break,
            };
            body = next;
            n += 1;
        }
        let r = instantiate(&body, &args[..n]);
        mk_app_n(&r, &args[n..])
    }

    // `proj i (C params campos)` ~> campo i
    fn reduce_proj(&mut self, e: &E) -> Option<E> {
        let (i, x) = match &e.k {
            K::Proj(_, i, x) => (*i as usize, x.clone()),
            _ => return None,
        };
        let w = self.whnf(&x);
        let (f, args) = spine(&w);
        match &f.k {
            K::Const(c, _) => match &self.env.consts[*c as usize].kind {
                Kind::Ctor(_, _, np, nf) if args.len() == np + nf && i < *nf => Some(args[np + i].clone()),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn whnf_core(&mut self, e: &E) -> E {
        match &e.k {
            K::App(_, _) => {}
            K::Proj(_, _, _) => {
                return match self.reduce_proj(e) {
                    Some(r) => self.whnf_core(&r),
                    None => e.clone(),
                };
            }
            K::Let(_, v, b) => {
                let r = instantiate1(b, v);
                return self.whnf_core(&r);
            }
            _ => return e.clone(),
        }
        let (f, args) = spine(e);
        let f2 = self.whnf_core(&f);
        let r = match &f2.k {
            K::Lam(_, _) => {
                let b = self.beta(&f2, &args);
                self.whnf_core(&b)
            }
            K::Const(c, ls) => {
                let c = *c;
                let ls = ls.clone();
                match self.iota(c, &ls, &args) {
                    Some(x) => self.whnf_core(&x),
                    None => {
                        if Rc::ptr_eq(&f, &f2) {
                            e.clone()
                        } else {
                            mk_app_n(&f2, &args)
                        }
                    }
                }
            }
            _ => {
                if Rc::ptr_eq(&f, &f2) {
                    e.clone()
                } else {
                    mk_app_n(&f2, &args)
                }
            }
        };

        r
    }

    fn iota(&mut self, c: u32, ls: &Rc<Vec<Level>>, args: &[E]) -> Option<E> {
        let env = self.env;
        let (ind, nparams, nindices, nminors, rules) = match &env.consts[c as usize].kind {
            Kind::Rec(ind, np, ni, nm, rules) => (*ind, *np, *ni, *nm, rules),
            _ => return None,
        };
        let major_idx = nparams + 1 + nminors + nindices;
        if args.len() <= major_idx {
            return None;
        }
        let mut major = self.whnf(&args[major_idx]);
        if let K::Lit(n) = &major.k {
            if ind == env.nat {
                major = self.nat_lit_to_ctor(n);
            }
        }
        let (cf, cargs) = spine(&major);
        let (cind, cidx) = match &cf.k {
            K::Const(cc, _) => match &env.consts[*cc as usize].kind {
                Kind::Ctor(ci, idx, _, _) => (*ci, *idx),
                _ => return None,
            },
            _ => return None,
        };
        if cind != ind {
            return None;
        }
        let rule = &rules[cidx];
        if cargs.len() != nparams + rule.nfields {
            return None;
        }
        let rhs = self.inst_val(c, cidx as u32, ls, &rule.rhs);
        let mut new_args: Vec<E> = args[..nparams + 1 + nminors].to_vec();
        let mut i = nparams;
        while i < cargs.len() {
            new_args.push(cargs[i].clone());
            i += 1;
        }
        let mut j = major_idx + 1;
        while j < args.len() {
            new_args.push(args[j].clone());
            j += 1;
        }
        Some(self.beta(&rhs, &new_args))
    }

    // Operações em literais Nat, como as que o kernel do Lean faz com GMP.
    fn reduce_nat_e(&mut self, e: &E) -> Option<E> {
        if !matches!(e.k, K::App(_, _)) {
            return None;
        }
        let (f, args) = spine(e);
        self.reduce_nat(&f, &args)
    }

    fn reduce_nat(&mut self, f: &E, args: &[E]) -> Option<E> {
        let c = match &f.k {
            K::Const(c, _) => *c,
            _ => return None,
        };
        if c == self.env.nat_succ && args.len() == 1 {
            let n = self.whnf_lit(&args[0])?;
            return Some(mk_lit(n.succ()));
        }
        if args.len() != 2 {
            return None;
        }
        let mut op = NONE;
        for (cc, o) in &self.env.nat_ops {
            if *cc == c {
                op = *o;
            }
        }
        if op == NONE {
            return None;
        }
        let x = self.whnf_lit(&args[0])?;
        let y = self.whnf_lit(&args[1])?;
        let r = match op {
            0 => mk_lit(x.add(&y)),
            1 => mk_lit(x.sub(&y)),
            2 => mk_lit(x.mul(&y)),
            3 => mk_lit(x.div(&y)),
            4 => mk_lit(x.rem(&y)),
            5 => self.mk_bool(x.eq(&y)),
            _ => self.mk_bool(x.le(&y)),
        };
        Some(r)
    }

    // O valor de `e` como literal, se a forma normal fraca for um literal ou `Nat.zero` (como `is_nat_lit_ext`).
    fn whnf_lit(&mut self, e: &E) -> Option<Nat> {
        let w = self.whnf(e);
        match &w.k {
            K::Lit(n) => Some(n.clone()),
            K::Const(c, _) if *c == self.env.nat_zero => Some(Nat::zero()),
            _ => None,
        }
    }

    fn mk_bool(&self, b: bool) -> E {
        mk_const0(if b { self.env.bool_true } else { self.env.bool_false })
    }

    // O corpo de uma constante com os universos instanciados, memoizado: os polimórficos (HAdd.hAdd.{0,0,0},
    // ite.{1}, List.rec...) são desdobrados milhões de vezes com os mesmos níveis.
    fn inst_val(&mut self, c: u32, slot: u32, ls: &Rc<Vec<Level>>, v: &E) -> E {
        if ls.is_empty() || !v.lp {
            return v.clone();
        }
        if let Some(list) = self.lp_cache.get(&(c, slot)) {
            for (k, r) in list {
                if Rc::ptr_eq(k, ls) || **k == **ls {
                    return r.clone();
                }
            }
        }
        let r = inst_lparams(v, ls);
        match self.lp_cache.get_mut(&(c, slot)) {
            Some(list) => list.push((ls.clone(), r.clone())),
            None => {
                self.lp_cache.insert((c, slot), vec![(ls.clone(), r.clone())]);
            }
        }
        r
    }

    fn unfold(&mut self, e: &E) -> Option<E> {
        let (f, args) = spine(e);
        self.unfold_spine(&f, &args)
    }

    fn unfold_spine(&mut self, f: &E, args: &[E]) -> Option<E> {
        let env = self.env;
        match &f.k {
            K::Const(c, ls) => match &env.consts[*c as usize].kind {
                Kind::Defn(v, _) => {
                    let v = self.inst_val(*c, u32::MAX, ls, v);
                    Some(self.beta(&v, args))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub fn whnf(&mut self, e: &E) -> E {
        match &e.k {
            K::Sort(_) | K::Pi(_, _) | K::Lam(_, _) | K::Lit(_) | K::FVar(_) | K::BVar(_) => return e.clone(),
            _ => {}
        }
        if let Some(r) = self.whnf_cache.get(&key(e)) {
            return r.clone();
        }
        let mut t = e.clone();
        let r = loop {
            let t1 = self.whnf_core(&t);
            if !matches!(t1.k, K::App(_, _) | K::Const(_, _)) {
                break t1; // nem operação de Nat nem constante para desdobrar
            }
            let (f, args) = spine(&t1);
            if let Some(v) = self.reduce_nat(&f, &args) {
                break v;
            }
            match self.unfold_spine(&f, &args) {
                Some(t2) => t = t2,
                None => break t1,
            }
        };
        self.whnf_cache.insert(key(e), r.clone());
        r
    }

    // ----------------------------------------------------------------------------------- inferência

    pub fn ensure_sort_of(&mut self, t: &E) -> Result<Level, String> {
        let w = self.whnf(t);
        match &w.k {
            K::Sort(l) => Ok(l.clone()),
            _ => Err(format!("esperava um tipo, mas tem `{}`", self.env.show(t))),
        }
    }

    // Checa que `t` é um tipo e devolve seu universo.
    pub fn ensure_type(&mut self, t: &E) -> Result<Level, String> {
        let s = self.infer(t, false)?;
        self.ensure_sort_of(&s)
    }

    pub fn infer(&mut self, e: &E, only: bool) -> Result<E, String> {
        {
            let cache = if only { &self.infer_only_cache } else { &self.infer_cache };
            if let Some(r) = cache.get(&key(e)) {
                return Ok(r.clone());
            }
        }
        let r = match &e.k {
            K::BVar(_) => return Err("variável ligada solta (bug do elaborador)".to_string()),
            K::FVar(i) => self.lctx[*i as usize].clone(),
            K::Sort(l) => {
                if lnparams(l) > self.nlparams && !only {
                    return Err("parâmetro de universo fora de escopo".to_string());
                }
                mk_sort(lsucc(l))
            }
            K::Const(c, ls) => {
                let info = &self.env.consts[*c as usize];
                if info.lparams.len() != ls.len() {
                    return Err(format!(
                        "`{}` espera {} universos e recebeu {}",
                        info.name,
                        info.lparams.len(),
                        ls.len()
                    ));
                }
                inst_lparams(&info.ty, ls)
            }
            K::Lit(_) => mk_const0(self.env.nat),
            K::App(_, _) => self.infer_app(e, only)?,
            K::Proj(st, i, x) => self.infer_proj(*st, *i, x, only)?,
            K::Lam(_, _) => self.infer_lam(e, only)?,
            K::Pi(_, _) => self.infer_pi(e, only)?,
            K::Let(t, v, b) => {
                if !only {
                    self.ensure_type(t)?;
                    let vt = self.infer(v, false)?;
                    if !self.is_def_eq(&vt, t) {
                        return Err("o valor do `let` não tem o tipo declarado".to_string());
                    }
                }
                let body = instantiate1(b, v);
                self.infer(&body, only)?
            }
        };
        if only {
            self.infer_only_cache.insert(key(e), r.clone());
        } else {
            self.infer_cache.insert(key(e), r.clone());
        }
        Ok(r)
    }

    fn infer_proj(&mut self, st: u32, i: u32, x: &E, only: bool) -> Result<E, String> {
        let env = self.env;
        let xt = self.infer(x, only)?;
        let xt = self.whnf(&xt);
        let (f, args) = spine(&xt);
        let ls = match &f.k {
            K::Const(c, ls) if *c == st => ls.clone(),
            _ => return Err(format!("projeção de algo que não é `{}`", env.consts[st as usize].name)),
        };
        let (np, ctor) = match &env.consts[st as usize].kind {
            Kind::Ind(np, 0, cs) if cs.len() == 1 => (*np, cs[0]),
            _ => return Err(format!("`{}` não é uma estrutura", env.consts[st as usize].name)),
        };
        if args.len() != np {
            return Err("projeção com parâmetros errados".to_string());
        }
        let mut t = inst_lparams(&env.consts[ctor as usize].ty, &ls);
        let mut k = 0;
        while k < np {
            t = match &t.k {
                K::Pi(_, b) => instantiate1(b, &args[k]),
                _ => return Err("construtor mal formado".to_string()),
            };
            k += 1;
        }
        let mut j = 0;
        while j < i {
            t = match &t.k {
                K::Pi(_, b) => instantiate1(b, &mk_proj(st, j, x.clone())),
                _ => return Err("índice de projeção grande demais".to_string()),
            };
            j += 1;
        }
        let ft = match &t.k {
            K::Pi(d, _) => d.clone(),
            _ => return Err("índice de projeção grande demais".to_string()),
        };
        // De uma prova (estrutura em Prop) só se projetam provas.
        if !only {
            let s = self.infer(&xt, true)?;
            if let K::Sort(l) = &self.whnf(&s).k {
                if level_is_zero(l) {
                    let fs = self.infer(&ft, true)?;
                    let is_prop = matches!(&self.whnf(&fs).k, K::Sort(l2) if level_is_zero(l2));
                    if !is_prop {
                        return Err("projeção de um dado a partir de uma prova".to_string());
                    }
                }
            }
        }
        Ok(ft)
    }

    fn infer_app(&mut self, e: &E, only: bool) -> Result<E, String> {
        let (f, args) = spine(e);
        let mut ft = self.infer(&f, only)?;
        for a in &args {
            let pi = match &ft.k {
                K::Pi(_, _) => ft.clone(),
                _ => self.whnf(&ft),
            };
            let (d, b) = match &pi.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => {
                    return Err(format!(
                        "aplicação de algo que não é função: `{}` tem tipo `{}`",
                        self.env.show(&f),
                        self.env.show(&ft)
                    ))
                }
            };
            if !only {
                let at = self.infer(a, false)?;
                if !self.is_def_eq(&at, &d) {
                    return Err(format!(
                        "argumento com tipo errado em `{}`:\n  `{}` tem tipo\n  {}\nmas era esperado\n  {}",
                        self.env.show(&f),
                        self.env.show(a),
                        self.env.show(&at),
                        self.env.show(&d)
                    ));
                }
            }
            ft = instantiate1(&b, a);
        }
        Ok(ft)
    }

    fn infer_lam(&mut self, e: &E, only: bool) -> Result<E, String> {
        let mut fvs: Vec<u32> = Vec::new();
        let mut cur = e.clone();
        loop {
            let (d, b) = match &cur.k {
                K::Lam(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &self.fvar_exprs(&fvs));
            if !only {
                self.ensure_type(&d)?;
            }
            let f = self.new_fvar(d);
            fvs.push(f);
            cur = b;
        }
        let body = instantiate(&cur, &self.fvar_exprs(&fvs));
        let bt = self.infer(&body, only)?;
        Ok(self.mk_pi_fvars(&fvs, &bt))
    }

    fn infer_pi(&mut self, e: &E, only: bool) -> Result<E, String> {
        let mut fvs: Vec<u32> = Vec::new();
        let mut levels: Vec<Level> = Vec::new();
        let mut cur = e.clone();
        loop {
            let (d, b) = match &cur.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => break,
            };
            let d = instantiate(&d, &self.fvar_exprs(&fvs));
            let s = self.infer(&d, only)?;
            levels.push(self.ensure_sort_of(&s)?);
            let f = self.new_fvar(d);
            fvs.push(f);
            cur = b;
        }
        let body = instantiate(&cur, &self.fvar_exprs(&fvs));
        let s = self.infer(&body, only)?;
        let mut l = self.ensure_sort_of(&s)?;
        let mut k = levels.len();
        while k > 0 {
            k -= 1;
            l = limax(&levels[k], &l);
        }
        Ok(mk_sort(l))
    }

    // ----------------------------------------------------------------------------- igualdade definicional

    pub fn is_def_eq(&mut self, a: &E, b: &E) -> bool {
        if expr_eq(a, b) {
            return true;
        }
        let k = (key(a), key(b));
        if self.eq_cache.contains_key(&k) {
            return true;
        }
        if self.closed_data(a, b) {
            match crate::machine::closed_def_eq(self.env, a, b) {
                Some(true) => {
                    self.eq_cache.insert(k, ());
                    return true;
                }
                Some(false) => return false,
                None => {}
            }
        }
        let r = self.def_eq_core(a, b);
        if r {
            self.eq_cache.insert(k, ());
        }
        r
    }

    // Vale tentar a máquina call-by-need (machine.rs)? Os dois lados fechados, e um deles com cara de dado (um
    // literal ou um construtor aplicado), como em `decide p =?= true`.
    fn closed_data(&self, a: &E, b: &E) -> bool {
        let closed = |e: &E| e.lbr == 0 && !e.fv && !e.lp;
        let data = |e: &E| match &e.k {
            K::Lit(_) => true,
            _ => match head_const(e) {
                Some(c) => matches!(self.env.consts[c as usize].kind, Kind::Ctor(_, _, _, _)),
                None => false,
            },
        };
        closed(a) && closed(b) && (data(a) || data(b))
    }

    fn quick(&mut self, a: &E, b: &E) -> Option<bool> {
        match (&a.k, &b.k) {
            (K::Sort(x), K::Sort(y)) => Some(level_eq(x, y)),
            (K::Lam(_, _), K::Lam(_, _)) => Some(self.def_eq_binding(a, b)),
            (K::Pi(_, _), K::Pi(_, _)) => Some(self.def_eq_binding(a, b)),
            (K::Lit(x), K::Lit(y)) => Some(x.eq(y)),
            _ => None,
        }
    }

    fn def_eq_binding(&mut self, a: &E, b: &E) -> bool {
        let mut fvs: Vec<u32> = Vec::new();
        let mut x = a.clone();
        let mut y = b.clone();
        loop {
            let (dx, bx, dy, by) = match (&x.k, &y.k) {
                (K::Lam(dx, bx), K::Lam(dy, by)) => (dx.clone(), bx.clone(), dy.clone(), by.clone()),
                (K::Pi(dx, bx), K::Pi(dy, by)) => (dx.clone(), bx.clone(), dy.clone(), by.clone()),
                _ => break,
            };
            let vals = self.fvar_exprs(&fvs);
            let dx = instantiate(&dx, &vals);
            let dy = instantiate(&dy, &vals);
            if !self.is_def_eq(&dx, &dy) {
                return false;
            }
            let f = self.new_fvar(dx);
            fvs.push(f);
            x = bx;
            y = by;
        }
        let vals = self.fvar_exprs(&fvs);
        let x = instantiate(&x, &vals);
        let y = instantiate(&y, &vals);
        self.is_def_eq(&x, &y)
    }

    fn is_proof(&mut self, e: &E) -> Option<E> {
        let t = match self.infer(e, true) {
            Ok(t) => t,
            Err(_) => return None,
        };
        let s = match self.infer(&t, true) {
            Ok(s) => s,
            Err(_) => return None,
        };
        let s = self.whnf(&s);
        match &s.k {
            K::Sort(l) => {
                if *l == Level::Zero {
                    Some(t)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn def_eq_core(&mut self, a: &E, b: &E) -> bool {
        if let Some(r) = self.quick(a, b) {
            return r;
        }
        // irrelevância de provas
        if let Some(ta) = self.is_proof(a) {
            if let Some(tb) = self.is_proof(b) {
                return self.is_def_eq(&ta, &tb);
            }
        }
        let a1 = self.whnf_core(a);
        let b1 = self.whnf_core(b);
        if !Rc::ptr_eq(&a1, a) || !Rc::ptr_eq(&b1, b) {
            if expr_eq(&a1, &b1) {
                return true;
            }
            if let Some(r) = self.quick(&a1, &b1) {
                return r;
            }
        }
        self.lazy_delta(a1, b1)
    }

    fn delta_height(&self, e: &E) -> Option<u32> {
        match head_const(e) {
            Some(c) => match &self.env.consts[c as usize].kind {
                Kind::Defn(_, h) => Some(*h),
                _ => None,
            },
            None => None,
        }
    }

    fn lazy_delta(&mut self, a0: E, b0: E) -> bool {
        let mut a = a0;
        let mut b = b0;
        loop {
            if let Some(x) = self.reduce_nat_e(&a) {
                a = x;
            }
            if let Some(y) = self.reduce_nat_e(&b) {
                b = y;
            }
            if expr_eq(&a, &b) {
                return true;
            }
            if let Some(r) = self.quick(&a, &b) {
                return r;
            }
            let ha = self.delta_height(&a);
            let hb = self.delta_height(&b);
            match (ha, hb) {
                (None, None) => break,
                (Some(_), None) => {
                    let u = self.unfold(&a).unwrap_or(a.clone());
                    a = self.whnf_core(&u);
                }
                (None, Some(_)) => {
                    let u = self.unfold(&b).unwrap_or(b.clone());
                    b = self.whnf_core(&u);
                }
                (Some(x), Some(y)) => {
                    if head_const(&a) == head_const(&b) && self.same_head_args(&a, &b) {
                        return true;
                    }
                    if x > y {
                        let u = self.unfold(&a).unwrap_or(a.clone());
                        a = self.whnf_core(&u);
                    } else if y > x {
                        let u = self.unfold(&b).unwrap_or(b.clone());
                        b = self.whnf_core(&u);
                    } else {
                        let u = self.unfold(&a).unwrap_or(a.clone());
                        a = self.whnf_core(&u);
                        let v = self.unfold(&b).unwrap_or(b.clone());
                        b = self.whnf_core(&v);
                    }
                }
            }
        }
        self.def_eq_whnf(&a, &b)
    }

    // Mesma constante na cabeça: compara universos e argumentos sem desdobrar.
    fn same_head_args(&mut self, a: &E, b: &E) -> bool {
        let (fa, xa) = spine(a);
        let (fb, xb) = spine(b);
        if xa.len() != xb.len() {
            return false;
        }
        match (&fa.k, &fb.k) {
            (K::Const(c, ls), K::Const(d, ms)) => {
                if c != d || ls.len() != ms.len() {
                    return false;
                }
                let mut i = 0;
                while i < ls.len() {
                    if !level_eq(&ls[i], &ms[i]) {
                        return false;
                    }
                    i += 1;
                }
            }
            _ => return false,
        }
        let mut i = 0;
        while i < xa.len() {
            if !self.is_def_eq(&xa[i], &xb[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    fn def_eq_whnf(&mut self, a: &E, b: &E) -> bool {
        // literais contra construtores de Nat
        if let K::Lit(n) = &a.k {
            if head_const(b) == Some(self.env.nat_succ) || head_const(b) == Some(self.env.nat_zero) {
                let c = self.nat_lit_to_ctor(n);
                return self.is_def_eq(&c, b);
            }
        }
        if let K::Lit(n) = &b.k {
            if head_const(a) == Some(self.env.nat_succ) || head_const(a) == Some(self.env.nat_zero) {
                let c = self.nat_lit_to_ctor(n);
                return self.is_def_eq(a, &c);
            }
        }
        match (&a.k, &b.k) {
            (K::Const(c, ls), K::Const(d, ms)) => {
                if c != d || ls.len() != ms.len() {
                    return false;
                }
                let mut i = 0;
                while i < ls.len() {
                    if !level_eq(&ls[i], &ms[i]) {
                        return false;
                    }
                    i += 1;
                }
                return true;
            }
            (K::FVar(x), K::FVar(y)) => return x == y,
            (K::Proj(s, i, x), K::Proj(t, j, y)) => {
                if s == t && i == j && self.is_def_eq(x, y) {
                    return true;
                }
            }
            (K::App(_, _), K::App(_, _)) => {
                let (fa, xa) = spine(a);
                let (fb, xb) = spine(b);
                if xa.len() == xb.len() && self.is_def_eq(&fa, &fb) {
                    let mut ok = true;
                    let mut i = 0;
                    while i < xa.len() {
                        if !self.is_def_eq(&xa[i], &xb[i]) {
                            ok = false;
                            break;
                        }
                        i += 1;
                    }
                    if ok {
                        return true;
                    }
                }
            }
            _ => {}
        }
        // eta: (fun x => f x) == f
        if let K::Lam(d, _) = &a.k {
            if !matches!(b.k, K::Lam(_, _)) {
                let eb = mk_lam(d.clone(), mk_app(b.clone(), mk_bvar(0)));
                return self.def_eq_binding(a, &eb);
            }
        }
        if let K::Lam(d, _) = &b.k {
            if !matches!(a.k, K::Lam(_, _)) {
                let ea = mk_lam(d.clone(), mk_app(a.clone(), mk_bvar(0)));
                return self.def_eq_binding(&ea, b);
            }
        }
        false
    }
}
