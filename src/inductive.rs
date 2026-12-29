// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// Inductive declarations, as in the Lean 4.37.1 kernel (inductive.cpp): mutual blocks, indexed families, reflexive
// and nested types. The block is checked (parameters, universes, strict positivity, uniform occurrences) and the
// recursors are generated here, never taken from the input.
//
// A nested occurrence such as `List (Tree α)` in a constructor of `Tree` is handled the way Lean does it: an
// auxiliary type `_nested.List_k α`, a copy of `List` specialised to `Tree α`, joins the mutual block; the block is
// checked and its recursors generated; then every auxiliary type is put back as the nested occurrence it stands for,
// and the auxiliary recursors become `Tree.rec_1`, `Tree.rec_2`, ...
//
// Layout in the environment: the caller reserves, in order, the types, the constructors (type by type) and the
// recursors of the block, starting at `base`. Auxiliary types and their constructors only live past the end while the
// block is processed; the auxiliary recursors end up right after the block's own recursors.

use crate::kernel::*;
use std::collections::HashSet;
use std::rc::Rc;

// `outParam T`, `semiOutParam T`, `optParam T d`, `autoParam T s` ~> T (Lean's `consumeTypeAnnotations`)
fn consume_annotations(env: &Env, e: &E) -> E {
    if let K::App(f, a) = &e.k {
        if let K::Const(c, _) = &f.k {
            let n = env.consts[*c as usize].name.as_str();
            if n == "outParam" || n == "semiOutParam" {
                return consume_annotations(env, a);
            }
        }
        if let K::App(g, t) = &f.k {
            if let K::Const(c, _) = &g.k {
                let n = env.consts[*c as usize].name.as_str();
                if n == "optParam" || n == "autoParam" {
                    return consume_annotations(env, t);
                }
            }
        }
    }
    e.clone()
}

fn mentions_in(e: &E, ids: &[u32]) -> bool {
    any_subterm(e, &|k| matches!(k, K::Const(c, _) if ids.contains(c)))
}

fn param_levels(n: usize) -> Rc<Vec<Level>> {
    let mut v = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        v.push(Level::Param(i as u32));
        i += 1;
    }
    Rc::new(v)
}

// Every occurrence of a type of the block is applied to the block's universes and parameters (check_uniform_ind_occs).
fn check_uniform(
    e: &E,
    off: u32,
    ids: &[u32],
    nparams: usize,
    nl: usize,
    seen: &mut HashSet<(usize, u32)>, // the shared nodes already checked, by binder depth
) -> Result<(), String> {
    if shared(e) && !seen.insert((Rc::as_ptr(e) as usize, off)) {
        return Ok(());
    }
    match &e.k {
        K::App(_, _) | K::Const(_, _) => {
            let (h, args) = spine(e);
            if let K::Const(c, ls) = &h.k {
                if ids.contains(c) {
                    if args.len() > nparams {
                        if let K::App(f, a) = &e.k {
                            check_uniform(f, off, ids, nparams, nl, seen)?;
                            check_uniform(a, off, ids, nparams, nl, seen)?;
                        }
                        return Ok(());
                    }
                    let mut ok = args.len() == nparams && off as usize >= nparams && ls.len() == nl;
                    let mut i = 0;
                    while ok && i < nl {
                        ok = ls[i] == Level::Param(i as u32);
                        i += 1;
                    }
                    let mut j = 0;
                    while ok && j < nparams {
                        ok = matches!(&args[j].k, K::BVar(b) if *b == off - 1 - j as u32);
                        j += 1;
                    }
                    if !ok {
                        return Err(
                            "invalid occurrence of a datatype being declared: it must be applied to the parameters \
                                    and universe levels of the mutual declaration"
                                .to_string(),
                        );
                    }
                    return Ok(());
                }
            }
            if let K::App(f, a) = &e.k {
                check_uniform(f, off, ids, nparams, nl, seen)?;
                check_uniform(a, off, ids, nparams, nl, seen)?;
            }
            Ok(())
        }
        K::Lam(t, b) | K::Pi(t, b) => {
            check_uniform(t, off, ids, nparams, nl, seen)?;
            check_uniform(b, off + 1, ids, nparams, nl, seen)
        }
        K::Let(lx) => {
            let (t, v, b) = (&lx.0, &lx.1, &lx.2);
            check_uniform(t, off, ids, nparams, nl, seen)?;
            check_uniform(v, off, ids, nparams, nl, seen)?;
            check_uniform(b, off + 1, ids, nparams, nl, seen)
        }
        K::Proj(_, _, x) => check_uniform(x, off, ids, nparams, nl, seen),
        _ => Ok(()),
    }
}

struct Aux {
    nested: E, // `I Ds`, over the block's parameter fvars
    ind: u32,  // the auxiliary type standing for it
}

struct Block {
    lparams: Vec<String>,
    nl: usize,
    nparams: usize,
    nmain: usize,
    ind_ids: Vec<u32>,
    tys: Vec<E>,
    ctor_ids: Vec<Vec<u32>>,
    ctor_tys: Vec<Vec<E>>,
    rec_ids: Vec<u32>,
    lctx: Vec<E>,
    params: Vec<u32>,  // fvars of the parameters
    eparams: Vec<u32>, // the parameters the nested occurrences are stated over
    aux: Vec<Aux>,
    aux_ctor_of: Vec<(u32, u32, u32)>, // (auxiliary constructor, auxiliary type, original constructor)
    next_aux: usize,
    // filled by `run`
    nindices: Vec<usize>,
    result_level: Level,
    is_not_zero: bool,
    elim_level: Level, // Param(nl) while building, if the recursors eliminate into any universe
    elim_param: bool,
    k_target: bool,
    // Lean 4.38 (export format 3.2.0): the flags of each type, auxiliary ones included, which are inputs to check.
    // None: derived as Lean 4.37 did.
    flags_in: Option<Vec<IndFlags>>,
    flags: Vec<IndFlags>, // per type, by `init_flags`
    impredicative: bool,
    large_elim: bool,
}

impl Block {
    fn tc<'a>(&self, env: &'a Env) -> Tc<'a> {
        Tc::with_lctx(env, self.nl as u32 + 1, self.lctx.clone())
    }

    fn fvar(&mut self, ty: E) -> E {
        let id = self.lctx.len() as u32;
        self.lctx.push(ty);
        mk_fvar(id)
    }

    fn fvar_for(&mut self, env: &Env, d: &E) -> E {
        let t = consume_annotations(env, d);
        self.fvar(t)
    }

    fn fv_ids(xs: &[E]) -> Vec<u32> {
        let mut v = Vec::with_capacity(xs.len());
        for x in xs {
            if let K::FVar(i) = &x.k {
                v.push(*i);
            }
        }
        v
    }

    fn mk_pi(&self, xs: &[E], body: &E) -> E {
        let fvs = Block::fv_ids(xs);
        let mut r = abstract_fvars(body, &fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.lctx[fvs[k] as usize], &fvs[..k]);
            r = mk_pi(d, r);
        }
        r
    }

    fn mk_lam(&self, xs: &[E], body: &E) -> E {
        let fvs = Block::fv_ids(xs);
        let mut r = abstract_fvars(body, &fvs);
        let mut k = fvs.len();
        while k > 0 {
            k -= 1;
            let d = abstract_fvars(&self.lctx[fvs[k] as usize], &fvs[..k]);
            r = mk_lam(d, r);
        }
        r
    }

    fn levels(&self) -> Rc<Vec<Level>> {
        param_levels(self.nl)
    }

    fn ind_const(&self, i: usize) -> E {
        mk_const(self.ind_ids[i], self.levels())
    }

    fn has_ind_occ(&self, e: &E) -> bool {
        mentions_in(e, &self.ind_ids)
    }

    fn param_exprs(&self) -> Vec<E> {
        let mut v = Vec::new();
        for p in &self.params {
            v.push(mk_fvar(*p));
        }
        v
    }

    // ------------------------------------------------------------------------- nested occurrences

    // `I Ds is` with I an existing inductive whose parameters Ds mention a type of the block ~> `Iaux As is`.
    fn replace_nested(&mut self, env: &mut Env, as_: &[E], e: &E, cache: &mut SCache) -> Result<E, String> {
        let key = (Rc::as_ptr(e) as usize, 0);
        let sh = shared(e);
        if sh {
            if let Some(r) = cache.get(&key) {
                return Ok(r.clone());
            }
        }
        if let K::App(_, _) = &e.k {
            if let Some(r) = self.replace_if_nested(env, as_, e)? {
                return Ok(r);
            }
        }
        let r = match &e.k {
            K::App(f, a) => mk_app(self.replace_nested(env, as_, f, cache)?, self.replace_nested(env, as_, a, cache)?),
            K::Lam(t, b) => mk_lam(self.replace_nested(env, as_, t, cache)?, self.replace_nested(env, as_, b, cache)?),
            K::Pi(t, b) => mk_pi(self.replace_nested(env, as_, t, cache)?, self.replace_nested(env, as_, b, cache)?),
            K::Let(lx) => {
                let (t, v, b) = (&lx.0, &lx.1, &lx.2);
                mk_let(
                    self.replace_nested(env, as_, t, cache)?,
                    self.replace_nested(env, as_, v, cache)?,
                    self.replace_nested(env, as_, b, cache)?,
                )
            }
            K::Proj(s, i, x) => mk_proj(*s, *i, self.replace_nested(env, as_, x, cache)?),
            _ => e.clone(),
        };
        if sh {
            cache.insert(key, r.clone());
        }
        Ok(r)
    }

    fn eparam_exprs(&self) -> Vec<E> {
        let mut v = Vec::new();
        for p in &self.eparams {
            v.push(mk_fvar(*p));
        }
        v
    }

    // e[As := params]
    fn replace_params(&self, e: &E, as_: &[E]) -> E {
        let ids = Block::fv_ids(as_);
        instantiate(&abstract_fvars(e, &ids), &self.eparam_exprs())
    }

    fn replace_if_nested(&mut self, env: &mut Env, as_: &[E], e: &E) -> Result<Option<E>, String> {
        let (f, args) = spine(e);
        let (i_id, i_lvls) = match &f.k {
            K::Const(c, ls) => (*c, ls.clone()),
            _ => return Ok(None),
        };
        let (i_np, all) = match &env.consts[i_id as usize].kind {
            Kind::Ind(iv) => (iv.nparams, iv.all.clone()),
            _ => return Ok(None),
        };
        if i_np > args.len() {
            return Ok(None);
        }
        let mut nested = false;
        let mut loose = false;
        let mut i = 0;
        while i < i_np {
            if args[i].lbr() > 0 {
                loose = true;
            }
            if self.has_ind_occ(&args[i]) {
                nested = true;
            }
            i += 1;
        }
        if !nested {
            return Ok(None);
        }
        if loose {
            return Err(format!(
                "invalid nested inductive datatype `{}`, nested inductive datatypes parameters cannot contain local variables",
                env.consts[i_id as usize].name
            ));
        }
        let ias = mk_app_n(&f, &args[..i_np]);
        let iparams = self.replace_params(&ias, as_);
        for a in &self.aux {
            if expr_eq(&a.nested, &iparams) {
                let r = mk_app_n(&mk_app_n(&mk_const(a.ind, self.levels()), as_), &args[i_np..]);
                return Ok(Some(r));
            }
        }
        // copy every type of I's block as an auxiliary type of this block
        let mut result: Option<E> = None;
        for j_id in all {
            let (j_name, j_ty, j_ctors) = {
                let j = &env.consts[j_id as usize];
                let cs = match &j.kind {
                    Kind::Ind(iv) => iv.ctors.clone(),
                    _ => return Err("nested inductive: malformed block".to_string()),
                };
                (j.name.clone(), j.ty.clone(), cs)
            };
            let aux_name = loop {
                self.next_aux += 1;
                let n = format!("_nested.{}_{}", j_name, self.next_aux);
                if env.find(n.as_str()).is_none() {
                    break n;
                }
            };
            let aux_ty =
                self.mk_pi(as_, &instantiate_pi_params(&inst_lparams(&j_ty, &[], &i_lvls), i_np, &args[..i_np])?);
            // The container's indices must not range over the block: `Fam T : T → Type` for `inductive Fam (A : Type) : A →
            // Type` would make the block inductive-inductive, which the kernel does not support.
            if self.has_ind_occ(&aux_ty) {
                return Err(format!(
                    "invalid nested inductive datatype `{}`: its indices mention the types being declared",
                    env.consts[i_id as usize].name
                ));
            }
            let aux_id = env.reserve(aux_name.as_str(), self.lparams.clone(), aux_ty.clone())?;
            // Lean 4.38: the auxiliary type is as impredicative and as large-eliminating as the block, keeps the
            // container's K and projections, and has no eta
            if let Some(fi) = &mut self.flags_in {
                let jf = match &env.consts[j_id as usize].kind {
                    Kind::Ind(iv) => iv.flags,
                    _ => IndFlags::default(),
                };
                let (imp, le) = (fi[0].impredicative, fi[0].large_elim);
                fi.push(IndFlags { impredicative: imp, k: jf.k, projs: jf.projs, eta: false, large_elim: le });
            }
            let jas = mk_app_n(&mk_const(j_id, i_lvls.clone()), &args[..i_np]);
            let jparams = self.replace_params(&jas, as_);
            self.aux.push(Aux { nested: jparams, ind: aux_id });
            if j_id == i_id {
                result = Some(mk_app_n(&mk_app_n(&mk_const(aux_id, self.levels()), as_), &args[i_np..]));
            }
            let mut cids = Vec::new();
            let mut ctys = Vec::new();
            for c in j_ctors {
                let (cname, cty) = {
                    let k = &env.consts[c as usize];
                    (k.name.clone(), k.ty.clone())
                };
                // as in Lean, a constructor not named under its type keeps its name, which is then already declared
                let aux_c_name = match cname.strip_prefix(j_name.as_str()) {
                    Some(rest) if rest.starts_with('.') => format!("{}{}", aux_name, rest),
                    _ => cname,
                };
                let t =
                    self.mk_pi(as_, &instantiate_pi_params(&inst_lparams(&cty, &[], &i_lvls), i_np, &args[..i_np])?);
                let cid = env.reserve(aux_c_name.as_str(), self.lparams.clone(), t.clone())?;
                self.aux_ctor_of.push((cid, aux_id, c));
                cids.push(cid);
                ctys.push(t);
            }
            self.ind_ids.push(aux_id);
            self.tys.push(aux_ty);
            self.ctor_ids.push(cids);
            self.ctor_tys.push(ctys);
        }
        match result {
            Some(r) => Ok(Some(r)),
            None => Err("nested inductive: the type is not in its own block".to_string()),
        }
    }

    fn elim_nested(&mut self, env: &mut Env) -> Result<(), String> {
        // the parameters, from the first type
        let mut t = self.tys[0].clone();
        let mut i = 0;
        while i < self.nparams {
            let (d, b) = match &t.k {
                K::Pi(d, b) => (d.clone(), b.clone()),
                _ => return Err("invalid inductive datatype declaration, incorrect number of parameters".to_string()),
            };
            let p = self.fvar(d);
            if let K::FVar(id) = &p.k {
                self.eparams.push(*id);
            }
            t = instantiate1(&b, &p);
            i += 1;
        }
        let mut q = 0;
        while q < self.tys.len() {
            let mut c = 0;
            while c < self.ctor_tys[q].len() {
                let mut t = self.ctor_tys[q][c].clone();
                let mut as_: Vec<E> = Vec::new();
                let mut i = 0;
                while i < self.nparams {
                    let (d, b) = match &t.k {
                        K::Pi(d, b) => (d.clone(), b.clone()),
                        _ => {
                            return Err(
                                "invalid inductive datatype declaration, incorrect number of parameters".to_string()
                            )
                        }
                    };
                    let a = self.fvar(d);
                    t = instantiate1(&b, &a);
                    as_.push(a);
                    i += 1;
                }
                let nt = self.replace_nested(env, &as_, &t, &mut SCache::default())?;
                self.ctor_tys[q][c] = self.mk_pi(&as_, &nt);
                c += 1;
            }
            q += 1;
        }
        Ok(())
    }

    // Puts back the nested occurrences in a term of the auxiliary block (`e` starts with the parameters' binders).
    // `ls` instantiates the universes of the stored occurrences (the recursors have one more universe in front).
    fn restore(&mut self, env: &Env, e: &E, rec_map: &[(u32, u32)], ls: &[Level]) -> Result<E, String> {
        let mut as_: Vec<E> = Vec::new();
        let mut t = e.clone();
        let pi = matches!(t.k, K::Pi(_, _));
        let mut i = 0;
        while i < self.nparams {
            let (d, b) = match &t.k {
                K::Pi(d, b) | K::Lam(d, b) => (d.clone(), b.clone()),
                _ => return Err("failed to restore nested inductive types, fewer binders than parameters".to_string()),
            };
            let a = self.fvar(d);
            t = instantiate1(&b, &a);
            as_.push(a);
            i += 1;
        }
        let r = self.restore_core(env, &t, &as_, rec_map, ls, &mut SCache::default())?;
        Ok(if pi { self.mk_pi(&as_, &r) } else { self.mk_lam(&as_, &r) })
    }

    fn nested_at(&self, nested: &E, as_: &[E], ls: &[Level]) -> E {
        let n = inst_lparams(nested, &[], ls);
        let p = &self.eparams;
        instantiate(&abstract_fvars(&n, p), as_)
    }

    fn restore_core(
        &self,
        env: &Env,
        e: &E,
        as_: &[E],
        rec_map: &[(u32, u32)],
        ls: &[Level],
        cache: &mut SCache,
    ) -> Result<E, String> {
        let key = (Rc::as_ptr(e) as usize, 0);
        let sh = shared(e);
        if sh {
            if let Some(r) = cache.get(&key) {
                return Ok(r.clone());
            }
        }
        if let K::Const(c, lv) = &e.k {
            for (from, to) in rec_map {
                if *from == *c {
                    return Ok(mk_const(*to, lv.clone()));
                }
            }
        }
        if let K::App(_, _) | K::Const(_, _) = &e.k {
            let (f, args) = spine(e);
            if let K::Const(c, _) = &f.k {
                for a in &self.aux {
                    if a.ind == *c {
                        if args.len() < self.nparams {
                            return Err("failed to restore nested inductive types, auxiliary type is not applied to all parameters"
                                .to_string());
                        }
                        let n = self.nested_at(&a.nested, as_, ls);
                        let mut rest = Vec::new();
                        for x in &args[self.nparams..] {
                            rest.push(self.restore_core(env, x, as_, rec_map, ls, cache)?);
                        }
                        return Ok(mk_app_n(&n, &rest));
                    }
                }
                for (ac, at, orig) in &self.aux_ctor_of {
                    if *ac == *c {
                        if args.len() < self.nparams {
                            return Err("failed to restore nested inductive types, auxiliary constructor is not applied to all \
                                        parameters"
                                .to_string());
                        }
                        let mut nested: Option<E> = None;
                        for a in &self.aux {
                            if a.ind == *at {
                                nested = Some(self.nested_at(&a.nested, as_, ls));
                            }
                        }
                        let n = match nested {
                            Some(n) => n,
                            None => return Err("failed to restore nested inductive types".to_string()),
                        };
                        let (ih, iargs) = spine(&n);
                        let ilv = match &ih.k {
                            K::Const(_, lv) => lv.clone(),
                            _ => {
                                return Err("failed to restore nested inductive types, nested occurrence is not an \
                                             inductive type application"
                                    .to_string())
                            }
                        };
                        let mut r = mk_app_n(&mk_const(*orig, ilv), &iargs);
                        for x in &args[self.nparams..] {
                            r = mk_app(r, self.restore_core(env, x, as_, rec_map, ls, cache)?);
                        }
                        return Ok(r);
                    }
                }
            }
        }
        let r = match &e.k {
            K::App(f, a) => mk_app(
                self.restore_core(env, f, as_, rec_map, ls, cache)?,
                self.restore_core(env, a, as_, rec_map, ls, cache)?,
            ),
            K::Lam(t, b) => mk_lam(
                self.restore_core(env, t, as_, rec_map, ls, cache)?,
                self.restore_core(env, b, as_, rec_map, ls, cache)?,
            ),
            K::Pi(t, b) => mk_pi(
                self.restore_core(env, t, as_, rec_map, ls, cache)?,
                self.restore_core(env, b, as_, rec_map, ls, cache)?,
            ),
            K::Let(lx) => {
                let (t, v, b) = (&lx.0, &lx.1, &lx.2);
                mk_let(
                    self.restore_core(env, t, as_, rec_map, ls, cache)?,
                    self.restore_core(env, v, as_, rec_map, ls, cache)?,
                    self.restore_core(env, b, as_, rec_map, ls, cache)?,
                )
            }
            K::Proj(s, i, x) => mk_proj(*s, *i, self.restore_core(env, x, as_, rec_map, ls, cache)?),
            _ => e.clone(),
        };
        if sh {
            cache.insert(key, r.clone());
        }
        Ok(r)
    }

    // ------------------------------------------------------------------------- the mutual block

    fn is_valid_ind_app_at(&self, t: &E, i: usize) -> bool {
        let (f, args) = spine(t);
        match &f.k {
            K::Const(c, ls) => {
                if *c != self.ind_ids[i] || **ls != *self.levels() {
                    return false;
                }
            }
            _ => return false,
        }
        if args.len() != self.nparams + self.nindices[i] {
            return false;
        }
        let mut j = 0;
        while j < self.nparams {
            if !matches!(&args[j].k, K::FVar(x) if *x == self.params[j]) {
                return false;
            }
            j += 1;
        }
        while j < args.len() {
            if self.has_ind_occ(&args[j]) {
                return false;
            }
            j += 1;
        }
        true
    }

    fn is_valid_ind_app(&self, t: &E) -> Option<usize> {
        let mut i = 0;
        while i < self.ind_ids.len() {
            if self.is_valid_ind_app_at(t, i) {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn is_rec_argument(&mut self, env: &Env, t: &E) -> Option<usize> {
        let mut t = self.tc(env).whnf(t);
        while let K::Pi(d, b) = &t.k {
            let (d, b) = (d.clone(), b.clone());
            let x = self.fvar_for(env, &d);
            let n = instantiate1(&b, &x);
            t = self.tc(env).whnf(&n);
        }
        self.is_valid_ind_app(&t)
    }

    fn check_positivity(&mut self, env: &Env, t: &E, cname: &str, arg: usize) -> Result<(), String> {
        let t = self.tc(env).whnf(t);
        if !self.has_ind_occ(&t) {
            return Ok(());
        }
        if let K::Pi(d, b) = &t.k {
            if self.has_ind_occ(d) {
                return Err(format!(
                    "arg #{} of `{}` has a non positive occurrence of the datatypes being declared",
                    arg + 1,
                    cname
                ));
            }
            let (d, b) = (d.clone(), b.clone());
            let x = self.fvar_for(env, &d);
            let n = instantiate1(&b, &x);
            return self.check_positivity(env, &n, cname, arg);
        }
        if self.is_valid_ind_app(&t).is_some() {
            return Ok(());
        }
        Err(format!("arg #{} of `{}` contains a non valid occurrence of the datatypes being declared", arg + 1, cname))
    }

    fn check_types(&mut self, env: &Env) -> Result<(), String> {
        let mut first = true;
        let mut idx = 0;
        while idx < self.tys.len() {
            let ty = self.tys[idx].clone();
            if ty.lbr() != 0 || ty.fv() {
                return Err("an inductive type has free variables".to_string());
            }
            self.tc(env).ensure_type(&ty)?;
            let mut n = 0;
            let mut i = 0;
            let mut t = self.tc(env).whnf(&ty);
            while let K::Pi(d, b) = &t.k {
                let (d, b) = (d.clone(), b.clone());
                if i < self.nparams {
                    if first {
                        let p = self.fvar_for(env, &d);
                        if let K::FVar(id) = &p.k {
                            self.params.push(*id);
                        }
                        t = instantiate1(&b, &p);
                    } else {
                        let pt = self.lctx[self.params[i] as usize].clone();
                        if !self.tc(env).is_def_eq(&d, &pt) {
                            return Err("parameters of all inductive datatypes must match".to_string());
                        }
                        t = instantiate1(&b, &mk_fvar(self.params[i]));
                    }
                    i += 1;
                } else {
                    let x = self.fvar_for(env, &d);
                    t = instantiate1(&b, &x);
                    n += 1;
                }
                t = self.tc(env).whnf(&t);
            }
            if i != self.nparams {
                return Err("number of parameters mismatch in inductive datatype declaration".to_string());
            }
            let l = self.tc(env).ensure_sort_of(&t)?;
            if first {
                self.result_level = l.clone();
                self.is_not_zero = level_never_zero(&l);
                match &self.flags_in {
                    Some(fi) => {
                        self.impredicative = fi[0].impredicative;
                        self.large_elim = fi[0].large_elim;
                        if self.impredicative && !level_is_zero(&l) {
                            return Err(
                                "inductive datatype marked as impredicative must always live in Prop".to_string()
                            );
                        }
                    }
                    // Lean 4.37: inductive predicates are impredicative
                    None => self.impredicative = level_is_zero(&l),
                }
            } else {
                if !level_eq(&l, &self.result_level) {
                    return Err("mutually inductive types must live in the same universe".to_string());
                }
                if let Some(fi) = &self.flags_in {
                    if fi[idx].impredicative != self.impredicative {
                        return Err(
                            "mutually defined inductive types must all have the same impredicativity tag".to_string()
                        );
                    }
                    if fi[idx].large_elim != self.large_elim {
                        return Err(
                            "mutually defined inductive types must all have the same large elimination tag".to_string()
                        );
                    }
                }
            }
            self.nindices.push(n);
            first = false;
            idx += 1;
        }
        Ok(())
    }

    fn is_rec(&self) -> bool {
        for cs in &self.ctor_tys {
            for c in cs {
                let mut t = c.clone();
                while let K::Pi(d, b) = &t.k {
                    if self.has_ind_occ(d) {
                        return true;
                    }
                    t = b.clone();
                }
            }
        }
        false
    }

    // The types with their types but not yet inductive: the constructors are checked so (lean4#16649).
    fn declare_types_as_axioms(&mut self, env: &mut Env) {
        let mut i = 0;
        while i < self.ind_ids.len() {
            let id = self.ind_ids[i];
            let name = env.consts[id as usize].name.clone();
            env.set(
                id,
                Const {
                    name,
                    lparams: self.lparams.clone(),
                    ps: Vec::new(),
                    ty: self.tys[i].clone(),
                    kind: Kind::Axiom,
                },
            );
            i += 1;
        }
    }

    fn declare_types(&mut self, env: &mut Env) {
        let is_rec = self.is_rec();
        let mut i = 0;
        while i < self.ind_ids.len() {
            let id = self.ind_ids[i];
            let name = env.consts[id as usize].name.clone();
            env.set(
                id,
                Const {
                    name,
                    lparams: self.lparams.clone(),
                    ps: Vec::new(),
                    ty: self.tys[i].clone(),
                    kind: Kind::Ind(IndVal {
                        nparams: self.nparams,
                        nindices: self.nindices[i],
                        ctors: self.ctor_ids[i].clone(),
                        all: self.ind_ids.clone(),
                        is_rec,
                        nnested: 0,
                        flags: self.flags[i],
                    }),
                },
            );
            i += 1;
        }
    }

    fn check_ctors(&mut self, env: &Env) -> Result<(), String> {
        let mut idx = 0;
        while idx < self.ind_ids.len() {
            let mut c = 0;
            while c < self.ctor_ids[idx].len() {
                let cname = env.consts[self.ctor_ids[idx][c] as usize].name.clone();
                let mut t = self.ctor_tys[idx][c].clone();
                if t.lbr() != 0 || t.fv() {
                    return Err(format!("constructor `{}` has free variables", cname));
                }
                self.tc(env).ensure_type(&t)?;
                let mut i = 0;
                while let K::Pi(d, b) = &t.k {
                    let (d, b) = (d.clone(), b.clone());
                    if i < self.nparams {
                        let pt = self.lctx[self.params[i] as usize].clone();
                        if !self.tc(env).is_def_eq(&d, &pt) {
                            return Err(format!(
                                "arg #{} of `{}` does not match inductive datatypes parameters",
                                i + 1,
                                cname
                            ));
                        }
                        t = instantiate1(&b, &mk_fvar(self.params[i]));
                    } else {
                        let s = self.tc(env).ensure_type(&d)?;
                        if !(self.impredicative || level_geq(&self.result_level, &s)) {
                            return Err(format!(
                                "universe level of type_of(arg #{}) of `{}` is too big for the corresponding inductive datatype",
                                i + 1,
                                cname
                            ));
                        }
                        if env.mode != Safety::Unsafe {
                            self.check_positivity(env, &d, cname.as_str(), i)?; // unsafe types need not be positive
                        }
                        let x = self.fvar_for(env, &d);
                        t = instantiate1(&b, &x);
                    }
                    i += 1;
                }
                if !self.is_valid_ind_app_at(&t, idx) {
                    return Err(format!("invalid return type for `{}`", cname));
                }
                c += 1;
            }
            idx += 1;
        }
        Ok(())
    }

    fn declare_ctors(&mut self, env: &mut Env) {
        let mut idx = 0;
        while idx < self.ind_ids.len() {
            let mut c = 0;
            while c < self.ctor_ids[idx].len() {
                let t = self.ctor_tys[idx][c].clone();
                let mut arity = 0;
                let mut it = t.clone();
                while let K::Pi(_, b) = &it.k {
                    it = b.clone();
                    arity += 1;
                }
                let id = self.ctor_ids[idx][c];
                let name = env.consts[id as usize].name.clone();
                env.set(
                    id,
                    Const {
                        name,
                        lparams: self.lparams.clone(),
                        ps: Vec::new(),
                        ty: t,
                        kind: Kind::Ctor(self.ind_ids[idx], c, self.nparams, arity - self.nparams),
                    },
                );
                c += 1;
            }
            idx += 1;
        }
    }

    fn elim_only_at_zero(&mut self, env: &Env) -> Result<bool, String> {
        if self.is_not_zero {
            return Ok(false);
        }
        if self.ind_ids.len() > 1 {
            return Ok(true);
        }
        let n = self.ctor_tys[0].len();
        if n > 1 {
            return Ok(true);
        }
        if n == 0 {
            return Ok(false);
        }
        let mut t = self.ctor_tys[0][0].clone();
        let mut i = 0;
        let mut to_check: Vec<u32> = Vec::new();
        while let K::Pi(d, b) = &t.k {
            let (d, b) = (d.clone(), b.clone());
            let x = self.fvar_for(env, &d);
            if i >= self.nparams {
                let s = self.tc(env).ensure_type(&d)?;
                if !level_is_zero(&s) {
                    if let K::FVar(id) = &x.k {
                        to_check.push(*id);
                    }
                }
            }
            t = instantiate1(&b, &x);
            i += 1;
        }
        let (_, args) = spine(&t);
        for x in to_check {
            let mut found = false;
            for a in &args {
                if matches!(&a.k, K::FVar(y) if *y == x) {
                    found = true;
                }
            }
            if !found {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn init_k_target(&mut self) {
        self.k_target = self.ind_ids.len() == 1 && level_is_zero(&self.result_level) && self.ctor_tys[0].len() == 1;
        if self.k_target {
            let mut n = 0;
            let mut it = self.ctor_tys[0][0].clone();
            while let K::Pi(_, b) = &it.k {
                it = b.clone();
                n += 1;
            }
            self.k_target = n == self.nparams;
        }
    }

    // The flags of each type: checked against the kernel's conditions (Lean 4.38), or derived (Lean 4.37).
    fn init_flags(&mut self, env: &Env) -> Result<(), String> {
        let n = self.ind_ids.len();
        let is_rec = self.is_rec();
        let fi = match self.flags_in.clone() {
            Some(fi) => fi,
            None => {
                self.init_k_target();
                self.large_elim = !self.elim_only_at_zero(env)?;
                let mut idx = 0;
                while idx < n {
                    let projs = self.ctor_tys[idx].len() == 1;
                    self.flags.push(IndFlags {
                        impredicative: self.impredicative,
                        k: self.k_target,
                        projs,
                        eta: projs && self.nindices[idx] == 0 && !is_rec,
                        large_elim: self.large_elim,
                    });
                    idx += 1;
                }
                return Ok(());
            }
        };
        if fi.len() != n {
            return Err("internal error: flags of the auxiliary types".to_string());
        }
        // projections and eta
        let mut idx = 0;
        while idx < n {
            let f = fi[idx];
            if !f.projs {
                if f.eta {
                    return Err("type cannot have eta with no projections".to_string());
                }
            } else {
                if self.ctor_tys[idx].len() != 1 {
                    return Err("type cannot have projections: it doesn't have exactly one constructor".to_string());
                }
                if self.nindices[idx] != 0 {
                    return Err("types cannot have projections: it has indices".to_string());
                }
                if self.impredicative {
                    return Err("impredicative types cannot have projections".to_string());
                }
                if f.eta && is_rec {
                    return Err("recursive types cannot be eta-expandable".to_string());
                }
            }
            idx += 1;
        }
        // K
        self.k_target = fi[0].k;
        if !self.k_target {
            if fi[1..].iter().any(|f| f.k) {
                return Err("type is incorrectly marked as K-like: not all types in the mutual block have the same `is_k` flag value".to_string());
            }
        } else {
            if n != 1 {
                return Err("type is incorrectly marked as K-like: mutual types cannot be K-like".to_string());
            }
            if !level_is_zero(&self.result_level) {
                return Err("type is incorrectly marked as K-like: It doesn't always live in Prop".to_string());
            }
            if self.ctor_tys[0].len() != 1 {
                return Err("type is incorrectly marked as K-like: It does not have exactly 1 constructor".to_string());
            }
            let mut it = self.ctor_tys[0][0].clone();
            let mut i = 0;
            while let K::Pi(_, b) = &it.k {
                if i >= self.nparams {
                    return Err("type is incorrectly marked as K-like: Its constructor has arguments".to_string());
                }
                it = b.clone();
                i += 1;
            }
        }
        // large elimination
        if self.large_elim {
            if self.impredicative {
                return Err("type is incorrectly marked as having large elimination: impredicative types only eliminate to Prop".to_string());
            }
            if !self.is_not_zero {
                if n > 1 {
                    return Err("type is incorrectly marked as having large elimination: mutually recursive inductive predicates only eliminate to Prop".to_string());
                }
                let nc = self.ctor_tys[0].len();
                if nc == 1 && !(fi[0].eta || self.k_target) {
                    return Err("type is incorrectly marked as having large elimination: It can live in Prop and has one constructor, but is neither a K-like type or eta-expandable".to_string());
                }
                if nc > 1 {
                    return Err("type is incorrectly marked as having large elimination: It can live in Prop but has more than one constructor".to_string());
                }
            }
        }
        self.flags = fi;
        Ok(())
    }

    // `I As is` ~> (index of I, is)
    fn ind_indices(&self, t: &E) -> Result<(usize, Vec<E>), String> {
        match self.is_valid_ind_app(t) {
            Some(i) => {
                let (_, args) = spine(t);
                Ok((i, args[self.nparams..].to_vec()))
            }
            None => Err("internal error: expected an application of a type of the block".to_string()),
        }
    }

    // The recursors' universes as seen from the block's own universes: elim first, then the block's.
    fn rec_levels(&self) -> Rc<Vec<Level>> {
        let mut v = Vec::new();
        if self.elim_param {
            v.push(self.elim_level.clone());
        }
        let mut i = 0;
        while i < self.nl {
            v.push(Level::Param(i as u32));
            i += 1;
        }
        Rc::new(v)
    }

    // Block universes -> recursor universes: Param(i) ~> Param(i + 1) and the elimination universe Param(nl) ~> Param(0).
    fn to_rec_lparams(&self) -> Vec<Level> {
        let mut s = Vec::new();
        let mut i = 0;
        while i < self.nl {
            s.push(Level::Param(if self.elim_param { i as u32 + 1 } else { i as u32 }));
            i += 1;
        }
        s.push(Level::Param(0));
        s
    }

    // motives, minor premises, indices and major premise of each type; then the recursors.
    fn mk_recursors(&mut self, env: &mut Env) -> Result<(), String> {
        let n = self.ind_ids.len();
        let mut motives: Vec<E> = Vec::new();
        let mut indices: Vec<Vec<E>> = Vec::new();
        let mut majors: Vec<E> = Vec::new();
        let mut d_idx = 0;
        while d_idx < n {
            let mut t = self.tc(env).whnf(&self.tys[d_idx]);
            let mut i = 0;
            let mut idx: Vec<E> = Vec::new();
            while let K::Pi(d, b) = &t.k {
                let (d, b) = (d.clone(), b.clone());
                if i < self.nparams {
                    t = instantiate1(&b, &mk_fvar(self.params[i]));
                } else {
                    let x = self.fvar_for(env, &d);
                    t = instantiate1(&b, &x);
                    idx.push(x);
                }
                i += 1;
                t = self.tc(env).whnf(&t);
            }
            let major_ty = mk_app_n(&mk_app_n(&self.ind_const(d_idx), &self.param_exprs()), &idx);
            let major = self.fvar(major_ty);
            let c_ty = self.mk_pi(&idx, &self.mk_pi(std::slice::from_ref(&major), &mk_sort(self.elim_level.clone())));
            let c = self.fvar(c_ty);
            motives.push(c);
            indices.push(idx);
            majors.push(major);
            d_idx += 1;
        }
        // minor premises; for each constructor also its fields and their recursive arguments
        let mut minors: Vec<E> = Vec::new();
        let mut shapes: Vec<(usize, usize, Vec<E>, Vec<E>, Vec<E>)> = Vec::new(); // (type, ctor, fields, rec args, ctor indices)
        let mut d_idx = 0;
        while d_idx < n {
            let mut c = 0;
            while c < self.ctor_tys[d_idx].len() {
                let mut t = self.ctor_tys[d_idx][c].clone();
                let mut b_u: Vec<E> = Vec::new();
                let mut u: Vec<E> = Vec::new();
                let mut i = 0;
                while let K::Pi(d, b) = &t.k {
                    let (d, b) = (d.clone(), b.clone());
                    if i < self.nparams {
                        t = instantiate1(&b, &mk_fvar(self.params[i]));
                    } else {
                        let l = self.fvar_for(env, &d);
                        b_u.push(l.clone());
                        if self.is_rec_argument(env, &d).is_some() {
                            u.push(l.clone());
                        }
                        t = instantiate1(&b, &l);
                    }
                    i += 1;
                }
                let (it_idx, it_indices) = self.ind_indices(&t)?;
                let ctor_app =
                    mk_app_n(&mk_app_n(&mk_const(self.ctor_ids[d_idx][c], self.levels()), &self.param_exprs()), &b_u);
                let c_app = mk_app(mk_app_n(&motives[it_idx], &it_indices), ctor_app);
                let mut v: Vec<E> = Vec::new();
                for ui in &u {
                    let uty = self.tc(env).infer(ui, true)?;
                    let mut uty = self.tc(env).whnf(&uty);
                    let mut xs: Vec<E> = Vec::new();
                    while let K::Pi(d, b) = &uty.k {
                        let (d, b) = (d.clone(), b.clone());
                        let x = self.fvar_for(env, &d);
                        xs.push(x.clone());
                        let nt = instantiate1(&b, &x);
                        uty = self.tc(env).whnf(&nt);
                    }
                    let (ui_idx, ui_indices) = self.ind_indices(&uty)?;
                    let capp = mk_app(mk_app_n(&motives[ui_idx], &ui_indices), mk_app_n(ui, &xs));
                    let vty = self.mk_pi(&xs, &capp);
                    v.push(self.fvar(vty));
                }
                let minor_ty = self.mk_pi(&b_u, &self.mk_pi(&v, &c_app));
                minors.push(self.fvar(minor_ty));
                shapes.push((d_idx, c, b_u, u, it_indices));
                c += 1;
            }
            d_idx += 1;
        }
        let rec_lv = self.rec_levels();
        let to_rec = self.to_rec_lparams();
        let mut rec_lparams: Vec<String> = Vec::new();
        if self.elim_param {
            let mut u = "u".to_string();
            let mut k = 1;
            while self.lparams.contains(&u) {
                u = format!("u_{}", k);
                k += 1;
            }
            rec_lparams.push(u);
        }
        for p in &self.lparams {
            rec_lparams.push(p.clone());
        }
        let mut all_main: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < self.nmain {
            all_main.push(self.ind_ids[i]);
            i += 1;
        }
        let nminors = minors.len();
        let mut minor_idx = 0;
        let mut d_idx = 0;
        while d_idx < n {
            let capp = mk_app(mk_app_n(&motives[d_idx], &indices[d_idx]), majors[d_idx].clone());
            let mut rec_ty = self.mk_pi(&[majors[d_idx].clone()], &capp);
            rec_ty = self.mk_pi(&indices[d_idx], &rec_ty);
            rec_ty = self.mk_pi(&minors, &rec_ty);
            rec_ty = self.mk_pi(&motives, &rec_ty);
            rec_ty = self.mk_pi(&self.param_exprs(), &rec_ty);
            let mut rules: Vec<RecRule> = Vec::new();
            // Lean 4.38: the recursor of a type without large elimination does not compute (its rules are irrelevant)
            let rule_less = self.flags_in.is_some() && !self.large_elim;
            let mut c = 0;
            while c < self.ctor_tys[d_idx].len() {
                if rule_less {
                    minor_idx += 1;
                    c += 1;
                    continue;
                }
                let (_, _, b_u, u, _) = shapes[minor_idx].clone();
                let mut v: Vec<E> = Vec::new();
                for ui in &u {
                    let uty = self.tc(env).infer(ui, true)?;
                    let mut uty = self.tc(env).whnf(&uty);
                    let mut xs: Vec<E> = Vec::new();
                    while let K::Pi(d, b) = &uty.k {
                        let (d, b) = (d.clone(), b.clone());
                        let x = self.fvar_for(env, &d);
                        xs.push(x.clone());
                        let nt = instantiate1(&b, &x);
                        uty = self.tc(env).whnf(&nt);
                    }
                    let (ui_idx, ui_indices) = self.ind_indices(&uty)?;
                    let mut ra = mk_app_n(&mk_const(self.rec_ids[ui_idx], rec_lv.clone()), &self.param_exprs());
                    ra = mk_app_n(&mk_app_n(&mk_app_n(&ra, &motives), &minors), &ui_indices);
                    ra = mk_app(ra, mk_app_n(ui, &xs));
                    v.push(self.mk_lam(&xs, &ra));
                }
                let e_app = mk_app_n(&mk_app_n(&minors[minor_idx], &b_u), &v);
                let rhs = self.mk_lam(
                    &self.param_exprs(),
                    &self.mk_lam(&motives, &self.mk_lam(&minors, &self.mk_lam(&b_u, &e_app))),
                );
                rules.push(RecRule {
                    ctor: self.ctor_ids[d_idx][c],
                    nfields: b_u.len(),
                    rhs: inst_lparams(&rhs, &[], &to_rec),
                });
                minor_idx += 1;
                c += 1;
            }
            let id = self.rec_ids[d_idx];
            let name = env.consts[id as usize].name.clone();
            env.set(
                id,
                Const {
                    name,
                    lparams: rec_lparams.clone(),
                    ps: Vec::new(),
                    ty: inst_lparams(&rec_ty, &[], &to_rec),
                    kind: Kind::Rec(RecVal {
                        ind: self.ind_ids[d_idx],
                        all: all_main.clone(),
                        nparams: self.nparams,
                        nindices: self.nindices[d_idx],
                        nmotives: n,
                        nminors,
                        rules,
                        k: self.k_target,
                    }),
                },
            );
            d_idx += 1;
        }
        // Defensive checks, as in Lean: the recursors are well typed and their rules preserve types.
        let mut minor_idx = 0;
        let mut d_idx = 0;
        while d_idx < n {
            let rid = self.rec_ids[d_idx];
            let rty = env.consts[rid as usize].ty.clone();
            Tc::new(env, rec_lparams.len() as u32).ensure_type(&rty)?;
            let mut pre = mk_app_n(&mk_const(rid, rec_lv.clone()), &self.param_exprs());
            pre = mk_app_n(&mk_app_n(&pre, &motives), &minors);
            let mut c = 0;
            while c < self.ctor_tys[d_idx].len() {
                let (_, _, b_u, _, it_indices) = shapes[minor_idx].clone();
                let ctor_app =
                    mk_app_n(&mk_app_n(&mk_const(self.ctor_ids[d_idx][c], self.levels()), &self.param_exprs()), &b_u);
                let lhs = mk_app(mk_app_n(&pre, &it_indices), ctor_app);
                let mut tc = self.tc(env);
                let expected = tc.infer(&lhs, true)?;
                let reduct = tc.whnf(&lhs);
                let actual = tc.infer(&reduct, true)?;
                if !tc.is_def_eq(&actual, &expected) {
                    return Err(format!(
                        "generated recursor computation rule for `{}` is not type-preserving",
                        env.consts[self.ctor_ids[d_idx][c] as usize].name
                    ));
                }
                minor_idx += 1;
                c += 1;
            }
            d_idx += 1;
        }
        Ok(())
    }
}

// `Π (x1..xn), B` applied to the given values: B[xs := vals] (fails if there are fewer binders)
fn instantiate_pi_params(e: &E, n: usize, vals: &[E]) -> Result<E, String> {
    let mut t = e.clone();
    let mut i = 0;
    while i < n {
        t = match &t.k {
            K::Pi(_, b) => b.clone(),
            _ => return Err("invalid nested inductive datatype, ill-formed declaration".to_string()),
        };
        i += 1;
    }
    Ok(instantiate(&t, vals))
}

impl Env {
    // Checks an inductive block whose names were reserved from `base`: `tys.len()` types, then the constructors of each
    // type in order, then one recursor per type. Fills them in, generates the recursors (and, for nested occurrences,
    // the auxiliary recursors `<first type>.rec_<i>` right after them). On error the caller removes the reservations.
    pub fn add_inductive_block(
        &mut self,
        base: usize,
        lparams: Vec<String>,
        nparams: usize,
        tys: Vec<E>,
        ctors: Vec<Vec<E>>,
        flags: Option<Vec<IndFlags>>,
    ) -> Result<(), String> {
        let n = tys.len();
        if let Some(f) = &flags {
            if f.len() != n {
                return Err("internal error: one set of flags per type".to_string());
            }
        }
        if n == 0 {
            return Err("invalid empty (mutual) inductive datatype declaration".to_string());
        }
        let mut i = 0;
        while i < lparams.len() {
            if lparams[i + 1..].contains(&lparams[i]) {
                return Err(format!("duplicate universe parameter `{}`", lparams[i]));
            }
            i += 1;
        }
        let nl = lparams.len();
        let mut ind_ids = Vec::new();
        let mut ctor_ids = Vec::new();
        let mut next = base as u32 + n as u32;
        let mut t = 0;
        while t < n {
            ind_ids.push(base as u32 + t as u32);
            let mut cs = Vec::new();
            for _ in &ctors[t] {
                cs.push(next);
                next += 1;
            }
            ctor_ids.push(cs);
            t += 1;
        }
        let first_ctor = base as u32 + n as u32;
        let mut rec_ids = Vec::new();
        let mut t = 0;
        while t < n {
            rec_ids.push(next + t as u32);
            t += 1;
        }
        let end = next as usize + n;
        if self.consts.len() != end {
            return Err("internal error: inductive reservations do not match the block".to_string());
        }
        // The types may only use what was declared before the block; the constructors also the types.
        for ty in &tys {
            if mentions_from(ty, base as u32) {
                return Err("an inductive type refers to its own block".to_string());
            }
        }
        for cs in &ctors {
            for c in cs {
                if mentions_from(c, first_ctor) {
                    return Err("a constructor refers to a constructor or recursor of its own block".to_string());
                }
                check_uniform(c, 0, &ind_ids, nparams, nl, &mut HashSet::new())?;
            }
        }
        let mut b = Block {
            lparams: lparams.clone(),
            nl,
            nparams,
            nmain: n,
            ind_ids,
            tys,
            ctor_ids,
            ctor_tys: ctors,
            rec_ids,
            lctx: Vec::new(),
            params: Vec::new(),
            eparams: Vec::new(),
            aux: Vec::new(),
            aux_ctor_of: Vec::new(),
            next_aux: 0,
            nindices: Vec::new(),
            result_level: Level::Zero,
            is_not_zero: false,
            elim_level: Level::Zero,
            elim_param: false,
            k_target: false,
            flags_in: flags,
            flags: Vec::new(),
            impredicative: false,
            large_elim: false,
        };
        let r = self.run_block(&mut b, end);
        if r.is_err() {
            self.truncate(end);
        }
        r
    }

    fn run_block(&mut self, b: &mut Block, end: usize) -> Result<(), String> {
        let n = b.nmain;
        b.elim_nested(self)?;
        let naux = b.ind_ids.len() - n;
        // provisional recursors of the auxiliary types, after the auxiliary types and constructors
        let mut k = n;
        while k < b.ind_ids.len() {
            let name = format!("{}.rec", self.consts[b.ind_ids[k] as usize].name);
            let id = self.reserve(name.as_str(), Vec::new(), mk_sort(Level::Zero))?;
            b.rec_ids.push(id);
            k += 1;
        }
        b.check_types(self)?;
        b.declare_types_as_axioms(self);
        b.check_ctors(self)?;
        b.init_flags(self)?;
        b.declare_types(self);
        b.declare_ctors(self);
        if b.large_elim {
            b.elim_level = Level::Param(b.nl as u32);
            b.elim_param = true;
        } else {
            b.elim_level = Level::Zero;
            b.elim_param = false;
        }
        b.mk_recursors(self)?;
        if naux == 0 {
            return Ok(());
        }
        // Nested: put the nested occurrences back into the block's types, constructors and recursors.
        let all_main: Vec<u32> = b.ind_ids[..n].to_vec();
        let mut rec_map: Vec<(u32, u32)> = Vec::new();
        let mut k = 0;
        while k < naux {
            rec_map.push((b.rec_ids[n + k], (end + k) as u32));
            k += 1;
        }
        let rec_ls = b.to_rec_lparams();
        let mut inv = Vec::new(); // recursor universes -> occurrences' universes (Param(i) stays for the block's)
        let mut i = 0;
        while i < b.nl {
            inv.push(Level::Param(if b.elim_param { i as u32 + 1 } else { i as u32 }));
            i += 1;
        }
        let _ = rec_ls;
        let mut new_ctors: Vec<(u32, E)> = Vec::new();
        let mut t = 0;
        while t < n {
            for c in b.ctor_ids[t].clone() {
                let ty = self.consts[c as usize].ty.clone();
                let r = b.restore(self, &ty, &[], &param_levels(b.nl))?;
                new_ctors.push((c, r));
            }
            t += 1;
        }
        let mut new_recs: Vec<(String, E, Vec<RecRule>, RecVal)> = Vec::new();
        let main_name = self.consts[b.ind_ids[0] as usize].name.clone();
        let mut k = 0;
        while k < n + naux {
            let rid = b.rec_ids[k];
            let (rlp, rty) = {
                let c = &self.consts[rid as usize];
                (c.lparams.clone(), c.ty.clone())
            };
            let _ = rlp;
            let nty = b.restore(self, &rty, &rec_map, &inv)?;
            let mut rules = Vec::new();
            let (rv_nparams, rv_nindices, rv_nmotives, rv_nminors, rv_k) = match &self.consts[rid as usize].kind {
                Kind::Rec(rv) => (rv.nparams, rv.nindices, rv.nmotives, rv.nminors, rv.k),
                _ => return Err("internal error: recursor expected".to_string()),
            };
            let old_rules: Vec<(u32, usize, E)> = match &self.consts[rid as usize].kind {
                Kind::Rec(rv) => {
                    let mut v = Vec::new();
                    for r in &rv.rules {
                        v.push((r.ctor, r.nfields, r.rhs.clone()));
                    }
                    v
                }
                _ => Vec::new(),
            };
            for (ctor, nf, rhs) in old_rules {
                let nrhs = b.restore(self, &rhs, &rec_map, &inv)?;
                let mut c2 = ctor;
                for (ac, _, orig) in &b.aux_ctor_of {
                    if *ac == ctor {
                        c2 = *orig;
                    }
                }
                rules.push(RecRule { ctor: c2, nfields: nf, rhs: nrhs });
            }
            // the major premise's inductive, from the restored type
            let mut mt = nty.clone();
            let mut j = 0;
            while j < rv_nparams + rv_nmotives + rv_nminors + rv_nindices {
                mt = match &mt.k {
                    K::Pi(_, bb) => bb.clone(),
                    _ => return Err("internal error: malformed recursor".to_string()),
                };
                j += 1;
            }
            let ind = match &mt.k {
                K::Pi(d, _) => head_const(d).unwrap_or(NONE),
                _ => NONE,
            };
            let name =
                if k < n { self.consts[rid as usize].name.clone() } else { format!("{}.rec_{}", main_name, k - n + 1) };
            new_recs.push((
                name,
                nty,
                rules,
                RecVal {
                    ind,
                    all: all_main.clone(),
                    nparams: rv_nparams,
                    nindices: rv_nindices,
                    nmotives: rv_nmotives,
                    nminors: rv_nminors,
                    rules: Vec::new(),
                    k: rv_k,
                },
            ));
            k += 1;
        }
        let rec_lparams = self.consts[b.rec_ids[0] as usize].lparams.clone();
        // back to the block without the auxiliary types
        self.truncate(end);
        let mut t = 0;
        while t < n {
            let id = b.ind_ids[t];
            if let Kind::Ind(iv) = &mut self.consts[id as usize].kind {
                iv.all = all_main.clone();
                iv.nnested = naux;
            }
            t += 1;
        }
        for (c, ty) in new_ctors {
            self.consts[c as usize].ty = ty;
        }
        let mut k = 0;
        for (name, ty, rules, mut rv) in new_recs {
            rv.rules = rules;
            let c = Const { name: name.clone(), lparams: rec_lparams.clone(), ps: Vec::new(), ty, kind: Kind::Rec(rv) };
            if k < n {
                self.set(b.rec_ids[k], c);
            } else {
                self.push(c)?;
            }
            k += 1;
        }
        // The nested occurrences were replaced by auxiliary types, so their parameters were never checked; and the
        // restored terms are re-checked in the final environment.
        for a in &b.aux {
            b.tc(self).infer(&a.nested, false)?;
        }
        let mut t = 0;
        while t < n {
            for c in b.ctor_ids[t].clone() {
                let ty = self.consts[c as usize].ty.clone();
                Tc::new(self, b.nl as u32).ensure_type(&ty)?;
            }
            t += 1;
        }
        let mut ids: Vec<usize> = Vec::new();
        let mut k = 0;
        while k < n {
            ids.push(b.rec_ids[k] as usize);
            k += 1;
        }
        let mut k = 0;
        while k < naux {
            ids.push(end + k);
            k += 1;
        }
        for id in ids {
            let nlp = self.consts[id].lparams.len() as u32;
            let ty = self.consts[id].ty.clone();
            Tc::new(self, nlp).ensure_type(&ty)?;
            let mut rhss = Vec::new();
            if let Kind::Rec(rv) = &self.consts[id].kind {
                for r in &rv.rules {
                    rhss.push(r.rhs.clone());
                }
            }
            for r in rhss {
                Tc::new(self, nlp).infer(&r, false)?;
            }
        }
        Ok(())
    }
}
