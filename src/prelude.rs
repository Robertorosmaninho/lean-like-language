// Copyright 2026 Roberto Rosmaninho
// SPDX-License-Identifier: Apache-2.0

// The lll prelude, in core syntax (see kparse.rs). It follows the Lean 4.37 prelude in everything the kernel evaluates
// when checking `decide` (Decidable as a structure, Bool.rec, the HAdd/OfNat/BEq classes and the Nat instances, brecOn
// with projections); the differences are marked with "Lean:". Everything here goes through the kernel on every run.

pub const PRELUDE: &str = "
inductive PUnit.{u} : Sort u where
  | unit : PUnit.{u}

def Unit : Type := PUnit.{1}

inductive PProd.{u, v} (α : Sort u) (β : Sort v) : Sort (max (max 1 u) v) where
  | mk : (fst : α) → (snd : β) → PProd.{u, v} α β

inductive True : Prop where
  | intro : True

inductive False : Prop where

def False.elim.{u} : (C : Sort u) → False → C :=
  fun (C : Sort u) (h : False) => False.rec.{u} (fun (x : False) => C) h

def Not : Prop → Prop := fun (a : Prop) => a → False

inductive Eq.{u} (α : Sort u) (a : α) : α → Prop where
  | refl : Eq.{u} α a a

inductive Bool : Type where
  | false : Bool
  | true : Bool

inductive Nat : Type where
  | zero : Nat
  | succ : Nat → Nat

inductive List.{u} (α : Type u) : Type u where
  | nil : List.{u} α
  | cons : α → List.{u} α → List.{u} α

-- Bool (Lean 4.37: not, and and or are defined directly by Bool.rec)

def Bool.not : Bool → Bool :=
  fun (b : Bool) => Bool.rec.{1} (fun (x : Bool) => Bool) Bool.true Bool.false b

def Bool.and : Bool → Bool → Bool :=
  fun (x y : Bool) => Bool.rec.{1} (fun (z : Bool) => Bool) Bool.false y x

def Bool.or : Bool → Bool → Bool :=
  fun (x y : Bool) => Bool.rec.{1} (fun (z : Bool) => Bool) y Bool.true x

def Bool.beq : Bool → Bool → Bool :=
  fun (a b : Bool) => Bool.casesOn.{1} (fun (x : Bool) => Bool) b (Bool.not a) a

theorem Bool.false_ne_true : Eq.{1} Bool Bool.false Bool.true → False :=
  fun (h : Eq.{1} Bool Bool.false Bool.true) =>
    Eq.rec.{0, 1} Bool Bool.false
      (fun (b : Bool) (e : Eq.{1} Bool Bool.false b) => Bool.casesOn.{1} (fun (x : Bool) => Prop) b True False)
      True.intro Bool.true h

theorem Bool.true_ne_false : Eq.{1} Bool Bool.true Bool.false → False :=
  fun (h : Eq.{1} Bool Bool.true Bool.false) =>
    Eq.rec.{0, 1} Bool Bool.true
      (fun (b : Bool) (e : Eq.{1} Bool Bool.true b) => Bool.casesOn.{1} (fun (x : Bool) => Prop) b False True)
      True.intro Bool.false h

-- Decidable (Lean 4.37): a structure with the boolean `decide` and the proof that it reflects the proposition.

def Bool.Reflects : Bool → Prop → Prop :=
  fun (b : Bool) (p : Prop) => Bool.casesOn.{1} (fun (x : Bool) => Prop) b (Not p) p

inductive Decidable (p : Prop) : Type where
  | intro : (decide : Bool) → Bool.Reflects decide p → Decidable p

def Decidable.decide : (p : Prop) → Decidable p → Bool :=
  fun (p : Prop) (h : Decidable p) => proj Decidable 0 h

def Decidable.isTrue : (p : Prop) → p → Decidable p :=
  fun (p : Prop) (h : p) => Decidable.intro p Bool.true h

def Decidable.isFalse : (p : Prop) → Not p → Decidable p :=
  fun (p : Prop) (h : Not p) => Decidable.intro p Bool.false h

def dite.{u} : (α : Sort u) → (c : Prop) → Decidable c → (c → α) → (Not c → α) → α :=
  fun (α : Sort u) (c : Prop) (h : Decidable c) (t : c → α) (e : Not c → α) =>
    Bool.casesOn.{u} (fun (x : Bool) => Bool.Reflects x c → α) (Decidable.decide c h) e t (proj Decidable 1 h)

def ite.{u} : (α : Sort u) → (c : Prop) → Decidable c → α → α → α :=
  fun (α : Sort u) (c : Prop) (h : Decidable c) (t e : α) =>
    dite.{u} α c h (fun (x : c) => t) (fun (x : Not c) => e)

theorem of_decide_eq_true : (p : Prop) → (h : Decidable p) → Eq.{1} Bool (Decidable.decide p h) Bool.true → p :=
  fun (p : Prop) (h : Decidable p) =>
    Decidable.casesOn.{0} p (fun (d : Decidable p) => Eq.{1} Bool (Decidable.decide p d) Bool.true → p) h
      (fun (b : Bool) (r : Bool.Reflects b p) =>
        Bool.casesOn.{0} (fun (x : Bool) => Bool.Reflects x p → Eq.{1} Bool x Bool.true → p) b
          (fun (n : Not p) (e : Eq.{1} Bool Bool.false Bool.true) => False.elim.{0} p (Bool.false_ne_true e))
          (fun (y : p) (e : Eq.{1} Bool Bool.true Bool.true) => y)
          r)

theorem Bool.reflects_beq : (a b : Bool) → Bool.Reflects (Bool.beq a b) (Eq.{1} Bool a b) :=
  fun (a b : Bool) =>
    Bool.casesOn.{0} (fun (x : Bool) => Bool.Reflects (Bool.beq x b) (Eq.{1} Bool x b)) a
      (Bool.casesOn.{0} (fun (y : Bool) => Bool.Reflects (Bool.beq Bool.false y) (Eq.{1} Bool Bool.false y)) b
        (Eq.refl.{1} Bool Bool.false) Bool.false_ne_true)
      (Bool.casesOn.{0} (fun (y : Bool) => Bool.Reflects (Bool.beq Bool.true y) (Eq.{1} Bool Bool.true y)) b
        Bool.true_ne_false (Eq.refl.{1} Bool Bool.true))

theorem Bool.reflects_eq_true : (b : Bool) → Bool.Reflects b (Eq.{1} Bool b Bool.true) :=
  fun (b : Bool) =>
    Bool.casesOn.{0} (fun (x : Bool) => Bool.Reflects x (Eq.{1} Bool x Bool.true)) b
      Bool.false_ne_true (Eq.refl.{1} Bool Bool.true)

def Bool.decEq : (a b : Bool) → Decidable (Eq.{1} Bool a b) :=
  fun (a b : Bool) => Decidable.intro (Eq.{1} Bool a b) (Bool.beq a b) (Bool.reflects_beq a b)

def instDecidableEqBool : (a b : Bool) → Decidable (Eq.{1} Bool a b) := Bool.decEq

-- Nat: the kernel accelerates the operations on literals (like GMP in Lean); the definitions cover the rest.

def Nat.pred : Nat → Nat :=
  fun (n : Nat) => Nat.casesOn.{1} (fun (x : Nat) => Nat) n Nat.zero (fun (k : Nat) => k)

def Nat.add : Nat → Nat → Nat :=
  fun (n m : Nat) => Nat.rec.{1} (fun (x : Nat) => Nat) n (fun (k ih : Nat) => Nat.succ ih) m

def Nat.sub : Nat → Nat → Nat :=
  fun (n m : Nat) => Nat.rec.{1} (fun (x : Nat) => Nat) n (fun (k ih : Nat) => Nat.pred ih) m

def Nat.mul : Nat → Nat → Nat :=
  fun (n m : Nat) => Nat.rec.{1} (fun (x : Nat) => Nat) Nat.zero (fun (k ih : Nat) => Nat.add ih n) m

def Nat.beq : Nat → Nat → Bool :=
  fun (n : Nat) =>
    Nat.rec.{1} (fun (x : Nat) => Nat → Bool)
      (fun (m : Nat) => Nat.casesOn.{1} (fun (x : Nat) => Bool) m Bool.true (fun (k : Nat) => Bool.false))
      (fun (k : Nat) (ih : Nat → Bool) (m : Nat) =>
        Nat.casesOn.{1} (fun (x : Nat) => Bool) m Bool.false (fun (j : Nat) => ih j))
      n

def Nat.ble : Nat → Nat → Bool :=
  fun (n : Nat) =>
    Nat.rec.{1} (fun (x : Nat) => Nat → Bool)
      (fun (m : Nat) => Bool.true)
      (fun (k : Nat) (ih : Nat → Bool) (m : Nat) =>
        Nat.casesOn.{1} (fun (x : Nat) => Bool) m Bool.false (fun (j : Nat) => ih j))
      n

-- Lean: div and mod use well-founded recursion; here, structural recursion with fuel x + 1.
def Nat.div : Nat → Nat → Nat :=
  fun (x y : Nat) =>
    Nat.rec.{1} (fun (f : Nat) => Nat → Nat)
      (fun (a : Nat) => Nat.zero)
      (fun (f : Nat) (ih : Nat → Nat) (a : Nat) =>
        Bool.casesOn.{1} (fun (b : Bool) => Nat) (Bool.and (Nat.ble y a) (Bool.not (Nat.beq y Nat.zero)))
          Nat.zero (Nat.succ (ih (Nat.sub a y))))
      (Nat.succ x) x

def Nat.mod : Nat → Nat → Nat :=
  fun (x y : Nat) =>
    Nat.rec.{1} (fun (f : Nat) => Nat → Nat)
      (fun (a : Nat) => a)
      (fun (f : Nat) (ih : Nat → Nat) (a : Nat) =>
        Bool.casesOn.{1} (fun (b : Bool) => Nat) (Bool.and (Nat.ble y a) (Bool.not (Nat.beq y Nat.zero)))
          a (ih (Nat.sub a y)))
      (Nat.succ x) x

theorem Nat.succ_congr : (a b : Nat) → Eq.{1} Nat a b → Eq.{1} Nat (Nat.succ a) (Nat.succ b) :=
  fun (a b : Nat) (h : Eq.{1} Nat a b) =>
    Eq.rec.{0, 1} Nat a (fun (x : Nat) (e : Eq.{1} Nat a x) => Eq.{1} Nat (Nat.succ a) (Nat.succ x))
      (Eq.refl.{1} Nat (Nat.succ a)) b h

theorem Nat.succ_inj : (a b : Nat) → Eq.{1} Nat (Nat.succ a) (Nat.succ b) → Eq.{1} Nat a b :=
  fun (a b : Nat) (h : Eq.{1} Nat (Nat.succ a) (Nat.succ b)) =>
    Eq.rec.{0, 1} Nat (Nat.succ a) (fun (x : Nat) (e : Eq.{1} Nat (Nat.succ a) x) => Eq.{1} Nat a (Nat.pred x))
      (Eq.refl.{1} Nat a) (Nat.succ b) h

theorem Nat.zero_ne_succ : (a : Nat) → Eq.{1} Nat Nat.zero (Nat.succ a) → False :=
  fun (a : Nat) (h : Eq.{1} Nat Nat.zero (Nat.succ a)) =>
    Eq.rec.{0, 1} Nat Nat.zero
      (fun (x : Nat) (e : Eq.{1} Nat Nat.zero x) => Nat.casesOn.{1} (fun (y : Nat) => Prop) x True (fun (k : Nat) => False))
      True.intro (Nat.succ a) h

theorem Nat.succ_ne_zero : (a : Nat) → Eq.{1} Nat (Nat.succ a) Nat.zero → False :=
  fun (a : Nat) (h : Eq.{1} Nat (Nat.succ a) Nat.zero) =>
    Eq.rec.{0, 1} Nat (Nat.succ a)
      (fun (x : Nat) (e : Eq.{1} Nat (Nat.succ a) x) => Nat.casesOn.{1} (fun (y : Nat) => Prop) x False (fun (k : Nat) => True))
      True.intro Nat.zero h

theorem Nat.eq_of_beq_eq_true : (n m : Nat) → Eq.{1} Bool (Nat.beq n m) Bool.true → Eq.{1} Nat n m :=
  fun (n : Nat) =>
    Nat.rec.{0} (fun (x : Nat) => (m : Nat) → Eq.{1} Bool (Nat.beq x m) Bool.true → Eq.{1} Nat x m)
      (fun (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq Nat.zero y) Bool.true → Eq.{1} Nat Nat.zero y) m
          (fun (h : Eq.{1} Bool Bool.true Bool.true) => Eq.refl.{1} Nat Nat.zero)
          (fun (j : Nat) (h : Eq.{1} Bool Bool.false Bool.true) =>
            False.elim.{0} (Eq.{1} Nat Nat.zero (Nat.succ j)) (Bool.false_ne_true h)))
      (fun (k : Nat) (ih : (m : Nat) → Eq.{1} Bool (Nat.beq k m) Bool.true → Eq.{1} Nat k m) (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq (Nat.succ k) y) Bool.true → Eq.{1} Nat (Nat.succ k) y) m
          (fun (h : Eq.{1} Bool Bool.false Bool.true) =>
            False.elim.{0} (Eq.{1} Nat (Nat.succ k) Nat.zero) (Bool.false_ne_true h))
          (fun (j : Nat) (h : Eq.{1} Bool (Nat.beq k j) Bool.true) => Nat.succ_congr k j (ih j h)))
      n

theorem Nat.ne_of_beq_eq_false : (n m : Nat) → Eq.{1} Bool (Nat.beq n m) Bool.false → Eq.{1} Nat n m → False :=
  fun (n : Nat) =>
    Nat.rec.{0} (fun (x : Nat) => (m : Nat) → Eq.{1} Bool (Nat.beq x m) Bool.false → Eq.{1} Nat x m → False)
      (fun (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq Nat.zero y) Bool.false → Eq.{1} Nat Nat.zero y → False) m
          (fun (h : Eq.{1} Bool Bool.true Bool.false) (e : Eq.{1} Nat Nat.zero Nat.zero) => Bool.true_ne_false h)
          (fun (j : Nat) (h : Eq.{1} Bool Bool.false Bool.false) (e : Eq.{1} Nat Nat.zero (Nat.succ j)) =>
            Nat.zero_ne_succ j e))
      (fun (k : Nat) (ih : (m : Nat) → Eq.{1} Bool (Nat.beq k m) Bool.false → Eq.{1} Nat k m → False) (m : Nat) =>
        Nat.casesOn.{0} (fun (y : Nat) => Eq.{1} Bool (Nat.beq (Nat.succ k) y) Bool.false → Eq.{1} Nat (Nat.succ k) y → False) m
          (fun (h : Eq.{1} Bool Bool.false Bool.false) (e : Eq.{1} Nat (Nat.succ k) Nat.zero) => Nat.succ_ne_zero k e)
          (fun (j : Nat) (h : Eq.{1} Bool (Nat.beq k j) Bool.false) (e : Eq.{1} Nat (Nat.succ k) (Nat.succ j)) =>
            ih j h (Nat.succ_inj k j e)))
      n

theorem Nat.reflects_beq : (n m : Nat) → Bool.Reflects (Nat.beq n m) (Eq.{1} Nat n m) :=
  fun (n m : Nat) =>
    Bool.casesOn.{0} (fun (b : Bool) => Eq.{1} Bool (Nat.beq n m) b → Bool.Reflects b (Eq.{1} Nat n m)) (Nat.beq n m)
      (fun (h : Eq.{1} Bool (Nat.beq n m) Bool.false) => Nat.ne_of_beq_eq_false n m h)
      (fun (h : Eq.{1} Bool (Nat.beq n m) Bool.true) => Nat.eq_of_beq_eq_true n m h)
      (Eq.refl.{1} Bool (Nat.beq n m))

def Nat.decEq : (n m : Nat) → Decidable (Eq.{1} Nat n m) :=
  fun (n m : Nat) => Decidable.intro (Eq.{1} Nat n m) (Nat.beq n m) (Nat.reflects_beq n m)

def instDecidableEqNat : (a b : Nat) → Decidable (Eq.{1} Nat a b) := Nat.decEq

-- Lean: Nat.le is an inductive (with the LE class on top); here it is the boolean equality. The `decide` of Nat.decLe
-- is the same Nat.ble as Lean's, so the kernel does the same computation; only the proof (never evaluated) differs.
def Nat.le : Nat → Nat → Prop := fun (n m : Nat) => Eq.{1} Bool (Nat.ble n m) Bool.true

def Nat.decLe : (n m : Nat) → Decidable (Nat.le n m) :=
  fun (n m : Nat) => Decidable.intro (Nat.le n m) (Nat.ble n m) (Bool.reflects_eq_true (Nat.ble n m))

def Nat.lt : Nat → Nat → Prop := fun (n m : Nat) => Nat.le (Nat.succ n) m

def Nat.decLt : (n m : Nat) → Decidable (Nat.lt n m) :=
  fun (n m : Nat) => Nat.decLe (Nat.succ n) m

-- Lean's operator classes, so that `a + b` goes through the same instances in the kernel.

inductive OfNat.{u} (α : Type u) (n : Nat) : Type u where
  | mk : (ofNat : α) → OfNat.{u} α n
def OfNat.ofNat.{u} : (α : Type u) → (n : Nat) → OfNat.{u} α n → α :=
  fun (α : Type u) (n : Nat) (self : OfNat.{u} α n) => proj OfNat 0 self
def instOfNatNat : (n : Nat) → OfNat.{0} Nat n := fun (n : Nat) => OfNat.mk.{0} Nat n n

inductive Add.{u} (α : Type u) : Type u where
  | mk : (add : α → α → α) → Add.{u} α
inductive Sub.{u} (α : Type u) : Type u where
  | mk : (sub : α → α → α) → Sub.{u} α
inductive Mul.{u} (α : Type u) : Type u where
  | mk : (mul : α → α → α) → Mul.{u} α
inductive Div.{u} (α : Type u) : Type u where
  | mk : (div : α → α → α) → Div.{u} α
inductive Mod.{u} (α : Type u) : Type u where
  | mk : (mod : α → α → α) → Mod.{u} α
def Add.add.{u} : (α : Type u) → Add.{u} α → α → α → α := fun (α : Type u) (self : Add.{u} α) => proj Add 0 self
def Sub.sub.{u} : (α : Type u) → Sub.{u} α → α → α → α := fun (α : Type u) (self : Sub.{u} α) => proj Sub 0 self
def Mul.mul.{u} : (α : Type u) → Mul.{u} α → α → α → α := fun (α : Type u) (self : Mul.{u} α) => proj Mul 0 self
def Div.div.{u} : (α : Type u) → Div.{u} α → α → α → α := fun (α : Type u) (self : Div.{u} α) => proj Div 0 self
def Mod.mod.{u} : (α : Type u) → Mod.{u} α → α → α → α := fun (α : Type u) (self : Mod.{u} α) => proj Mod 0 self

inductive HAdd.{u, v, w} (α : Type u) (β : Type v) (γ : Type w) : Type (max (max u v) w) where
  | mk : (hAdd : α → β → γ) → HAdd.{u, v, w} α β γ
inductive HSub.{u, v, w} (α : Type u) (β : Type v) (γ : Type w) : Type (max (max u v) w) where
  | mk : (hSub : α → β → γ) → HSub.{u, v, w} α β γ
inductive HMul.{u, v, w} (α : Type u) (β : Type v) (γ : Type w) : Type (max (max u v) w) where
  | mk : (hMul : α → β → γ) → HMul.{u, v, w} α β γ
inductive HDiv.{u, v, w} (α : Type u) (β : Type v) (γ : Type w) : Type (max (max u v) w) where
  | mk : (hDiv : α → β → γ) → HDiv.{u, v, w} α β γ
inductive HMod.{u, v, w} (α : Type u) (β : Type v) (γ : Type w) : Type (max (max u v) w) where
  | mk : (hMod : α → β → γ) → HMod.{u, v, w} α β γ
def HAdd.hAdd.{u, v, w} : (α : Type u) → (β : Type v) → (γ : Type w) → HAdd.{u, v, w} α β γ → α → β → γ :=
  fun (α : Type u) (β : Type v) (γ : Type w) (self : HAdd.{u, v, w} α β γ) => proj HAdd 0 self
def HSub.hSub.{u, v, w} : (α : Type u) → (β : Type v) → (γ : Type w) → HSub.{u, v, w} α β γ → α → β → γ :=
  fun (α : Type u) (β : Type v) (γ : Type w) (self : HSub.{u, v, w} α β γ) => proj HSub 0 self
def HMul.hMul.{u, v, w} : (α : Type u) → (β : Type v) → (γ : Type w) → HMul.{u, v, w} α β γ → α → β → γ :=
  fun (α : Type u) (β : Type v) (γ : Type w) (self : HMul.{u, v, w} α β γ) => proj HMul 0 self
def HDiv.hDiv.{u, v, w} : (α : Type u) → (β : Type v) → (γ : Type w) → HDiv.{u, v, w} α β γ → α → β → γ :=
  fun (α : Type u) (β : Type v) (γ : Type w) (self : HDiv.{u, v, w} α β γ) => proj HDiv 0 self
def HMod.hMod.{u, v, w} : (α : Type u) → (β : Type v) → (γ : Type w) → HMod.{u, v, w} α β γ → α → β → γ :=
  fun (α : Type u) (β : Type v) (γ : Type w) (self : HMod.{u, v, w} α β γ) => proj HMod 0 self
def instHAdd.{u} : (α : Type u) → Add.{u} α → HAdd.{u, u, u} α α α :=
  fun (α : Type u) (i : Add.{u} α) => HAdd.mk.{u, u, u} α α α (fun (a b : α) => Add.add.{u} α i a b)
def instHSub.{u} : (α : Type u) → Sub.{u} α → HSub.{u, u, u} α α α :=
  fun (α : Type u) (i : Sub.{u} α) => HSub.mk.{u, u, u} α α α (fun (a b : α) => Sub.sub.{u} α i a b)
def instHMul.{u} : (α : Type u) → Mul.{u} α → HMul.{u, u, u} α α α :=
  fun (α : Type u) (i : Mul.{u} α) => HMul.mk.{u, u, u} α α α (fun (a b : α) => Mul.mul.{u} α i a b)
def instHDiv.{u} : (α : Type u) → Div.{u} α → HDiv.{u, u, u} α α α :=
  fun (α : Type u) (i : Div.{u} α) => HDiv.mk.{u, u, u} α α α (fun (a b : α) => Div.div.{u} α i a b)
def instHMod.{u} : (α : Type u) → Mod.{u} α → HMod.{u, u, u} α α α :=
  fun (α : Type u) (i : Mod.{u} α) => HMod.mk.{u, u, u} α α α (fun (a b : α) => Mod.mod.{u} α i a b)
def instAddNat : Add.{0} Nat := Add.mk.{0} Nat Nat.add
def instSubNat : Sub.{0} Nat := Sub.mk.{0} Nat Nat.sub
def instMulNat : Mul.{0} Nat := Mul.mk.{0} Nat Nat.mul
def Nat.instDiv : Div.{0} Nat := Div.mk.{0} Nat Nat.div
def Nat.instMod : Mod.{0} Nat := Mod.mk.{0} Nat Nat.mod

inductive BEq.{u} (α : Type u) : Type u where
  | mk : (beq : α → α → Bool) → BEq.{u} α
def BEq.beq.{u} : (α : Type u) → BEq.{u} α → α → α → Bool := fun (α : Type u) (self : BEq.{u} α) => proj BEq 0 self
def instBEqOfDecidableEq.{u} : (α : Type u) → ((a b : α) → Decidable (Eq.{u+1} α a b)) → BEq.{u} α :=
  fun (α : Type u) (inst : (a b : α) → Decidable (Eq.{u+1} α a b)) =>
    BEq.mk.{u} α (fun (a b : α) => Decidable.decide (Eq.{u+1} α a b) (inst a b))
def bne.{u} : (α : Type u) → BEq.{u} α → α → α → Bool :=
  fun (α : Type u) (inst : BEq.{u} α) (a b : α) => Bool.not (BEq.beq.{u} α inst a b)

-- Structural recursion: below, brecOn.go and brecOn, like the ones Lean 4.37 generates for each inductive.

def Nat.below.{u} : (motive : Nat → Sort u) → Nat → Sort (max 1 u) :=
  fun (motive : Nat → Sort u) (t : Nat) =>
    Nat.rec.{(max 1 u)+1} (fun (x : Nat) => Sort (max 1 u)) PUnit.{max 1 u}
      (fun (n : Nat) (ih : Sort (max 1 u)) => PProd.{u, max 1 u} (motive n) ih) t

def Nat.brecOn.go.{u} : (motive : Nat → Sort u) → (t : Nat) → ((n : Nat) → Nat.below.{u} motive n → motive n) →
    PProd.{u, max 1 u} (motive t) (Nat.below.{u} motive t) :=
  fun (motive : Nat → Sort u) (t : Nat) (F : (n : Nat) → Nat.below.{u} motive n → motive n) =>
    Nat.rec.{max 1 u} (fun (n : Nat) => PProd.{u, max 1 u} (motive n) (Nat.below.{u} motive n))
      (PProd.mk.{u, max 1 u} (motive Nat.zero) (Nat.below.{u} motive Nat.zero)
        (F Nat.zero PUnit.unit.{max 1 u}) PUnit.unit.{max 1 u})
      (fun (n : Nat) (ih : PProd.{u, max 1 u} (motive n) (Nat.below.{u} motive n)) =>
        PProd.mk.{u, max 1 u} (motive (Nat.succ n)) (Nat.below.{u} motive (Nat.succ n)) (F (Nat.succ n) ih) ih)
      t

def Nat.brecOn.{u} : (motive : Nat → Sort u) → (t : Nat) → ((n : Nat) → Nat.below.{u} motive n → motive n) → motive t :=
  fun (motive : Nat → Sort u) (t : Nat) (F : (n : Nat) → Nat.below.{u} motive n → motive n) =>
    proj PProd 0 (Nat.brecOn.go.{u} motive t F)

def List.below.{u, v} : (α : Type v) → (motive : List.{v} α → Sort u) → List.{v} α → Sort (max 1 u) :=
  fun (α : Type v) (motive : List.{v} α → Sort u) (t : List.{v} α) =>
    List.rec.{(max 1 u)+1, v} α (fun (x : List.{v} α) => Sort (max 1 u)) PUnit.{max 1 u}
      (fun (h : α) (tl : List.{v} α) (ih : Sort (max 1 u)) => PProd.{u, max 1 u} (motive tl) ih) t

def List.brecOn.go.{u, v} : (α : Type v) → (motive : List.{v} α → Sort u) → (t : List.{v} α) →
    ((l : List.{v} α) → List.below.{u, v} α motive l → motive l) →
    PProd.{u, max 1 u} (motive t) (List.below.{u, v} α motive t) :=
  fun (α : Type v) (motive : List.{v} α → Sort u) (t : List.{v} α)
      (F : (l : List.{v} α) → List.below.{u, v} α motive l → motive l) =>
    List.rec.{max 1 u, v} α (fun (l : List.{v} α) => PProd.{u, max 1 u} (motive l) (List.below.{u, v} α motive l))
      (PProd.mk.{u, max 1 u} (motive (List.nil.{v} α)) (List.below.{u, v} α motive (List.nil.{v} α))
        (F (List.nil.{v} α) PUnit.unit.{max 1 u}) PUnit.unit.{max 1 u})
      (fun (h : α) (tl : List.{v} α) (ih : PProd.{u, max 1 u} (motive tl) (List.below.{u, v} α motive tl)) =>
        PProd.mk.{u, max 1 u} (motive (List.cons.{v} α h tl)) (List.below.{u, v} α motive (List.cons.{v} α h tl))
          (F (List.cons.{v} α h tl) ih) ih)
      t

def List.brecOn.{u, v} : (α : Type v) → (motive : List.{v} α → Sort u) → (t : List.{v} α) →
    ((l : List.{v} α) → List.below.{u, v} α motive l → motive l) → motive t :=
  fun (α : Type v) (motive : List.{v} α → Sort u) (t : List.{v} α)
      (F : (l : List.{v} α) → List.below.{u, v} α motive l → motive l) =>
    proj PProd 0 (List.brecOn.go.{u, v} α motive t F)

-- Input and output. Lean: String, IO and toString are real definitions and `do` uses the IO monad; here they are
-- opaque primitives, because the kernel only checks the type of `main` and never evaluates them.
axiom String : Type
axiom IO : Type → Type
axiom IO.println : String → IO Unit
axiom IO.seq : IO Unit → IO Unit → IO Unit
axiom Nat.repr : Nat → String
axiom Bool.toString : Bool → String
";
