-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
-- A module with no imports, for `lll olean` (tests/run.sh). Fix.olean.gz is made with Lean 4.37.1:
--   lean -o Fix.olean Fix.lean && gzip -9n Fix.olean
prelude

universe u v

set_option genCtorIdx false
set_option genInjectivity false
set_option genSizeOf false

unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PUnit : Sort u where
  | unit : PUnit

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

abbrev Eq.ndrec.{u1, u2} {α : Sort u2} {a : α} {motive : α → Sort u1} (m : motive a) {b : α} (h : Eq a b) :
    motive b :=
  h.rec m

inductive HEq : {α : Sort u} → α → {β : Sort u} → β → Prop where
  | refl (a : α) : HEq a a

def id {α : Sort u} (a : α) : α := a

theorem rfl {α : Sort u} {a : α} : Eq a a := Eq.refl a

abbrev cast {α β : Sort u} (h : Eq α β) (a : α) : β := h.rec a

theorem eq_of_heq {α : Sort u} {a a' : α} (h : HEq a a') : Eq a a' :=
  have : (α β : Sort u) → (a : α) → (b : β) → HEq a b → (h : Eq α β) → Eq (cast h a) b :=
    fun _ _ _ _ h₁ => h₁.rec (fun _ => rfl)
  this α α a a' h rfl

theorem heq_of_eq {α : Sort u} {a a' : α} (h : Eq a a') : HEq a a' :=
  Eq.ndrec (motive := fun x => HEq a x) (HEq.refl a) h

init_quot

structure PProd (α : Sort u) (β : Sort v) where
  fst : α
  snd : β

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

structure Prod (α : Type u) (β : Type v) where
  fst : α
  snd : β

mutual
  inductive Even : Nat → Prop where
    | zero : Even Nat.zero
    | succ : Odd n → Even (Nat.succ n)
  inductive Odd : Nat → Prop where
    | succ : Even n → Odd (Nat.succ n)
end

inductive List (α : Type u) where
  | nil : List α
  | cons : α → List α → List α

inductive Tree (α : Type u) where -- nested
  | node : α → List (Tree α) → Tree α

inductive Rose (α : Type u) where -- reflexive
  | node : α → (Nat → Rose α) → Rose α

noncomputable section

def add (n : Nat) : Nat → Nat := fun m => Nat.rec n (fun _ r => Nat.succ r) m

def swap {α : Type u} {β : Type v} (p : Prod α β) : Prod β α := ⟨p.2, p.1⟩

def two : Nat := Nat.succ (Nat.succ Nat.zero)

-- big numbers: wrong if the digits of a big literal are misread
theorem carry : Eq (add 18446744073709551615 (Nat.succ Nat.zero)) 18446744073709551616 := Eq.refl _

theorem two_add_zero : Eq (add two Nat.zero) two := Eq.refl _

theorem swap_swap {α β : Type} (p : Prod α β) : Eq (swap (swap p)) p := Eq.refl _

axiom Choice : Nat

opaque secret : Nat := two

def Quotiented (r : Nat → Nat → Prop) : Type := Quot r

unsafe def loop (n : Nat) : Nat := loop n

end
