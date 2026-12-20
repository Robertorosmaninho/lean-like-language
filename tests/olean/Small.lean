-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
-- A small module with no imports, for `lll olean` (tests/run.sh): the fixtures are made from its .olean with Lean 4.37.1.
--   lean -o Small.olean Small.lean
--   SmallNoGmp.olean.gz, its big numbers in Lean's own encoding (as Lean built without GMP writes them):
--     python3 make.py nogmp Small.olean SmallNoGmp.olean && gzip -9n SmallNoGmp.olean
--   SmallClosure.olean.gz, with a closure in its extension entries (SaveClosure.lean, compiled: the interpreter's
--   closures would bring the interpreter's state along), the closure's library renamed:
--     lean -c save.c SaveClosure.lean && leanc save.c -o save && ./save
--     python3 make.py rename SmallClosure.olean out.olean save && mv out.olean SmallClosure.olean && gzip -9n SmallClosure.olean
prelude

universe u

set_option genCtorIdx false
set_option genInjectivity false
set_option genSizeOf false

unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcVoid : Type

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

noncomputable def add (n : Nat) : Nat → Nat := fun m => Nat.rec n (fun _ r => Nat.succ r) m

-- big numbers: wrong if the digits of a big literal are misread
theorem carry : Eq (add 18446744073709551615 (Nat.succ Nat.zero)) 18446744073709551616 := Eq.refl _
