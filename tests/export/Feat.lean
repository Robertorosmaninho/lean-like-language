-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
-- Source of feat.ndjson.gz, the export test: kernel features a Lean library relies on. Regenerate with Lean 4.37.1:
--   lean -o Feat.olean Feat.lean
--   LEAN_PATH=.:$(lean --print-libdir) leanexport Feat -- even_two tree_size point_eta parity_five str_lit \
--     str_append nat_ops k_like fib_ten | gzip -9 -n > feat.ndjson.gz
-- (leanexport ships with the Lean toolchain; it exports these theorems and everything they depend on.)

-- mutual inductive types
mutual
inductive Even : Nat → Prop
  | zero : Even 0
  | succ : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ : Even n → Odd (n + 1)
end

theorem even_two : Even 2 := .succ (.succ .zero)

-- a nested inductive type (through List), with structural recursion over it
inductive Tree (α : Type) where
  | node : α → List (Tree α) → Tree α

def Tree.size {α : Type} : Tree α → Nat
  | .node _ ts => 1 + sizes ts
where sizes : List (Tree α) → Nat
  | [] => 0
  | t :: ts => t.size + sizes ts

theorem tree_size : (Tree.node 1 [.node 2 [], .node 3 []]).size = 3 := rfl

-- structure eta
structure Point where
  x : Nat
  y : Nat

theorem point_eta (p : Point) : p = ⟨p.x, p.y⟩ := rfl

-- the quotient
def parity : Quot (fun a b : Nat => a % 2 = b % 2) → Nat :=
  Quot.lift (· % 2) (fun _ _ h => h)

theorem parity_five : parity (Quot.mk _ 5) = 1 := rfl

-- string literals, and the Nat operations the kernel computes on literals
theorem str_lit : "hi" = String.ofList ['h', 'i'] := rfl
theorem str_append : "ab" ++ "c" = "abc" := by decide
theorem nat_ops : Nat.gcd 12 18 = 6 ∧ 2 ^ 70 % 7 = 2 ∧ (5 <<< 3) = 40 ∧ (1000 >>> 3) = 125 ∧ (12 &&& 10) = 8 ∧ (12 ||| 3) = 15 ∧ (12 ^^^ 10) = 6 := by decide

-- K-like reduction: Eq.rec computes on a proof that is a variable
theorem k_like (h : (2 : Nat) = 2) : @Eq.rec Nat 2 (fun _ _ => Nat) 5 2 h = 5 := rfl

-- structural recursion (brecOn), by decide
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem fib_ten : fib 10 = 55 := by decide
