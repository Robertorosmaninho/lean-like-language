-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
-- Modules that declare the same constants, for `lll olean` (tests/run.sh). Made with Lean 4.37.1, from tests/olean:
--   for m in Base A B C D BadB; do LEAN_PATH=. lean -o Dup/$m.olean Dup/$m.lean; done
--   tar -cf - Dup/*.olean | gzip -9n >Dup.tar.gz
prelude

universe u

set_option genCtorIdx false
set_option genInjectivity false
set_option genSizeOf false

inductive Eq {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq a a

inductive Nat where
  | zero : Nat
  | succ (n : Nat) : Nat
