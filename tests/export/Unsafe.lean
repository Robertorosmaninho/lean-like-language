-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
-- Source of unsafe.ndjson.gz: unsafe declarations, which only unsafe ones may use. Regenerate with Lean 4.37.1 (the
-- exporter leaves unsafe declarations out unless asked):
--   lean -o Unsafe.olean Unsafe.lean
--   LEAN_PATH=.:$(lean --print-libdir) leanexport --export-unsafe Unsafe | gzip -9 -n > unsafe.ndjson.gz
prelude
noncomputable section
inductive N where
  | z : N
  | s : N → N
inductive B where
  | t : B
  | f : B
unsafe def uloop : N → N := fun n => uloop (N.s n)
mutual
unsafe def ev (n : N) : B := N.rec (motive := fun _ => B) B.t (fun m _ => od m) n
unsafe def od (n : N) : B := N.rec (motive := fun _ => B) B.f (fun m _ => ev m) n
end
unsafe inductive Bad where
  | mk : (Bad → N) → Bad
unsafe def selfApply (b : Bad) : N := Bad.rec (motive := fun _ => N) (fun g => g b) b
unsafe axiom uax : N
unsafe def useAll : B := ev (N.s (uloop (selfApply (Bad.mk (fun _ => uax)))))
end
