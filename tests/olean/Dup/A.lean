-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
prelude
import Dup.Base

theorem same : Eq Nat.zero Nat.zero := Eq.refl _ -- a theorem in both

axiom prop : Eq Nat.zero Nat.zero -- an axiom in both, a proposition

theorem proved : Eq Nat.zero Nat.zero := Eq.refl _ -- a theorem here, an axiom in B
