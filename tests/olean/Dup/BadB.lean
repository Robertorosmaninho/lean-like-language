-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
-- B, with another theorem `same`: not the same constant as A's
prelude
import Dup.Base

theorem same : Eq (Nat.succ Nat.zero) (Nat.succ Nat.zero) := Eq.refl _
