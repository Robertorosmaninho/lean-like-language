-- Copyright 2026 Roberto Rosmaninho
-- SPDX-License-Identifier: Apache-2.0
import Lean
open Lean

-- Re-saves Small.olean as SmallClosure.olean, with a closure among its extension entries (Small.lean says how).
unsafe def run : IO Unit := do
  let (md, _) ← readModuleData "Small.olean"
  let k ← IO.monoNanosNow
  let f : Nat → Nat := fun n => n + k
  let e : EnvExtensionEntry := unsafeCast f
  let md := { md with entries := md.entries.push (`closure, #[e]) }
  let _ ← CompactedRegion.save "SmallClosure.olean" `Small md #[] none (allowClosures := true)

def main : IO Unit := unsafe run
