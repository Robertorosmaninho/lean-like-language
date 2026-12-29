-- A program that imports Lean: Json, names, formatting.
import Lean
open Lean

def main : IO Unit := do
  let j := Json.mkObj [("name", "lll"), ("n", (42 : Nat)), ("xs", Json.arr #[1, 2, "x", Json.null])]
  IO.println j.compress
  match Json.parse "{\"a\": [1, 2, {\"b\": true}], \"c\": -3.5e2}" with
  | .ok v => IO.println v.pretty
  | .error e => IO.println e
  let n : Name := `Lean.Elab.Command.elabCommand
  IO.println s!"{n} {n.getPrefix} {n.components.length} {n.hash}"
  let fmt : Format := .group (.nest 2 (.text "f" ++ .line ++ .text "x" ++ .line ++ .text "y"))
  IO.println (fmt.pretty 5)
