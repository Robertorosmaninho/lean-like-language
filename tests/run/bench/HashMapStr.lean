-- Std.HashMap and strings: counting words.
import Std.Data.HashMap
def main (args : List String) : IO Unit := do
  let n := (args.headD "200000").toNat!
  let mut m : Std.HashMap String Nat := {}
  for i in [0:n] do
    let k := s!"key{i % 5000}"
    m := m.insert k (m.getD k 0 + i)
  IO.println s!"{m.size} {m.getD "key42" 0} {m.fold (fun acc _ v => acc + v) 0}"
