-- Big numbers: factorial and the digits of the result.
def fact (n : Nat) : Nat := Id.run do
  let mut r := 1
  for i in [1:n+1] do
    r := r * i
  return r

def main (args : List String) : IO Unit := do
  let s := toString (fact (args.headD "5000").toNat!)
  IO.println s!"{s.length} {s.take 20}"
