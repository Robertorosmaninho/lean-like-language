-- Small-Nat arithmetic in a tight loop (the interpreter's dispatch, boxed scalars).
def loop (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    s := (s + i * i) % 1000000007
  return s

def main (args : List String) : IO Unit :=
  IO.println s!"{loop (args.headD "10000000").toNat!}"
