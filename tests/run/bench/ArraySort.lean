-- Arrays: building, in-place updates, sorting.
def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def main (args : List String) : IO Unit := do
  let n := (args.headD "300000").toNat!
  let mut a : Array Nat := Array.mkEmpty n
  let mut s : UInt64 := 42
  for _ in [0:n] do
    s := lcg s
    a := a.push (s >>> 33).toNat
  let b := a.qsort (· < ·)
  IO.println s!"{b[0]!} {b[n/2]!} {b[n-1]!} {b.foldl (· + ·) 0}"
