-- Naive recursion: calls and returns.
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def main (args : List String) : IO Unit :=
  IO.println s!"{fib (args.headD "30").toNat!}"
