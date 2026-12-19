-- `main` without `do`, as Lean accepts.
def double (n : Nat) : Nat := n + n

def main : IO Unit := IO.println (toString (double 21))
