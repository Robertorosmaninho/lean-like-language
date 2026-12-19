-- `main` sem `do`, como o Lean aceita.
def dobro (n : Nat) : Nat := n + n

def main : IO Unit := IO.println (toString (dobro 21))
