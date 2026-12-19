def big : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * big n
theorem b : big 100 = 1267650600228229401496703205376 := by decide
def main : IO Unit := do
  IO.println (toString (big 100))
  IO.println (toString (big 100 - big 99 * 2 + 7))
