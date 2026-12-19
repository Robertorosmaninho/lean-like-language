def loop : Nat → Nat
  | 0 => 0
  | n + 1 => loop (n + 1)
