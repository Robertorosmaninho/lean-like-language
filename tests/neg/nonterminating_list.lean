def h : List Nat → Nat
  | [] => 0
  | x :: xs => h (x :: xs)
