-- `!b` com a precedência do Lean: pega `==` (`!1 == 2` é `!(1 == 2)`), mas não `&&` (`!false && false` é
-- `(!false) && false`). Os teoremas foram conferidos no Lean 4.37.1.
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !odd n

def countOdd : List Nat → Nat
  | [] => 0
  | x :: xs => (if !odd x then 0 else 1) + countOdd xs

theorem neg_eq : (!1 == 2) = true := by decide
theorem neg_and : (!false && false) = false := by decide
theorem odd_7 : odd 7 = true := by decide

def main : IO Unit := do
  IO.println (toString (odd 10))
  IO.println (toString (!odd 10 && odd 3))
  IO.println (toString (countOdd [1, 2, 3, 4, 5]))
