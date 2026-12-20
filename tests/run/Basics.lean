-- Pure functions, recursion, pattern matching, Nat and Int arithmetic.
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

partial def collatz (n : Nat) (steps : Nat := 0) : Nat :=
  if n ≤ 1 then steps
  else if n % 2 == 0 then collatz (n / 2) (steps + 1)
  else collatz (3 * n + 1) (steps + 1)

def sumTo (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n+1] do
    s := s + i
  return s

def main : IO Unit := do
  IO.println s!"fib 25 = {fib 25}"
  IO.println s!"fact 30 = {fact 30}"
  IO.println s!"2^200 = {2^200}"
  IO.println s!"2^200 / 3^50 = {2^200 / 3^50}, mod {2^200 % 3^50}"
  IO.println s!"gcd = {Nat.gcd (2^100 * 3^7) (2^60 * 3^20)}"
  IO.println s!"collatz 27 = {collatz 27}"
  IO.println s!"sumTo 1000 = {sumTo 1000}"
  IO.println s!"sub: {(5 : Nat) - 7}, {(2^70 : Nat) - 1}"
  IO.println s!"int: {(-7 : Int) / 2}, {(-7 : Int) % 2}, {(7 : Int) / -2}, {Int.tdiv (-7) 2}, {Int.tmod (-7) 2}"
  IO.println s!"int big: {(-(2:Int))^100 + 1}, {((2:Int)^90) * (-(3:Int))^40}"
  IO.println s!"log2 {Nat.log2 1000000}, shift {(1 : Nat) <<< 100}, {(2^100 : Nat) >>> 90}"
  IO.println s!"bits {(0xF0F0 : Nat) &&& 0xFF00} {(0xF0F0 : Nat) ||| 0x0F0F} {(0xF0F0 : Nat) ^^^ 0xFFFF}"
  IO.println s!"compare {decide (2^64 < 2^65)} {decide ((10 : Nat) ≤ 3)} {(2^64 : Nat) == 2^64}"
