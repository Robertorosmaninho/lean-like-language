-- Deep tail recursion (mutual too) and a long list: neither may overflow the stack.
def loop : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => loop n (acc + n + 1)

mutual
def isEven : Nat → Bool
  | 0 => true
  | n+1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n+1 => isEven n
end

def build : Nat → List Nat → List Nat
  | 0, acc => acc
  | n+1, acc => build n ((n+1) :: acc)

def main : IO Unit := do
  IO.println s!"{loop 10000000 0}"
  IO.println s!"{isEven 1000001}"
  let l := build 2000000 []
  IO.println s!"{l.length} {l.foldl (· + ·) 0}"
