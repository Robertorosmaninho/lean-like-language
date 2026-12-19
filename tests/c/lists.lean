-- Listas compartilhadas, únicas, aninhadas e de Bool: exercita a contagem de referências e o reaproveitamento.
def app : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: app xs ys

def rev : List Nat → List Nat
  | [] => []
  | x :: xs => app (rev xs) [x]

def range : Nat → List Nat
  | 0 => []
  | n + 1 => n :: range n

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

def len : List Nat → Nat
  | [] => 0
  | _ :: xs => 1 + len xs

def evens : List Nat → List Bool
  | [] => []
  | x :: xs => (x % 2 == 0) :: evens xs

def countTrue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

def dropWhileSmall (k : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x < k then dropWhileSmall k xs else x :: xs

def chunks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, l => l :: chunks n (dropWhileSmall n l)

def sizes : List (List Nat) → Nat
  | [] => 0
  | l :: ls => len l + sizes ls

def pairUp : List Nat → List Nat
  | x :: y :: rest => (x + y) :: pairUp rest
  | _ => []

def main : IO Unit := do
  IO.println (toString (sum (app (range 100) (range 100))))
  IO.println (toString (sum (rev (range 300))))
  IO.println (toString (countTrue (evens (range 101))))
  IO.println (toString (sizes (chunks 20 (rev (range 30)))))
  IO.println (toString (sum (pairUp (range 11))))
  IO.println (toString (len (app (rev (range 50)) (range 50)) == 100))
