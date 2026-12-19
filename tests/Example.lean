-- Exemplo do experimento: o mesmo arquivo roda no Lean 4 e no mini-Lean (em Rattle).
-- Só usa recursão estrutural, Nat, Bool e List Nat.

-- Gerador pseudoaleatório (congruencial linear) e uma lista de n números < 1000.
def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def gen : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => (s % 1000) :: gen n (lcg s)

-- Ordenação por inserção.
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (isort xs)

-- Especificação executável: a saída está ordenada e é uma permutação da entrada.
def sortedFrom : Nat → List Nat → Bool
  | _, [] => true
  | p, x :: xs => p ≤ x && sortedFrom x xs

def sorted : List Nat → Bool
  | [] => true
  | x :: xs => sortedFrom x xs

def count (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == v then 1 else 0) + count v xs

def sameCounts : Nat → List Nat → List Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b => count k a == count k b && sameCounts k a b

def sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

-- Fibonacci ingênuo (exponencial de propósito).
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

-- Primos por divisão por tentativa.
def noDiv (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => n % (d + 2) != 0 && noDiv n (d + 1)

def isPrime (n : Nat) : Bool := n ≥ 2 && noDiv n (n - 1)

def countPrimes : Nat → Nat
  | 0 => 0
  | n + 1 => (if isPrime n then 1 else 0) + countPrimes n

-- MDC de Euclides, com combustível para a recursão ser estrutural.
def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdF f b (a % b)

-- Provas, checadas pelo kernel por avaliação.
theorem fib_20 : fib 20 = 6765 := by decide +kernel
theorem primes_200 : countPrimes 200 = 46 := by decide +kernel
theorem gcd_ex : gcdF 50 1071 462 = 21 := by decide +kernel
theorem sort_sorted : sorted (isort (gen 40 7)) = true := by decide +kernel
theorem sort_perm : sameCounts 1000 (gen 40 7) (isort (gen 40 7)) = true := by decide +kernel

def main : IO Unit := do
  IO.println (toString (fib 30))
  IO.println (toString (sum (isort (gen 3000 7))))
  IO.println (toString (sorted (isort (gen 3000 7))))
  IO.println (toString (countPrimes 5000))
  IO.println (toString (gcdF 100 832040 514229))
