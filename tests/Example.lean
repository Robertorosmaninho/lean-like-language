-- The experiment's example: the same file runs in Lean 4 and in the mini-Lean (in Rattle).
-- Uses only structural recursion, Nat, Bool and List Nat.

-- Pseudorandom generator (linear congruential) and a list of n numbers < 1000.
def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def gen : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => (s % 1000) :: gen n (lcg s)

-- Insertion sort.
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (isort xs)

-- Executable specification: the output is sorted and is a permutation of the input.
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

-- Naive Fibonacci (exponential on purpose).
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

-- Primes by trial division.
def noDiv (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => n % (d + 2) != 0 && noDiv n (d + 1)

def isPrime (n : Nat) : Bool := n ≥ 2 && noDiv n (n - 1)

def countPrimes : Nat → Nat
  | 0 => 0
  | n + 1 => (if isPrime n then 1 else 0) + countPrimes n

-- Euclid's GCD, with fuel so that the recursion is structural.
def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => if b == 0 then a else gcdF f b (a % b)

-- Proofs, checked by the kernel by evaluation.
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
