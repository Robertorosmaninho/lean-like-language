-- Allocation: building and folding binary trees (reference counting, reuse).
inductive T where
  | leaf
  | node (l : T) (v : Nat) (r : T)

def make : Nat → T
  | 0 => .leaf
  | d+1 => .node (make d) d (make d)

def T.sum : T → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

def T.inc : T → T
  | .leaf => .leaf
  | .node l v r => .node l.inc (v+1) r.inc

def main (args : List String) : IO Unit := do
  let d := (args.headD "20").toNat!
  let mut t := make d
  for _ in [0:5] do
    t := t.inc
  IO.println s!"{t.sum}"
