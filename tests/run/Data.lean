-- Arrays, lists, structures, inductive types, type classes, Option/Except.
structure Point where
  x : Int
  y : Int
deriving Repr, BEq, Hashable

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : α) (r : Tree α)
deriving Repr

def Tree.insert [Ord α] : Tree α → α → Tree α
  | .leaf, v => .node .leaf v .leaf
  | .node l x r, v => match compare v x with
    | .lt => .node (l.insert v) x r
    | .gt => .node l x (r.insert v)
    | .eq => .node l x r

def Tree.toList : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList

inductive Shape where
  | circle (r : Float)
  | rect (w h : Nat)
  | tri (a b c : UInt8)

def Shape.describe : Shape → String
  | .circle r => s!"circle {r}"
  | .rect w h => s!"rect {w}x{h}"
  | .tri a b c => s!"tri {a + b + c}"

def safeDiv (a b : Nat) : Except String Nat :=
  if b == 0 then .error "division by zero" else .ok (a / b)

def main : IO Unit := do
  let arr := #[5, 3, 8, 1, 9, 2]
  IO.println s!"{arr} size {arr.size} sum {arr.foldl (· + ·) 0}"
  IO.println s!"{arr.qsort (· < ·)} {arr.map (· * 2)} {arr.filter (· % 2 == 0)}"
  let mut a2 := Array.mkEmpty 0
  for i in [0:20] do
    a2 := a2.push (i * i)
  IO.println s!"{a2} {a2[5]!} {a2.back!} {a2.contains 49}"
  IO.println s!"{(a2.set! 0 100)[0]!} {a2.reverse.toList.take 3} {a2.pop.size}"
  IO.println s!"{[1, 2, 3].map (· + 1)} {List.range 10} {[3, 1, 2].mergeSort}"
  IO.println s!"{[1,2,3].zip ["a", "b", "c"]} {[1,2,3,4].partition (· > 2)}"
  let p : Point := { x := 3, y := -4 }
  IO.println s!"{repr p} {p == { x := 3, y := -4 }} {p.x * p.y}"
  let t := [5, 2, 8, 1, 9, 3].foldl Tree.insert Tree.leaf
  IO.println s!"{t.toList}"
  IO.println (repr (Tree.leaf.insert 1))
  for s in [Shape.circle 2.5, .rect 3 4, .tri 100 100 100] do
    IO.println s.describe
  IO.println s!"{safeDiv 10 2 |>.toOption} {match safeDiv 1 0 with | .ok v => toString v | .error e => e}"
  let o : Option Nat := some 3
  IO.println s!"{o.map (· + 1)} {o.getD 0} {(none : Option Nat).getD 7}"
  IO.println s!"{(3, "x")} {(1, 2, 3).2.1}"
  let ba := ByteArray.mk #[1, 2, 3, 255]
  IO.println s!"{ba.toList} {ba.size} {(ba.push 7).data}"
