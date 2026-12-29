-- IO: references, exceptions, try/catch/finally, StateT/ExceptT, loops, exit codes.
def risky (n : Nat) : IO Nat := do
  if n > 3 then throw (IO.userError s!"too big: {n}")
  return n * 10

def counter : StateT Nat IO Unit := do
  for _ in [0:5] do
    modify (· + 2)
  let s ← get
  IO.println s!"state {s}"

def checked (n : Nat) : ExceptT String Id Nat :=
  if n % 2 == 0 then pure (n / 2) else throw s!"odd {n}"

def main (args : List String) : IO UInt32 := do
  IO.println s!"args {args}"
  let r ← IO.mkRef 0
  for i in [1:11] do
    r.modify (· + i)
  IO.println s!"ref {← r.get}"
  for n in [1, 5] do
    try
      let v ← risky n
      IO.println s!"ok {v}"
    catch e =>
      IO.println s!"caught: {e}"
    finally
      IO.println "finally"
  let ((), s) ← counter.run 10
  IO.println s!"final {s}"
  IO.println s!"{(checked 10).run} {(checked 7).run}"
  let mut i := 0
  while i < 1000000 do
    i := i + 1
  IO.println s!"loop {i}"
  IO.eprintln "to stderr"
  let stdout ← IO.getStdout
  stdout.putStrLn "via handle"
  stdout.flush
  return 3
