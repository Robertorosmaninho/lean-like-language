-- An uncaught exception: the message on stderr, exit code 1.
def main : IO Unit := do
  IO.println "before"
  throw (IO.userError "boom")
