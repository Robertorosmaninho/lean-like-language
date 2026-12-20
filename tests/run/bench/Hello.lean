-- The fixed cost: loading (and for `lean --run`, elaborating) a program that does nothing.
def main : IO Unit := IO.println "hello"
