-- Strings and characters: UTF-8, positions, splitting, formatting.
def main : IO Unit := do
  let s := "Hello, wörld! ∀ x, x = x"
  IO.println s
  IO.println s!"length {s.length}, bytes {s.utf8ByteSize}"
  IO.println (s.toUpper)
  IO.println (s.toLower)
  IO.println (String.join ["a", "b", "c"])
  IO.println (", ".intercalate ["one", "two", "three"])
  IO.println (s.splitOn ", ")
  IO.println ("  padded  ".trimAscii.copy)
  IO.println ("abc".push 'd')
  IO.println ("abc" ++ "def")
  IO.println (String.ofList ['x', 'y', 'z'])
  IO.println (String.ofList "hello".toList.reverse)
  IO.println (toString 'a' ++ toString 'λ')
  IO.println s!"{decide ("abc" < "abd")} {"abc" == "abc"} {decide ("b" < "abc")} {(compare "a" "b").isLE}"
  IO.println s!"{"12345".toNat!} {"-42".toInt!} {"x".toNat?}"
  IO.println s!"{"hello world".replace "o" "0"}"
  IO.println s!"{"a,b,,c".splitOn ","}"
  IO.println s!"{"mississippi".startsWith "miss"} {"mississippi".endsWith "pi"}"
  IO.println s!"{String.Pos.Raw.get "αβγ" ⟨2⟩} {("αβγ".drop 1)} {"αβγ".front} {"αβγ".back}"
  IO.println s!"{repr "quote\"d\n"}"
  IO.println s!"{(65 : Nat).toDigits 2} {Nat.toDigits 16 255}"
  IO.println s!"{"".pushn 'z' 3} {"abcdef".take 3} {"abc".any (· == 'b')} {"a b  c".splitOn " "}"
  IO.println s!"{"hello".capitalize} {"a-b-c".splitOn "-"} {"abc".all Char.isAlpha} {"a1".all Char.isAlpha}"
