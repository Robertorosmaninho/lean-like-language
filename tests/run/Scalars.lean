-- Fixed-width integers, floats, characters, hashing.
def main : IO Unit := do
  IO.println s!"{(255 : UInt8) + 1} {(0 : UInt8) - 1} {(200 : UInt8) * 2} {(7 : UInt8) / 0} {(7 : UInt8) % 0}"
  IO.println s!"{(65535 : UInt16) + 1} {(1 : UInt32) <<< 31} {(1 : UInt32) <<< 33} {(0xFFFFFFFF : UInt32) >>> 4}"
  IO.println s!"{(2^64 - 1 : UInt64)} {(2^63 : UInt64) * 2} {(12345678901234 : UInt64) / 1000} {UInt64.ofNat (2^70 + 5)}"
  IO.println s!"{(-5 : Int8)} {(-128 : Int8) - 1} {(-7 : Int32) / 2} {(-7 : Int32) % 2} {(-1 : Int64) >>> 1}"
  IO.println s!"{(100 : Int16).toInt8} {(-1 : Int8).toInt64} {(300 : UInt16).toUInt8} {(5 : UInt8).toUInt64}"
  IO.println s!"{(3.5 : Float) * 2} {Float.sqrt 2} {(1.0 : Float) / 3} {Float.ofNat 10 |>.log}"
  IO.println s!"{(2.5 : Float).floor} {(2.5 : Float).ceil} {(2.5 : Float).round} {(1e100 : Float)} {(1e-5 : Float)}"
  IO.println s!"{(3.7 : Float).toUInt64} {(-3.7 : Float).toUInt8} {(0.0/0.0 : Float)} {(1.0/0.0 : Float)}"
  IO.println s!"{'a'.toNat} {Char.ofNat 955} {'Z'.isUpper} {'5'.isDigit} {'x'.toUpper}"
  IO.println s!"{hash "hello"} {hash (42 : Nat)} {mixHash 1 2} {hash "a longer string than eight bytes"}"
  IO.println s!"{(10 : USize) - 11 == USize.ofNat (2^64 - 1)} {(17 : USize) % 5}"
