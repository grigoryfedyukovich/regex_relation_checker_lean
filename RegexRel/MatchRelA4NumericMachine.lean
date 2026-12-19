module

public import RegexRel.MatchRelA4PrettyFormatter

@[expose] public section
namespace RegexRel.MatchRelA4Numeric

open MatchJSON (Text)

structure Plan where
  digits : List Char
  trueBytes : Text
  falseBytes : Text
  reciprocal100 : Nat
  shift100 : Nat
  scale16 : Nat
  reciprocal16 : Nat
  shift16 : Nat

def radix : Nat := 2 ^ 64

/-- Registers of the four-limb multiply-high sequence. Narrow casts retain
    the low limb. -/
def mulHigh (x y : Nat) : Nat :=
  let xLo := x % radix
  let xHi := x / radix
  let yLo := y % radix
  let yHi := y / radix
  let carry := (xLo * yLo) / radix
  let middle := xLo * yHi + carry
  let other := xHi * yLo + middle % radix
  xHi * yHi + middle / radix + other / radix

def div100 (plan : Plan) (value : Nat) : Nat × Nat :=
  let quotient := value * plan.reciprocal100 / 2 ^ plan.shift100
  (quotient, value - quotient * 100)

def div16 (plan : Plan) (value : Nat) : Nat × Nat :=
  if value < plan.scale16 then (0, value)
  else
    let quotient := mulHigh value plan.reciprocal16 / 2 ^ plan.shift16
    (quotient, (value - quotient * plan.scale16) % radix)

def pair (plan : Plan) (n : Nat) : Text :=
  [plan.digits[2 * n]?.getD '0', plan.digits[2 * n + 1]?.getD '0']

def quad (plan : Plan) (n : Nat) : Text :=
  let (high, low) := div100 plan n
  pair plan high ++ pair plan low

def quadBlocks (plan : Plan) : Nat → Nat → Text
  | 0, _ => []
  | k + 1, n => quadBlocks plan k (n / 10000) ++ quad plan (n % 10000)

def finalDigits (plan : Plan) (n : Nat) (originalZero : Bool) : Text :=
  if n > 9 then
    let (leading, lastPair) := div100 plan n
    (if leading = 0 then [] else [Nat.digitChar (leading % 16)]) ++ pair plan lastPair
  else if n ≠ 0 || originalZero then [Nat.digitChar (n % 16)]
  else []

/-- The most significant chunk is unpadded. Each loop consumes four
    decimals from the current register and prepends their bytes to the suffix. -/
def variableDigits (plan : Plan) (n : Nat) (originalZero : Bool) : Text :=
  if _h : n > 999 then
    variableDigits plan (n / 10000) false ++ quad plan (n % 10000)
  else finalDigits plan n originalZero
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def u64Digits (plan : Plan) (n : Nat) : Text :=
  variableDigits plan n (n == 0)

def u128Digits (plan : Plan) (n : Nat) : Text :=
  if n = 0 then ['0']
  else
    let (q1, r1) := div16 plan n
    if q1 = 0 then variableDigits plan r1 false
    else
      let (q2, r2) := div16 plan q1
      if q2 = 0 then variableDigits plan r2 false ++ quadBlocks plan 4 r1
      else variableDigits plan (q2 % radix) false ++ quadBlocks plan 4 r2 ++ quadBlocks plan 4 r1

def boolBytes (plan : Plan) (upper : Bool) : Text :=
  if upper then plan.trueBytes else plan.falseBytes

inductive Leaf where
  | flag : Bool → Leaf
  | count : Nat → Leaf
  | timing : Nat → Leaf

def leafBytes (plan : Plan) : Leaf → Text
  | .flag b => boolBytes plan b
  | .count n => u64Digits plan n
  | .timing n => u128Digits plan n

def writeLeaf {Err Sink : Type} (plan : Plan) (writeAll : Sink → Text → Except Err Sink)
    (sink : Sink) (value : Leaf) : Except Err Sink :=
  writeAll sink (leafBytes plan value)

theorem write_leaf_once {Err Sink : Type} (plan : Plan) (writeAll : Sink → Text → Except Err Sink)
    (sink : Sink) (value : Leaf) :
    writeLeaf plan writeAll sink value = writeAll sink (leafBytes plan value) := rfl

end RegexRel.MatchRelA4Numeric
