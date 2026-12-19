module

public import RegexRel.MatchReport

@[expose] public section
namespace RegexRel.MatchRelA4ReportLeaves

open MatchReport (Evidence)

inductive WitnessValue where
  | text (value : String)
  | borrowed (value : String)
  | str (value : String)
  | chars (value : List Char)
  | count (value : Nat)

structure WitnessCalls where
  deref : String → String
  chars : String → List Char
  count : List Char → Nat
  intoString : String → String

def standardWitnessCalls : WitnessCalls :=
  ⟨id, String.toList, List.length, id⟩

inductive WitnessBlock where
  | deref (borrowedReg sourceReg destReg argReg next : Nat)
  | chars (dest source next : Nat)
  | count (dest source next : Nat)
  | intoString (dest source next : Nat)
  | ret (value relation count : Nat)

def Regs (α : Type) := List (Nat × α)

def Regs.get {α : Type} (regs : Regs α) (slot : Nat) : Option α := List.lookup slot regs

def evalWitness (body : List WitnessBlock) (calls : WitnessCalls) :
    Nat → Nat → Regs WitnessValue → Option Evidence
  | 0, _, _ => none
  | fuel + 1, pc, regs => do
    match ← body[pc]? with
    | .deref ref source dest arg next =>
      let .text value ← regs.get source | none
      let borrowed := (ref, .borrowed value) :: regs
      let .borrowed text ← List.lookup arg borrowed | none
      evalWitness body calls fuel next ((dest, .str (calls.deref text)) :: borrowed)
    | .chars dest source next =>
      let .str text ← regs.get source | none
      evalWitness body calls fuel next ((dest, .chars (calls.chars text)) :: regs)
    | .count dest source next =>
      let .chars chars ← regs.get source | none
      evalWitness body calls fuel next ((dest, .count (calls.count chars)) :: regs)
    | .intoString dest source next =>
      let .text relation ← regs.get source | none
      evalWitness body calls fuel next ((dest, .text (calls.intoString relation)) :: regs)
    | .ret value relation count =>
      let .text value ← regs.get value | none
      let .text relation ← regs.get relation | none
      let .count count ← regs.get count | none
      some ⟨value, relation, count⟩

def runWitness (body : List WitnessBlock) (calls : WitnessCalls) (value relation : String) :
    Option Evidence :=
  evalWitness body calls body.length 0 [(1, .text value), (2, .text relation)]

inductive TimingRead where
  | field (index : Nat)
  | checkedResult (register : Nat)

inductive TimingBlock where
  | add (dest left right firstDest : Nat) (first : TimingRead) (secondDest : Nat)
      (second : TimingRead) (next : Nat)
  | ret (field result : Nat)

def loadTiming (fields : List Nat) (values checked : Regs Nat) :
    (Nat × TimingRead) → Option (Regs Nat)
  | (dest, read) => do
    let value ← match read with
      | .field index => fields[index]?
      | .checkedResult register => checked.get register
    some ((dest, value) :: values)

/-- This evaluates a checked add and its immediately following MIR assertion.
    A failed assertion terminates before a tuple result can be read or the
    total field written. -/
def evalTiming (body : List TimingBlock) (fields : List Nat) :
    Nat → Nat → Regs Nat → Regs Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, pc, values, checked => do
    match ← body[pc]? with
    | .add dest left right firstDest first secondDest second next =>
      let values ← loadTiming fields values checked (firstDest, first)
      let values ← loadTiming fields values checked (secondDest, second)
      let x ← values.get left
      let y ← values.get right
      if x + y < 2 ^ 128 then
        evalTiming body fields fuel next values ((dest, x + y) :: checked)
      else none
    | .ret field result =>
      let value ← checked.get result
      if field < fields.length then some (fields.set field value) else none

def runTiming (body : List TimingBlock) (fields : List Nat) : Option (List Nat) :=
  evalTiming body fields body.length 0 [] []

/-- A failing checked addition cannot reach its successor, even if that
    successor would store a valid value. -/
theorem eval_timing_stops_on_overflow
    {body : List TimingBlock} {fields : List Nat} {fuel pc dest left right firstDest secondDest next : Nat}
    {first second : TimingRead} {values checked afterFirst afterSecond : Regs Nat} {x y : Nat}
    (block : body[pc]? = some (.add dest left right firstDest first secondDest second next))
    (readFirst : loadTiming fields values checked (firstDest, first) = some afterFirst)
    (readSecond : loadTiming fields afterFirst checked (secondDest, second) = some afterSecond)
    (lhs : afterSecond.get left = some x) (rhs : afterSecond.get right = some y)
    (overflow : 2^128 ≤ x + y) :
    evalTiming body fields (fuel + 1) pc values checked = none := by
  simp at overflow
  simp [evalTiming, block, readFirst, readSecond, lhs, rhs, Nat.not_lt.mpr overflow]

end RegexRel.MatchRelA4ReportLeaves
