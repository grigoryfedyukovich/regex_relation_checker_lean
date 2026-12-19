module

public import RegexRel.MatchRelB2MirEscapeRefine

@[expose] public section
namespace RegexRel.MatchRelB2MirClass

open ParserSites
open RegexSourceLanguage (Policy ClassItem ClassToken)
open RustParserClass (ClassWalk token)
open RustParserStream (peek peekN sourceSpan)

structure ClassPlan where
  negation : Char
  rangeMark : Char

def standard : ClassPlan := ⟨'^', '-'⟩

def ClassPlan.isNegated (q : ClassPlan) (input : String) (start : Nat) : Bool :=
  (peek input (start + 1)).map RustParserStream.Entry.character == some q.negation

def ClassPlan.rangeLook (q : ClassPlan) (input : String) (cursor : Nat) : Bool :=
  match peek input cursor, peekN input cursor 1 with
  | some first, some second => first.character == q.rangeMark && second.character != ']'
  | _, _ => false

def ClassPlan.item (q : ClassPlan) (input : String) (cursor : Nat) : Option (ClassItem × Nat) := do
  let (first, after) ← token input cursor
  if q.rangeLook input after then
    let (last, finished) ← token input (after + 1)
    pure (.range first last, finished)
  else pure (.unit first, after)

/-- The class-atom parser and item diagnostics are the lower adapter. The loop
    keeps the exact class entries, termination cursor and first error. -/
def ClassPlan.walk (q : ClassPlan) (policy : Policy) (input : String) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0, _, i => .error (bad .unterminatedClass (sourceSpan input start i) "unterminated character class")
  | fuel + 1, seen, i =>
    match peek input i with
    | none => .error (bad .unterminatedClass (sourceSpan input start i) "unterminated character class")
    | some c =>
      if seen && c.character == ']' then .ok ⟨[], i + 1⟩
      else
        match q.item input i with
        | none => .error (incomplete policy input (!seen) i)
        | some (item, next) =>
          match itemAt policy input (!seen) i next item with
          | .error hit => .error ⟨⟨hit.why, sourceSpan input i next⟩, hit.output⟩
          | .ok cls => (q.walk policy input start fuel true next).map
              (fun tail => ⟨(item, cls) :: tail.entries, tail.stop⟩)

def ClassPlan.entries (q : ClassPlan) (policy : Policy) (input : String) (start : Nat) : Result (Bool × ClassWalk) := do
  let negated := q.isNegated input start
  let first := start + (if negated then 2 else 1)
  let scan ← q.walk policy input start (input.toList.length + 1) false first
  pure (negated, scan)

abbrev Normalize := Policy → Bool → List (ClassItem × CharClass) → List Interval

def ClassPlan.bracket (q : ClassPlan) (normalize : Normalize) (policy : Policy) (input : String)
    (start : Nat) : Result (List Interval × Nat) := do
  let (negated, scan) ← q.entries policy input start
  pure (normalize policy negated scan.entries, scan.stop)

theorem class_call_boundary (q : ClassPlan) (normalize : Normalize) (policy : Policy) (input : String) (start : Nat)
    (negated : Bool) (scan : ClassWalk) (success : q.entries policy input start = .ok (negated, scan)) :
    q.bracket normalize policy input start = .ok (normalize policy negated scan.entries, scan.stop) := by
  rw [ClassPlan.bracket, success]
  rfl


end RegexRel.MatchRelB2MirClass
