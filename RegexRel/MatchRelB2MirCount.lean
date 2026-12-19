module

public import RegexRel.MatchRelB2MirWire

@[expose] public section
namespace RegexRel.MatchRelB2MirCount

open ParserSites
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRepeat (Bounds)
open RustParserStream (sourceSpan currentOffset)
open RustParserRecursive (nextChar)

structure CountPlan where
  initialValue : Nat
  factor : Nat
  comma : Char

def standard : CountPlan := ⟨0, 10, ','⟩

/-- Both arithmetic calls check the target width, in multiply-then-add order. -/
def CountPlan.checked (q : CountPlan) (wordMax acc digit : Nat) : Option Nat :=
  let multiplied := acc * q.factor
  if multiplied ≤ wordMax then
    let total := multiplied + digit
    if total ≤ wordMax then some total else none
  else none

/-- The first nondecimal scalar stays at the cursor. An overflowing decimal
    digit is observed but does not commit a cursor increment. -/
def CountPlan.scan (q : CountPlan) (wordMax : Nat) : Nat → Nat → List Char → Except Nat (Nat × Nat)
  | i, a, [] => .ok (i, a)
  | i, a, c :: tail =>
    match RustParserNumber.digit c with
    | none => .ok (i, a)
    | some d =>
      match q.checked wordMax a d with
      | none => .error i
      | some updated => q.scan wordMax (i + 1) updated tail

def CountPlan.number (q : CountPlan) (p : Policy) (input : String) (i : Nat) : Result (Option Nat × Nat) :=
  match q.scan p.wordMax i q.initialValue (input.toList.drop i) with
  | .error j => .error (bad .countOverflow (sourceSpan input i (j + 1))
      "repetition bound overflows the representable range" .overflow)
  | .ok (j, value) => .ok (if j = i then none else some value, j)

/-- Test lower/upper order before the relevant policy cap comparison. -/
def enforced (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) : Result Bounds :=
  let pass := Except.ok (ε := Fault) (Bounds.mk lo hi (j + 1) true)
  let rejected := Except.error (α := Bounds) (decline .repeatLimit span (MatchCLI.limitText p.maxRepeat lo hi))
  match hi with
  | none => if p.maxRepeat < lo then rejected else pass
  | some n => if n < lo then .error (bad .reversedCount span "repetition upper bound is smaller than lower bound")
    else if p.maxRepeat < n then rejected else pass

def closeBrace (p : Policy) (input : String) (i j lo : Nat) (hi : Option Nat) : Result Bounds :=
  if nextChar input j = some '}' then enforced p (sourceSpan input i (j + 1)) j lo hi
  else .error (delim input i j true)

def CountPlan.braces (q : CountPlan) (p : Policy) (input : String) (i : Nat) : Result Bounds := do
  let (min, j) ← q.number p input (i + 1)
  let some lo := min | throw (bad .malformedCount (sourceSpan input i j)
    "expected a decimal lower bound after '{'" .lower)
  if nextChar input j = some '}' then closeBrace p input i j lo (some lo)
  else if nextChar input j = some q.comma then do
    let (hi, stop) ← q.number p input (j + 1)
    closeBrace p input i stop lo hi
  else throw (delim input i j false)

theorem checked_exact (m a digit : Nat) : standard.checked m a digit = RustParserNumber.checkedStep m a digit := rfl

theorem enforced_exact (p : Policy) (span : Span) (j lo : Nat) (hi : Option Nat) :
    enforced p span j lo hi = bounds p span j lo hi := rfl

theorem brace_close_span (input : String) (i j : Nat) (e : RustParserStream.Entry)
    (read : RustParserStream.peek input j = some e) (closing : e.character = '}') :
    currentOffset input i ≤ e.offset →
      (⟨currentOffset input i, e.offset + 1⟩ : Span) = sourceSpan input i (j + 1) := by
  intro _
  have endpoint := (RustParserStream.bump_success input j e read).2.2.2.1
  rw [closing] at endpoint
  unfold sourceSpan
  exact congrArg (Span.mk (currentOffset input i)) endpoint.symm


end RegexRel.MatchRelB2MirCount
