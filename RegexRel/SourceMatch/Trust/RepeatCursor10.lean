module

public import RegexRel.SourceMatch.Trust.RepeatGuard10
public import RegexRel.MatchRelG3CliEndpointCaptured

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatCursor10

open MatchRelG3CliEndpoint (wordMax)
open ParserSites (Result bad decline)
open RegexSourceLanguage (Policy)
open RepeatGuard10 (Graph Outcome Program)
open RustAstAdapter (Span)
open RustParserRepeat (Bounds)
open RustParserStream (Entry peek currentOffset sourceSpan)

/-- The native success tuple ends in a UTF-8 byte offset. -/
abbrev ByteBounds := Nat × Option Nat × Nat

def toByte (input : String) (b : Bounds) : ByteBounds :=
  (b.lo, b.hi, currentOffset input b.next)

def checkedEnd (closeByte : Nat) : Option Nat :=
  if closeByte + 1 ≤ wordMax then some (closeByte + 1) else none

def terminal (outcome : Outcome) (p : Policy) (startByte stopByte lo : Nat)
    (hi : Option Nat) : Result ByteBounds :=
  let span : Span := ⟨startByte, stopByte⟩
  match outcome with
  | .success => .ok (lo, hi, stopByte)
  | .reversed => .error (bad .reversedCount span "repetition upper bound is smaller than lower bound")
  | .upperLimit => .error (decline .repeatLimit span (MatchCLI.limitText p.maxRepeat lo hi))
  | .lowerLimit => .error (decline .repeatLimit span (MatchCLI.limitText p.maxRepeat lo none))

/-- Execute the checked `_49 + 1` in the terminal selected from bb49.
The error tails use that same byte endpoint in their diagnostics. -/
def execute (g : Graph) (p : Policy) (startByte closeByte lo : Nat) (hi : Option Nat) :
    Option (Result ByteBounds) := do
  let outcome ← g.walk p.maxRepeat lo hi 4 49
  let stopByte ← checkedEnd closeByte
  return terminal outcome p startByte stopByte lo hi

theorem execute_overflow (g : Graph) (p : Policy) (startByte closeByte lo : Nat)
    (hi : Option Nat) (overflow : wordMax < closeByte + 1) :
    execute g p startByte closeByte lo hi = none := by
  unfold execute
  cases g.walk p.maxRepeat lo hi 4 49 <;>
    simp [checkedEnd, Nat.not_le_of_gt overflow]

theorem closing_endpoint (input : String) (j : Nat) (e : Entry)
    (read : peek input j = some e) (closing : e.character = '}') :
    currentOffset input (j + 1) = e.offset + 1 := by
  have endpoint := (RustParserStream.bump_success input j e read).2.2.2.1
  rw [closing] at endpoint
  exact endpoint

theorem checkedEnd_eq (input : String) (j : Nat) (e : Entry)
    (fits : input.utf8ByteSize ≤ wordMax)
    (read : peek input j = some e) (closing : e.character = '}') :
    checkedEnd e.offset = some (currentOffset input (j + 1)) := by
  have endpoint := closing_endpoint input j e read closing
  have inRange : e.offset + 1 ≤ wordMax :=
    endpoint ▸ (RustParserStream.offset_bounded input (j + 1)).trans fits
  simp [checkedEnd, inRange, endpoint]

/-- Encode the parser site's scalar successor as a native byte endpoint.
The result map preserves the faults, including their byte spans. -/
theorem execute_eq_enforce (g : Graph) (p : Policy) (input : String) (i j lo : Nat)
    (hi : Option Nat) (e : Entry) (fits : input.utf8ByteSize ≤ wordMax)
    (read : peek input j = some e) (closing : e.character = '}') :
    execute g p (currentOffset input i) e.offset lo hi =
      (g.enforce p (sourceSpan input i (j + 1)) j lo hi).map (Except.map (toByte input)) := by
  unfold execute RepeatGuard10.Graph.enforce
  rw [checkedEnd_eq input j e fits read closing]
  cases reached : g.walk p.maxRepeat lo hi 4 49 with
  | none => rfl
  | some outcome => cases outcome <;> rfl

/-- At a closing brace, the admitted graph's native return agrees with the
parser site after converting successful scalar cursors to byte offsets. -/
theorem execute_eq_close {rows : List String} (cert : Program rows) (p : Policy)
    (input : String) (i j lo : Nat) (hi : Option Nat) (e : Entry)
    (fits : input.utf8ByteSize ≤ wordMax)
    (read : peek input j = some e) (closing : e.character = '}') :
    execute cert.graph p (currentOffset input i) e.offset lo hi =
      some ((ParserSites.close p input i j lo hi).map (toByte input)) := by
  rw [execute_eq_enforce cert.graph p input i j lo hi e fits read closing]
  change (cert.enforce p (sourceSpan input i (j + 1)) j lo hi).map (Except.map (toByte input)) = _
  rw [cert.enforce_eq, MatchRelB2MirCount.enforced_exact]
  simp [ParserSites.close, read, closing]

end RegexRel.SourceMatch.Trust.RepeatCursor10
