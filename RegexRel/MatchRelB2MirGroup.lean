module

public import RegexRel.MatchRelB2MirAnchorWalk

@[expose] public section
namespace RegexRel.MatchRelB2MirGroup

open ParserSites
open MatchCLI (Rejection place showChar)
open RustParserStream (Entry bump peek currentOffset sourceSpan)
open RustParserRecursive (Parsed nextChar)
open RustAstAdapter (Span)

structure EndPlan where
  closer : Char
  missing : String
  wrong : String

def standard : EndPlan := ⟨')', "unterminated group", "expected ')', found "⟩

/-- The checked MIR does a second bump after the inner parse; on success it
    moves the inner kind and constructs a new span. The semantic raw span is
    retained solely for comparison with ParserSites' structural diagnostics. -/
def EndPlan.run (p : EndPlan) (input : String) (start : Nat) (inner : Parsed) : Result Parsed :=
  let raw := RustParserLeaves.Failure.mk .unmatchedGroup (sourceSpan input start inner.next)
  match bump input inner.next with
  | (none, _) =>
    .error ⟨raw, .invalid ⟨place ⟨currentOffset input start, input.utf8ByteSize⟩, p.missing, .general⟩⟩
  | (some close, cursor) =>
    if close.character = p.closer then
      .ok ⟨inner.expr.withSpan ⟨currentOffset input start, close.offset + 1⟩, cursor⟩
    else
      .error ⟨raw, .invalid ⟨place ⟨close.offset, close.offset + close.character.utf8Size⟩,
        p.wrong ++ showChar close.character, .general⟩⟩

theorem close_exact (input : String) (start : Nat) (inner : Parsed) :
    standard.run input start inner = groupEnd input start inner := by
  unfold EndPlan.run groupEnd
  cases read : peek input inner.next with
  | none =>
    have length := (RustParserStream.bump_refuses_end input input.toList.length (Nat.le_refl _)).2
    simp [bump, read, nextChar, sourceSpan, length, standard]
  | some close =>
    have info := RustParserStream.bump_success input inner.next close read
    rw [info.1]
    rw [nextChar, read]
    by_cases closer : close.character = ')'
    · have one : ')'.utf8Size = 1 := by decide
      simp [standard, closer, sourceSpan, info.2.2.2.1, one]
    · simp [standard, closer, sourceSpan, ← info.2.2.1, info.2.2.2.1]

theorem close_additions_fit (input : String) (cursor : Nat) (close : Entry)
    (read : peek input cursor = some close) (width : input.utf8ByteSize < 2^64) :
    close.offset + close.character.utf8Size < 2^64 ∧ close.offset + 1 < 2^64 := by
  have run := RustParserStream.bump_success input cursor close read
  have total := (RustParserStream.offset_bounded input (cursor + 1)).trans_lt width
  rw [run.2.2.2.1] at total
  have positive := close.character.utf8Size_pos
  exact ⟨total, by omega⟩


end RegexRel.MatchRelB2MirGroup
