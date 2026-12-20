module
public import RegexRel.SourceMatch.BrzoReceipt
public import RegexRel.SourceMatch.PublicCases
public import RegexRel.MatchRelM3Coverage

/-! "a" against "ba". The second timestamp is live for reporting only. -/
@[expose] public section
namespace RegexRel.SourceMatch.Brzo.Controls
open MatchRelG3Measured (Hashes)
open MatchRelM3Coverage (policy literal)
open Public.Cases (tape)

def request (cap : Nat) : MatchCLI.Request := ⟨policy .ascii,"a","ba",cap,1⟩

def call (h : Hashes) (cap tie : Nat) :=
  run h (tape tie) (MatchRelM3Coverage.literal .ascii) "ba" (request cap)

theorem width : (RustPublicParsedMatch.sourceWord "ba").length < 2^64 := by decide +kernel

theorem refused (h : Hashes) :
    call h 1 1 = some ⟨.limit, none, none, 1, 1, 1, 0⟩ := by
  rw [call,result _ _ _ _ _ width]
  cbv

theorem dead_at_boundary (h : Hashes) :
    call h 2 1 = some ⟨.exhausted, none, none, 2, 1, 1, 0⟩ := by
  rw [call,result _ _ _ _ _ width]
  cbv

theorem dead_before_boundary (h : Hashes) :
    call h 2 2 = some ⟨.exhausted, none, none, 2, 1, 0, 0⟩ := by
  rw [call,result _ _ _ _ _ width]
  cbv

theorem first_boundary (h : Hashes) :
    call h 2 0 = some ⟨.timeout, none, none, 1, 0, 3, 0⟩ := by
  rw [call,result _ _ _ _ _ width]
  decide +kernel

theorem second_poll_mutant (h : Hashes) :
    MatchSource.clock (tape 1) 1 ≥ (request 2).deadline ∧
    (call h 2 1).map MatchReport.RawResult.code ≠ some .timeout ∧
    (call h 2 1).map MatchReport.RawResult.code = (call h 2 2).map MatchReport.RawResult.code := by
  rw [dead_at_boundary,dead_before_boundary]
  decide +kernel

end RegexRel.SourceMatch.Brzo.Controls
