module

public import RegexRel.MatchRelA4Wired
public import RegexRel.SliceBoundary

@[expose] public section
namespace RegexRel.MatchRelG3ReplayAudit

open RustNfaArena RustNfaStep
open RustNfaSubset (Canonical)
open RustNfaClosure (Worklist)
open RustIntervals (partitionPoint)
open RustPublicParsedMatch (sourceWord)
open MatchRelA1Lookup (lookupImage)

/-- The positive guard makes the modeled predecessor subtraction exact
on the pinned target width and its subsequent indexed access in bounds. -/
theorem guarded_word_predecessor (xs : List Interval) (c : Scalar)
    (width : xs.length < 2^64) (positive : 0 < partitionPoint xs c.val) :
    let insertion := partitionPoint xs c.val
    (insertion.toUInt64 - 1).toNat = insertion - 1 ∧ insertion - 1 < xs.length := by
  have cast := (MatchRelA2Lookup.lookup_width64 width c).1
  have le : (1 : UInt64) ≤ (partitionPoint xs c.val).toUInt64 := by
    rw [UInt64.le_iff_toNat_le, cast]
    exact positive
  have insertionInBounds := RustIntervals.partitionPoint_le xs c.val
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_sub_of_le _ _ le, cast]
  rfl

/-- The first conjunct in the pinned edge test is evaluated before any
access to the target bitmap. A nonmatching label skips that access. -/
theorem misses_skip_target_read (slots : Nat) (c : Scalar) (edge : Transition)
    (pending : Worklist) (miss : labelMatches c edge = false) :
    MatchRelA4.evalRow lookupImage slots c [edge] pending = some pending := by
  rw [MatchRelA4.evalRow_eq]
  simp [collectRow, miss]

/-- The debug-only final check in the source is discharged for every
terminal subset reached by independent replay, including empty input. -/
theorem replay_final_debug_check {resources : Resources} {graph : Nfa} {slots : Nat}
    (wf : NfaWF resources graph) (room : graph.states.length ≤ slots)
    (s : String) {o : MatchRelA4.Observation} {answer : Bool}
    (ran : MatchRelA4.replayImage lookupImage graph slots (sourceWord s) = some o)
    (terminal : o.exit = .tested answer) (debug : Bool) :
    ∃ subset, runWord graph slots (sourceWord s) = some subset ∧
      Canonical graph.states.length subset ∧
      SliceBoundary.accept (true, true) debug graph subset = some answer := by
  obtain ⟨other, cert, _⟩ := MatchRelA4.model_validator_refines wf room s
  have equal : other = o := Option.some.inj (cert.1.symm.trans ran)
  subst other
  obtain ⟨start, began, reason⟩ := cert.2.2.1
  have finalTest := reason.2.2
  rw [terminal] at finalTest
  obtain ⟨subset, wordRun, valid, _⟩ := run_word_contract wf slots room (sourceWord s)
  have wordFold : runFrom graph slots (sourceWord s) start = some subset := by
    simpa only [runWord, began, Option.bind_some] using wordRun
  have gaveAnswer := finalTest.2.2
  rw [wordFold, Option.bind_some] at gaveAnswer
  exact ⟨subset, wordRun, valid, (SliceBoundary.accept_eq valid debug).trans gaveAnswer⟩

end RegexRel.MatchRelG3ReplayAudit
