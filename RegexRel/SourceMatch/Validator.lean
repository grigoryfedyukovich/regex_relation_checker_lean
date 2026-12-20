module

public import RegexRel.SourceMatch.ValidatorMachine
public import RegexRel.MatchRelC3TimedRefinement

@[expose] public section
namespace RegexRel.SourceMatch.Validator

open RustPublicParsedMatch (sourceWord)
open RustParserStream (currentOffset)
open RustNfaArena (Nfa NfaWF Resources interpret)
open MatchRelA4 (Observation Exit Reason)
open MatchRelA4Matches (Methods pinnedMatches execute resultOf)
open MatchRelC3Timed (CallsAgree)

/-- Exactly one extra call of Iterator::next is made on the final test
path. Even an empty subset on the last scalar skips the EOF call. -/
def polls (o : Observation) : Nat :=
  match o.exit with
  | .emptied => o.visits
  | .tested _ => o.visits + 1

/-- Record of byte progress, successful reads and possible end poll.
The bytes following the last observed character stay unconsumed. -/
structure Observed (s : String) (o : Observation) : Prop where
  scalarBound : o.visits ≤ s.length
  byteBound : currentOffset s o.visits ≤ s.utf8ByteSize
  boundary : (⟨currentOffset s o.visits⟩ : String.Pos.Raw).IsValid s
  suffix : s.toByteArray.extract (currentOffset s o.visits) s.toByteArray.size =
    (s.toList.drop o.visits).utf8Encode
  split : MatchSubjectIdentity.encode ((sourceWord s).take o.visits) ++
    MatchSubjectIdentity.encode ((sourceWord s).drop o.visits) = RustUtf8Order.bytes s
  readCount : (record s 0 (sourceWord s) o).calls.length = polls o
  reads : Subject.poll s.toByteArray (polls o) 0 =
    some ((record s 0 (sourceWord s) o).calls, (record s 0 (sourceWord s) o).stop)

theorem reason_observed {g slots ids o} {s : String}
    (reason : Reason g slots (sourceWord s) ids o) : Observed s o := by
  obtain ⟨bound, _, last⟩ := reason
  have scalar := bound.trans_eq (MatchSubjectIdentity.source_length s)
  refine ⟨scalar, RustParserStream.offset_bounded _ _, RustParserStream.offset_boundary _ _,
    Subject.extract_suffix _ _, MatchSubjectIdentity.split_at_cursor _ _, ?_, ?_⟩
  · cases h : o.exit <;> simp [record, terminal, polls, h, Nat.min_eq_left bound]
  · cases h : o.exit with
    | emptied =>
      simpa [polls, record, h, terminal] using Subject.poll_prefix s o.visits scalar
    | tested b =>
      rw [h] at last
      have all : o.visits = s.length := last.1.trans (MatchSubjectIdentity.source_length s)
      have endOffset : currentOffset s s.length = s.utf8ByteSize := by
        rw [RustParserStream.current_offset_exact, List.take_of_length_le (String.length_toList (s := s)).le,
          RustParserStream.byte_width_exact, String.ofList_toList]
      simpa only [polls, record, h, terminal, Nat.zero_add, all, endOffset,
        List.take_of_length_le (MatchSubjectIdentity.source_length s).le] using
        Subject.poll_exhausted s

theorem run_validate {rs : Resources} {g : Nfa} {slots : Nat} (wf : NfaWF rs g)
    (room : g.states.length ≤ slots) (m : Methods) (agree : CallsAgree m g slots)
    (s : String) :
    run m g slots s = MatchRelA4.validate g slots (sourceWord s) := by
  rw [run_from_mir, MatchRelA4Matches.execute_matches_canonical wf room m agree.start
    agree.advance agree.accept, MatchRelA4.replayImage_eq]
  cases MatchRelA4.validate g slots (sourceWord s) with
  | none => rfl
  | some o => exact MatchRelA4Matches.result_observes o

/-- Source validation consumes exactly the prefix ending at the first
empty successor or reaches the final acceptance test. The result denotes
the language of the well-formed graph on the original UTF-8 subject. -/
theorem exact_trace {rs : Resources} {g : Nfa} {slots : Nat} (wf : NfaWF rs g)
    (room : g.states.length ≤ slots) (m : Methods) (agree : CallsAgree m g slots)
    (s : String) :
    ∃! o : Observation,
      run m g slots s = some o ∧
      execute pinnedMatches m g slots (sourceWord s) = some (resultOf 0 o) ∧
      (o.exit.bit = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) ∧
      (∃ initial, m.start g slots = some initial ∧ Reason g slots (sourceWord s) initial o) ∧
      Observed s o := by
  obtain ⟨o, ⟨validated, meaning, initial, start, reason⟩, _⟩ :=
    MatchRelA4.validator_refines_model wf room (sourceWord s)
  have ran := (run_validate wf room m agree s).trans validated
  refine ⟨o, ⟨ran, ?_, meaning, ⟨initial, agree.start.trans start, reason⟩, reason_observed reason⟩,
    fun _ h => Option.some.inj (h.1.symm.trans ran)⟩
  rw [(execution_record m g slots s).2, ran]
  rfl

end RegexRel.SourceMatch.Validator
