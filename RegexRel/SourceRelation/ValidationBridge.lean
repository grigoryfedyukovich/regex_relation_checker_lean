module

public import RegexRel.SourceRelation.Validation

@[expose] public section
namespace RegexRel.SourceRelation.Validation

open RustSearchMachine (Query Side ProductQuery)
open RustNfaArena (Nfa)
open RustSearchWitness (decode)
open MatchRelA4 (Observation)
open MatchRelA4Linked (methods)
open SourceMatch.Validator (run exact_trace)

/-- The same linked Nfa::matches worker previously checked for unary matching
provides the unbounded replay bit used by the relation validator. -/
theorem pinned_matches_replay (nfa : Nfa) (profile : Side nfa) (text : String) :
    ∃ obs : Observation, run methods nfa profile.capacity text = some obs ∧
      RustNfaStep.«matches» nfa profile.capacity (decode text) = some obs.exit.bit := by
  obtain ⟨obs, ⟨executed, _, accepted, _, _⟩, _⟩ :=
    exact_trace profile.wellFormed profile.reserved methods
      (MatchRelC3Timed.linked_calls_agree nfa profile.capacity) text
  obtain ⟨bit, replayed, meaning⟩ :=
    RustNfaStep.matches_correct profile.wellFormed profile.capacity profile.reserved (decode text)
  have agrees : bit = obs.exit.bit := by
    apply Bool.eq_iff_iff.mpr
    exact meaning.trans accepted.symm
  exact ⟨obs, executed, agrees ▸ replayed⟩

theorem pinned_binary_validator_replay (kind : ProductQuery) (left right : Nfa)
    (first : Side left) (second : Side right) (text : String) :
    ∃ l r : Observation, run methods left first.capacity text = some l ∧
      run methods right second.capacity text = some r ∧
      RustNfaBackend.replayTag (Query.product kind left right) (first, second) (decode text) =
        RustNfaBackend.binaryTag kind l.exit.bit r.exit.bit := by
  obtain ⟨l, ranLeft, replayedLeft⟩ := pinned_matches_replay left first text
  obtain ⟨r, ranRight, replayedRight⟩ := pinned_matches_replay right second text
  exact ⟨l, r, ranLeft, ranRight, by simp [RustNfaBackend.replayTag, replayedLeft, replayedRight]⟩

theorem pinned_empty_validator_replay (nfa : Nfa) (side : Side nfa) (text : String) :
    ∃ obs : Observation, run methods nfa side.capacity text = some obs ∧
      RustNfaBackend.replayTag (Query.single nfa) side (decode text) =
        if obs.exit.bit then some .accepted else none := by
  obtain ⟨obs, ran, replayed⟩ := pinned_matches_replay nfa side text
  exact ⟨obs, ran, by simp [RustNfaBackend.replayTag, replayed]⟩

end RegexRel.SourceRelation.Validation
