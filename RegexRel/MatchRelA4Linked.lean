module

public import RegexRel.MatchRelA4MatchesRefinement
public import RegexRel.MatchRelA4NfaBoundaryRefinement
public import RegexRel.MatchRelA4ClosureRefine
public import RegexRel.MatchRelA4StepRefine

@[expose] public section
namespace RegexRel.MatchRelA4Linked

open RustNfaArena (Nfa NfaWF Resources interpret)
open RustPublicParsedMatch (sourceWord)
open MatchRelA4Matches (Methods execute pinnedMatches resultOf)
open MatchRelA4Closure (capturedClosure)
open MatchRelA4NfaBoundaryCaptured (start accept)

/-- Wire the captured lookup, step, seed, final test and closure into the
    operand-driven machine. All dispatch names here refer to decoded data.
    The memory, iterator and standard library boundaries are modeled. -/
def methods : Methods where
  start := fun g slots => start.run (fun nfa => MatchRelA4Closure.execute capturedClosure nfa slots) g
  advance := MatchRelA4StepCaptured.captured.run MatchRelA4StepRefine.lookup
    (MatchRelA4Closure.execute capturedClosure)
  accept := accept.run MatchRelA4NfaBoundary.adjacentAll RustNfaSubset.checkedSearch

theorem linked_start (g : Nfa) (slots : Nat) :
    methods.start g slots = RustNfaStep.startSubset g slots := by
  simp only [methods]
  rw [MatchRelA4NfaBoundary.captured_start_forwards, MatchRelA4Closure.captured_refines_closure]
  rfl

theorem linked_advance (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :
    methods.advance g slots ids c = RustNfaStep.step g slots ids c := by
  have close : MatchRelA4Closure.execute capturedClosure = RustNfaSubset.closureSubset :=
    funext fun graph => funext fun count => funext fun seeds =>
      MatchRelA4Closure.captured_refines_closure graph count seeds
  simp only [methods,close,MatchRelA4StepRefine.translated_step]

theorem linked_accept (g : Nfa) (ids : List Nat) (ok : RustNfaSubset.Canonical g.states.length ids) :
    methods.accept g ids = RustNfaSubset.accepting g ids :=
  MatchRelA4NfaBoundary.captured_accept_exact g ids ok

def replay (g : Nfa) (slots : Nat) (word : List Scalar) :=
  execute pinnedMatches methods g slots word

theorem replay_exact {rs : Resources} {g : Nfa} {slots : Nat}
    (wf : NfaWF rs g) (room : g.states.length ≤ slots) (word : List Scalar) :
    replay g slots word = (MatchRelA4.validate g slots word).map (resultOf 0) := by
  rw [replay, MatchRelA4Matches.execute_matches_canonical wf room methods
    (linked_start g slots) (fun ids c _ => linked_advance g slots ids c) (linked_accept g),
    MatchRelA4.replayImage_eq]

def bit (slots : Nat) (g : Nfa) (s : String) : Option Bool :=
  (replay g slots (sourceWord s)).map (·.value)

/-- Exact agreement for a stored graph and the original Unicode text,
    including the observed early exit and the consumed prefix. No assumed
    native answer or successful validation appears in the hypotheses. -/
theorem validator_refines {rs : Resources} {g : Nfa} {slots : Nat}
    (wf : NfaWF rs g) (room : g.states.length ≤ slots) (s : String) :
    ∃! o : MatchRelA4.Observation,
      replay g slots (sourceWord s) = some (resultOf 0 o) ∧
      bit slots g s = some o.exit.bit ∧
      (o.exit.bit = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) ∧
      (∃ ids, RustNfaStep.startSubset g slots = some ids ∧ MatchRelA4.Reason g slots (sourceWord s) ids o) ∧
      o.visits ≤ s.length ∧ o.visits ≤ s.utf8ByteSize ∧
      MatchSubjectIdentity.encode ((sourceWord s).take o.visits) ++
        MatchSubjectIdentity.encode ((sourceWord s).drop o.visits) = RustUtf8Order.bytes s := by
  obtain ⟨o,⟨ran,member,reason,count,width,split,_⟩,_⟩ := MatchRelA4.model_validator_refines wf room s
  rw [MatchRelA4.replayImage_eq] at ran
  have executed : replay g slots (sourceWord s) = some (resultOf 0 o) := by
    rw [replay_exact wf room, ran]
    rfl
  refine ⟨o,⟨executed,?_,member,reason,count,width,split⟩,?_⟩
  · simp only [bit,executed,Option.map_some,MatchRelA4Matches.result_bit]
  · intro other otherRun
    have equal := Option.some.inj (otherRun.1.symm.trans executed)
    exact Option.some.inj ((MatchRelA4Matches.result_observes other).symm.trans
      ((congrArg MatchRelA4Matches.Result.observe equal).trans (MatchRelA4Matches.result_observes o)))

end RegexRel.MatchRelA4Linked
