module

public import RegexRel.MatchRelA4ClosureCaptured

@[expose] public section
namespace RegexRel.MatchRelA4Closure

open RustNfaArena (Nfa NfaWF)
open RustNfaClosure (Worklist)

theorem collect_matches_enumerate (base : Nat) (marks : List Bool) :
    collect true base marks = RustNfaSubset.enumerateFrom base marks := by
  induction marks generalizing base with
  | nil => rfl
  | cons bit later ih =>
    cases bit <;> simp [collect, RustNfaSubset.enumerateFrom, ih]

/-- The captured closure runs to the same checked result, with the same
ordered IDs, for every graph, capacity and ordered seed list. -/
theorem captured_refines_closure (g : Nfa) (capacity : Nat) (seeds : List Nat) :
    execute capturedClosure g capacity seeds = RustNfaSubset.closureSubset g capacity seeds := by
  have seed : scan capturedClosure.seedSkipWhen capturedClosure.seedWrite capacity seeds
      ⟨List.replicate g.states.length capturedClosure.initialBit,[]⟩ =
      RustNfaClosure.scan capacity seeds (RustNfaClosure.initial g.states.length) :=
    scan_matches_scan capacity seeds _
  unfold execute RustNfaSubset.closureSubset RustNfaClosure.closureMarks
  dsimp only
  rw [seed]
  cases h : RustNfaClosure.scan capacity seeds (RustNfaClosure.initial g.states.length) with
  | none => rfl
  | some work =>
    have drainExact := drain_matches_drain capturedClosure g capacity g.states.length work rfl rfl
    simp only [Option.bind_eq_bind,Option.bind_some,drainExact]
    cases close : RustNfaClosure.drain g capacity g.states.length work with
    | none => rfl
    | some final =>
      exact congrArg some (collect_matches_enumerate 0 final.marks)

/-- With a well-formed graph, valid seeds and sufficient logical slots,
the captured closure returns an ordered representation of exactly the
epsilon-reachable states. -/
theorem captured_closure_reach {rs : RustNfaArena.Resources} {g : Nfa} (wf : NfaWF rs g)
    {capacity : Nat} (room : g.states.length ≤ capacity) (seeds : List Nat)
    (valid : ∀ seed ∈ seeds, seed < g.states.length) :
    ∃ ids, execute capturedClosure g capacity seeds = some ids ∧
      RustNfaSubset.Canonical g.states.length ids ∧ ids.Nodup ∧ ids.length ≤ g.states.length ∧
      ∀ id, id ∈ ids ↔ RustNfaClosure.Reach g seeds id := by
  rw [captured_refines_closure]
  exact RustNfaSubset.closure_canonical rs g wf capacity room seeds valid

def controlGraph : Nfa := ⟨[⟨[2,1],[]⟩,⟨[],[]⟩,⟨[],[]⟩],0,2⟩

/-- Decoded initialization and target-mark operands reach the result. -/
theorem closure_operand_mutations :
    execute capturedClosure controlGraph 3 [] = some [] ∧
    execute {capturedClosure with initialBit := true} controlGraph 3 [] = some [0,1,2] ∧
    execute capturedClosure controlGraph 3 [0] = some [0,1,2] ∧
    execute {capturedClosure with targetWrite := false} controlGraph 3 [0] = some [0] := by
  decide +kernel

end RegexRel.MatchRelA4Closure
