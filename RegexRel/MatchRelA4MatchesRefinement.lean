module

public import RegexRel.MatchRelA4MatchesImage

@[expose] public section

namespace RegexRel.MatchRelA4Matches

open RustNfaArena (Nfa NfaWF)
open MatchRelA4 (Observation)
open MatchRelA1Lookup (lookupImage)
open MatchRelA1Image (RawImage)
open RustPublicParsedMatch (sourceWord)

/-- The independent recursion serves as the control specification and
takes the same open call interfaces as the MIR executor. -/
def scanMethods (m : Methods) (g : Nfa) (slots : Nat) :
    List Scalar → List Nat → Option Observation
  | [], ids => (m.accept g ids).map fun b => ⟨.tested b, 0⟩
  | c :: cs, ids => do
    let next ← m.advance g slots ids c
    if next.isEmpty then return ⟨.emptied, 1⟩
    else (scanMethods m g slots cs next).map Observation.tick

def replayMethods (m : Methods) (g : Nfa) (slots : Nat) (word : List Scalar) :=
  (m.start g slots).bind (scanMethods m g slots word)

private theorem loop_fuel_room (word : List Scalar) : ∃ rest, loopFuel word = rest + 6 := by
  induction word with
  | nil => exact ⟨0, rfl⟩
  | cons c cs ih =>
    obtain ⟨n, enough⟩ := ih
    exact ⟨n + 7, by simp [loopFuel, enough, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]⟩

private theorem result_tick (visits : Nat) (o : Observation) :
    resultOf visits o.tick = resultOf (visits + 1) o := by
  rcases o with ⟨exit, seen⟩
  cases exit <;> simp [resultOf, Observation.tick, Nat.add_comm, Nat.add_left_comm]

local macro "mir_step" "[" hyp:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  (rw [run_successor]
   simp only [evalAt, pinned_block_0, pinned_block_1, pinned_block_2, pinned_block_3,
     pinned_block_4, pinned_block_5, pinned_block_7, pinned_block_8, pinned_block_9,
     pinned_block_10, pinned_block_11, pinned_block_12, pinned_block_13, pinned_block_14,
     pinned_block_15, pinned_block_16, evalBlock, evalAssignments, evalAssignment, evalTerminator,
     evalOperands, evalOperand, evalCall, evalBranch, Frame.writeResult,
     Frame.read_write, Frame.read_clear, Frame.read_visit, Frame.read_set_origin,
     Frame.visits_write, Frame.visits_clear, Frame.visits_visit, Frame.visits_set_origin,
     Frame.origin_set, Frame.origin_clear, initialFrame, continueFrom,
     Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.map_none, Option.map_some,
     Option.isSome_none, Option.isSome_some, Option.pure_def, List.isEmpty_nil, List.isEmpty_cons,
     List.lookup, BEq.rfl, Nat.reduceBEq, Option.getD_some, Option.getD_none,
     ite_true, ite_false, Bool.true_eq, Bool.false_eq_true, Bool.not_false,
     Nat.reduceEqDiff, reduceCtorEq, eq_self, $hyp]))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 120000 in
theorem run_matches_loop (m : Methods) (g : Nfa) (slots : Nat) (w : List Scalar)
    (s : Frame) (ids : List Nat) (graph : s.regs 1 = some .receiver)
    (subset : s.regs 3 = some (.vector ids)) (iterator : s.regs 6 = some (.chars w)) :
    run pinnedMatches m g slots (loopFuel w) 4 s =
      (scanMethods m g slots w ids).map (resultOf s.visits) := by
  induction w generalizing s ids with
  | nil =>
    simp only [loopFuel, scanMethods]
    cases tested : m.accept g ids with
    | none =>
      have facts := And.intro graph (And.intro subset (And.intro iterator tested))
      iterate 4 mir_step [facts]
    | some b =>
      have facts := And.intro graph (And.intro subset (And.intro iterator tested))
      iterate 6 mir_step [facts]
      simp [resultOf]
  | cons c cs ih =>
    simp only [loopFuel, scanMethods]
    cases stepped : m.advance g slots ids c with
    | none =>
      have facts := And.intro graph (And.intro subset (And.intro iterator stepped))
      iterate 4 mir_step [facts]
    | some next =>
      cases next with
      | nil =>
        obtain ⟨left, fuel⟩ := loop_fuel_room cs
        simp only [fuel]
        have facts := And.intro graph (And.intro subset (And.intro iterator stepped))
        iterate 9 mir_step [facts]
        simp [resultOf]
      | cons k ks =>
        have facts := And.intro graph (And.intro subset (And.intro iterator stepped))
        iterate 7 mir_step [facts]
        rw [ih]
        · cases scanMethods m g slots cs (k :: ks) <;> simp [result_tick]
        · simpa using graph
        · rfl
        · rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 120000 in
theorem execute_matches_refines (m : Methods) (g : Nfa) (slots : Nat) (word : List Scalar) :
    execute pinnedMatches m g slots word = (replayMethods m g slots word).map (resultOf 0) := by
  simp only [execute, replayMethods]
  cases started : m.start g slots with
  | none => mir_step [started]
  | some ids =>
    iterate 4 mir_step [started]
    exact run_matches_loop m g slots word _ ids rfl rfl rfl

theorem scan_methods_model (image : RawImage) (g : Nfa) (slots : Nat) (word : List Scalar)
    (ids : List Nat) :
    scanMethods (modelMethods image) g slots word ids = MatchRelA4.evalScan image g slots word ids := by
  induction word generalizing ids with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanMethods, MatchRelA4.evalScan, ih]
    rfl

theorem model_execute_matches (image : RawImage) (g : Nfa) (slots : Nat) (word : List Scalar) :
    execute pinnedMatches (modelMethods image) g slots word =
      (MatchRelA4.replayImage image g slots word).map (resultOf 0) := by
  rw [execute_matches_refines, replayMethods, MatchRelA4.replayImage]
  change ((RustNfaStep.startSubset g slots).bind
    (scanMethods (modelMethods image) g slots word)).map (resultOf 0) = _
  cases RustNfaStep.startSubset g slots <;> simp [scan_methods_model]

theorem decoded_matches_observes (image : RawImage) (g : Nfa) (slots : Nat) (word : List Scalar) :
    (execute pinnedMatches (modelMethods image) g slots word).bind Result.observe =
      MatchRelA4.replayImage image g slots word := by
  rw [model_execute_matches]
  cases MatchRelA4.replayImage image g slots word <;> simp [result_observes]

/-- Replacement proofs may restrict call inputs to the subset invariant
established by the modeled start and preserved by modeled successors. -/
structure Methods.Agreement (replacement model : Methods) (g : Nfa) (slots : Nat)
    (inv : List Nat → Prop) : Prop where
  starts : replacement.start g slots = model.start g slots
  initial : ∀ ids, model.start g slots = some ids → inv ids
  advances : ∀ ids c, inv ids → replacement.advance g slots ids c = model.advance g slots ids c
  keeps : ∀ ids c next, inv ids → model.advance g slots ids c = some next → inv next
  accepts : ∀ ids, inv ids → replacement.accept g ids = model.accept g ids

theorem scan_methods_agree {replacement model : Methods} {g : Nfa} {slots : Nat}
    {inv : List Nat → Prop} (agrees : Methods.Agreement replacement model g slots inv)
    (word : List Scalar) (ids : List Nat) (valid : inv ids) :
    scanMethods replacement g slots word ids = scanMethods model g slots word ids := by
  induction word generalizing ids with
  | nil => simp [scanMethods, agrees.accepts ids valid]
  | cons c cs ih =>
    simp only [scanMethods, agrees.advances ids c valid]
    cases advanced : model.advance g slots ids c with
    | none => rfl
    | some next =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih next (agrees.keeps ids c next valid advanced)]

theorem execute_methods_agree {replacement model : Methods} {g : Nfa} {slots : Nat}
    {inv : List Nat → Prop} (agrees : Methods.Agreement replacement model g slots inv)
    (word : List Scalar) :
    execute pinnedMatches replacement g slots word = execute pinnedMatches model g slots word := by
  simp only [execute_matches_refines, replayMethods, agrees.starts]
  cases initial : model.start g slots with
  | none => rfl
  | some ids =>
    simp only [Option.bind_some, scan_methods_agree agrees word ids (agrees.initial ids initial)]

theorem execute_matches_canonical {resources : RustNfaArena.Resources} {g : Nfa} {slots : Nat}
    (wf : NfaWF resources g) (room : g.states.length ≤ slots)
    (replacement : Methods)
    (starts : replacement.start g slots = RustNfaStep.startSubset g slots)
    (advances : ∀ ids c, RustNfaSubset.Canonical g.states.length ids →
      replacement.advance g slots ids c = RustNfaStep.step g slots ids c)
    (accepts : ∀ ids, RustNfaSubset.Canonical g.states.length ids →
      replacement.accept g ids = RustNfaSubset.accepting g ids)
    (word : List Scalar) :
    execute pinnedMatches replacement g slots word =
      (MatchRelA4.replayImage lookupImage g slots word).map (resultOf 0) := by
  have agrees : Methods.Agreement replacement (modelMethods lookupImage) g slots
      (RustNfaSubset.Canonical g.states.length) := by
    refine ⟨starts, ?_, ?_, ?_, accepts⟩
    · intro ids started
      obtain ⟨initial, ran, canonical, _⟩ := RustNfaStep.startSubset_contract wf slots room
      have eq : ids = initial := Option.some.inj (started.symm.trans ran)
      exact eq.symm ▸ canonical
    · intro ids c canonical
      exact (advances ids c canonical).trans (MatchRelA4.evalMove_eq g slots ids c).symm
    · intro ids c next canonical moved
      obtain ⟨_, new, ran, sorted, _, _⟩ := RustNfaStep.step_contract wf slots room ids c canonical
      change MatchRelA4.evalMove lookupImage g slots ids c = some next at moved
      rw [MatchRelA4.evalMove_eq] at moved
      have eq := Option.some.inj (moved.symm.trans ran)
      exact eq.symm ▸ sorted
  rw [execute_methods_agree agrees, model_execute_matches]

theorem result_bit (o : Observation) : (resultOf 0 o).value = o.exit.bit := by
  rcases o with ⟨exit, visits⟩
  cases exit <;> rfl

/-- Under the existing graph and modeling premises, the decoded control
returns a unique membership bit together with the replay observation. -/
theorem decoded_validator_refines {resources : RustNfaArena.Resources} {g : Nfa} {slots : Nat}
    (wf : NfaWF resources g) (room : g.states.length ≤ slots) (subject : String) :
    ∃! result, execute pinnedMatches (modelMethods lookupImage) g slots (sourceWord subject) =
      some result ∧
      (result.value = true ↔ sourceWord subject ∈ (RustNfaArena.interpret g wf).toMathlib.accepts) ∧
      result.visits ≤ subject.length ∧ result.visits ≤ subject.utf8ByteSize := by
  obtain ⟨o, ⟨ran, bit, _, scalars, bytes, _, _⟩, _⟩ := MatchRelA4.model_validator_refines wf room subject
  have observed : execute pinnedMatches (modelMethods lookupImage) g slots (sourceWord subject) =
      some (resultOf 0 o) := by
    rw [model_execute_matches, ran]
    rfl
  have count : (resultOf 0 o).visits = o.visits := by
    rcases o with ⟨exit, visits⟩
    cases exit <;> simp [resultOf]
  exact ⟨resultOf 0 o, ⟨observed, by rwa [result_bit], count ▸ scalars, count ▸ bytes⟩,
    fun _ h => Option.some.inj (h.1.symm.trans observed)⟩

theorem decoded_control_mutations :
    let m := modelMethods lookupImage
    let labeled := RustNfaStep.Controls.graph
    let cycle := MatchRelA4.Controls.cycle
    execute pinnedMatches m labeled 3 (sourceWord "雪") = some ⟨true, .acceptance, 1⟩ ∧
    execute swappedEmptyBranch m labeled 3 (sourceWord "雪") = some ⟨false, .literal, 1⟩ ∧
    execute pinnedMatches m cycle 2 (sourceWord "a雪") = some ⟨false, .literal, 1⟩ ∧
    execute ignoredEmptyBranch m cycle 2 (sourceWord "a雪") = some ⟨false, .acceptance, 2⟩ := by
  decide +kernel


end RegexRel.MatchRelA4Matches
