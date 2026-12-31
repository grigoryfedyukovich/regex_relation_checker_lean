import RegexRel.OneReader.NfaLinkedStep
import RegexRel.OneReader.NfaClosure

/-! Both closure instantiations used by the matcher execute the captured
generic body. Their callers select either a singleton array or a target Vec. -/
namespace RegexRel.OneReader.NfaBridge

open RustNfaArena (Nfa NfaWF Resources)

def closureStart (image : Array String) (g : Nfa) (slots : Nat) (s : Store) : Option Val :=
  NfaStart.runChecked image (NfaClosure.linkedClosure image g slots s) g.start s

def closureStep (image : Array String) (g : Nfa) (slots : Nat) (ids : List Nat) (c : Char)
    (s : Store) : Option Val :=
  (NfaStep.runChecked image g slots c ids (NfaStepBridge.contains image)
    (NfaClosure.linkedClosure image g slots s) s (NfaStep.fuel g ids)).map Prod.fst

theorem closureStart_exact {image : Array String} (startOk : NfaStart.check image = true)
    (closureOk : NfaClosure.check image = true) {resources : Resources} {g : Nfa}
    (wf : NfaWF resources g) (slots : Nat) (room : g.states.length ≤ slots) (s : Store) :
    closureStart image g slots s = (RustNfaStep.startSubset g slots).map NfaMatches.encoded := by
  have inside : ∀ id ∈ [g.start], id < g.states.length := by simpa using wf.startValid
  unfold closureStart
  rw [NfaStart.checked_exact startOk, NfaClosure.linked_exact closureOk wf slots room s [g.start] inside]
  rfl

theorem closureStep_exact {image : Array String} (stepOk : NfaStep.check image = true)
    (containsOk : CharSets.checkContains image = true) (closureOk : NfaClosure.check image = true)
    {resources : Resources} {g : Nfa} (wf : NfaWF resources g) (slots : Nat)
    (room : g.states.length ≤ slots) (ids : List Nat) (canonical : RustNfaSubset.Canonical g.states.length ids)
    (c : Char) (s : Store) :
    closureStep image g slots ids c s =
      (RustNfaStep.step g slots ids (RustDebugChar.ofChar c)).map NfaMatches.encoded := by
  let scalar := RustDebugChar.ofChar c
  obtain ⟨seeds, targeted, _, inside, _⟩ := RustNfaStep.targets_contract wf slots room scalar ids canonical.2
  obtain ⟨closed, closureResult, _, _, _⟩ := RustNfaSubset.closure_canonical resources g wf slots room seeds inside
  have linked := NfaClosure.linked_exact closureOk wf slots room s seeds inside
  rw [closureResult] at linked
  have stepped : RustNfaStep.step g slots ids scalar = some closed := by
    simp [RustNfaStep.step, targeted, closureResult]
  cases collected : RustNfaStep.collectRows g slots scalar ids (RustNfaClosure.initial g.states.length) with
  | none => simp [RustNfaStep.targets, collected] at targeted
  | some work =>
    have matched : work.pending.reverse = seeds := by simpa [RustNfaStep.targets, collected] using targeted
    have output := NfaStep.checked_with_closure_at_budget stepOk g slots c (NfaStepBridge.contains image)
      (NfaClosure.linkedClosure image g slots s) (NfaStepBridge.contains_of_well_formed containsOk wf c)
      ids work closed collected (matched.symm ▸ linked) s 0
    simp only [Nat.add_zero] at output
    change (NfaStep.runChecked image g slots c ids (NfaStepBridge.contains image)
      (NfaClosure.linkedClosure image g slots s) s (NfaStep.fuel g ids)).map Prod.fst =
      (RustNfaStep.step g slots ids scalar).map NfaMatches.encoded
    rw [output, stepped]
    rfl

private def closureStartWorld (image : Array String) (graph : Nfa) (slots : Nat) : World :=
  let base := linkedWorld image graph slots
  { base with call := fun name args s =>
      if name = "Nfa::start_subset" then
        match args with
        | [_] => (closureStart image graph slots s).map (·, s)
        | _ => none
      else base.call name args s }

def linkedClosureWorld (image : Array String) (graph : Nfa) (slots : Nat) : World :=
  NfaMatches.withStep (closureStartWorld image graph slots) (fun ids c s => closureStep image graph slots ids c s)

theorem linkedClosure_callees {image : Array String}
    (startOk : NfaStart.check image = true) (stepOk : NfaStep.check image = true)
    (acceptOk : NfaAccept.check image = true) (containsOk : CharSets.checkContains image = true)
    (closureOk : NfaClosure.check image = true) {resources : Resources} {graph : Nfa}
    (wf : NfaWF resources graph) (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) :
    NfaMatches.Callees (linkedClosureWorld image graph slots) (model graph slots) nfa
      (RustNfaSubset.Canonical graph.states.length) := by
  have calls := linked_callees acceptOk wf slots room nfa
  have starts : NfaMatches.Callees (closureStartWorld image graph slots) (model graph slots) nfa
      (RustNfaSubset.Canonical graph.states.length) := by
    constructor
    · exact calls.noneTag
    · exact calls.someTag
    · intro s
      change (closureStart image graph slots s).map (·, s) = _
      rw [closureStart_exact startOk closureOk wf slots room s]
      simp [model, Option.map_map, Function.comp_def]
    · exact calls.chars
    · exact calls.intoIter
    · exact calls.nextNil
    · exact calls.nextCons
    · exact calls.deref
    · exact calls.step
    · exact calls.empty
    · exact calls.accept
    · exact calls.drop
    · exact calls.startValid
    · exact calls.stepValid
  apply NfaMatches.withStep_callees starts
  intro ids c s canonical
  exact closureStep_exact stepOk containsOk closureOk wf slots room ids canonical c s

theorem checked_linked_closure_matches {image : Array String}
    (matchesOk : NfaMatches.check image = true) (startOk : NfaStart.check image = true)
    (stepOk : NfaStep.check image = true) (acceptOk : NfaAccept.check image = true)
    (containsOk : CharSets.checkContains image = true) (closureOk : NfaClosure.check image = true)
    {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) (input : String) (s : Store)
    (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    NfaMatches.runChecked image (linkedClosureWorld image graph slots) input s =
      (RustNfaStep.«matches» graph slots (word input)).map Val.bool :=
  checked_matches matchesOk wf slots room (linkedClosureWorld image graph slots) nfa
    (linkedClosure_callees startOk stepOk acceptOk containsOk closureOk wf slots room nfa) input s receiver subject

end RegexRel.OneReader.NfaBridge
