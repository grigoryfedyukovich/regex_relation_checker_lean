import RegexRel.OneReader.NfaAccept
import RegexRel.OneReader.NfaStart
import RegexRel.RustNfaMatch
import RegexRel.RustDebugChar

/-! The pinned matcher refines the bounded executable NFA model and the
language of the checked NFA. -/
namespace RegexRel.OneReader.NfaBridge

open RustNfaArena (Nfa NfaWF Resources interpret)

def model (graph : Nfa) (slots : Nat) : NfaMatches.Model where
  start := RustNfaStep.startSubset graph slots
  step ids c := RustNfaStep.step graph slots ids (RustDebugChar.ofChar c)
  accept := graph.accept
  stepEmpty c := RustNfaStep.step_empty graph slots (RustDebugChar.ofChar c)

def word (input : String) : List Scalar := input.toList.map RustDebugChar.ofChar

private theorem fold_eq (graph : Nfa) (slots : Nat) (letters : List Char) (ids : List Nat) :
    letters.foldlM (model graph slots).step ids =
      RustNfaStep.runFrom graph slots (letters.map RustDebugChar.ofChar) ids := by
  induction letters generalizing ids with
  | nil => rfl
  | cons c tail ih =>
    change ((model graph slots).step ids c).bind (fun next => tail.foldlM (model graph slots).step next) =
      ((model graph slots).step ids c).bind (RustNfaStep.runFrom graph slots (tail.map RustDebugChar.ofChar))
    simp only [ih]

theorem model_eq_matches {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (input : String) :
    (model graph slots).matches input = RustNfaStep.«matches» graph slots (word input) := by
  obtain ⟨final, ran, canonical, _⟩ := RustNfaStep.run_word_contract valid slots room (word input)
  have unmetered : (model graph slots).matches input =
      (RustNfaStep.runWord graph slots (word input)).map (·.contains graph.accept) := by
    change (RustNfaStep.startSubset graph slots).bind (fun ids =>
      (input.toList.foldlM (model graph slots).step ids).map (·.contains graph.accept)) = _
    simp only [fold_eq, RustNfaStep.runWord, word]
    cases RustNfaStep.startSubset graph slots <;> rfl
  have early : RustNfaStep.«matches» graph slots (word input) =
      (RustNfaStep.runWord graph slots (word input)).bind (RustNfaSubset.accepting graph) := by
    simp [RustNfaStep.«matches», RustNfaStep.runWord, RustNfaStep.early_exit_preserves_result, Option.bind_assoc]
  rw [unmetered, early, ran, Option.map_some, Option.bind_some,
    RustNfaSubset.isAccepting_correct graph final canonical, List.contains_eq_mem]

theorem checked_matches {image : Array String} (checked : NfaMatches.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (w : World) (nfa : Val)
    {admitted : List Nat → Prop} (calls : NfaMatches.Callees w (model graph slots) nfa admitted)
    (input : String) (s : Store) (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    NfaMatches.runChecked image w input s =
      (RustNfaStep.«matches» graph slots (word input)).map Val.bool := by
  rw [NfaMatches.checked_matches checked w (model graph slots) nfa calls input s receiver subject,
    model_eq_matches valid slots room input]

theorem checked_language {image : Array String} (checked : NfaMatches.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (w : World) (nfa : Val)
    {admitted : List Nat → Prop} (calls : NfaMatches.Callees w (model graph slots) nfa admitted)
    (input : String) (s : Store) (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    ∃ answer, NfaMatches.runChecked image w input s = some (.bool answer) ∧
      (answer = true ↔ word input ∈ (interpret graph valid).toMathlib.accepts) := by
  obtain ⟨answer, modeled, accepted⟩ := RustNfaStep.matches_correct valid slots room (word input)
  refine ⟨answer, ?_, accepted⟩
  rw [checked_matches checked valid slots room w nfa calls input s receiver subject, modeled, Option.map_some]

theorem agrees_decided {image : Array String} (checked : NfaMatches.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots cap deadline : Nat) (room : graph.states.length ≤ slots)
    (clock : RustSearchExpand.ObservationSupply) (w : World) (nfa : Val)
    {admitted : List Nat → Prop} (calls : NfaMatches.Callees w (model graph slots) nfa admitted)
    (input : String) (s : Store) (receiver : s 1 = nfa) (subject : s 2 = .str input)
    (report : RustNfaMatch.Report) (answer : Bool)
    (metered : RustNfaMatch.run graph slots cap deadline clock (word input) = some report)
    (decided : report.stop = .decided answer) : NfaMatches.runChecked image w input s = some (.bool answer) := by
  obtain ⟨actual, ran, language⟩ := checked_language checked valid slots room w nfa calls input s receiver subject
  have reportLanguage := (RustNfaMatch.match_input_contract valid room metered).2.2.2.2.2 answer decided
  have agree : (actual = true ↔ answer = true) := language.trans reportLanguage.1.symm
  have same : actual = answer := Bool.eq_iff_iff.mpr agree
  exact same ▸ ran

def linkedWorld (image : Array String) (graph : Nfa) (slots : Nat) : World :=
  NfaMatches.withAcceptance (NfaMatches.world (model graph slots))
    (fun ids => NfaAccept.runChecked image RustNfaSubset.checkedSearch ids graph.accept)

theorem linked_callees {image : Array String} (checked : NfaAccept.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) :
    NfaMatches.Callees (linkedWorld image graph slots) (model graph slots) nfa
      (RustNfaSubset.Canonical graph.states.length) := by
  apply NfaMatches.withAcceptance_callees (NfaMatches.world_callees (model graph slots) nfa)
  · intro ids start
    obtain ⟨initial, started, canonical, _⟩ := RustNfaStep.start_semantic valid slots room
    have same : initial = ids := Option.some.inj (started.symm.trans start)
    exact same ▸ canonical
  · intro ids next c current moved
    obtain ⟨next', stepped, canonical, _⟩ :=
      RustNfaStep.step_semantic valid slots room ids (RustDebugChar.ofChar c) current
    have same : next' = next := Option.some.inj (stepped.symm.trans moved)
    exact same ▸ canonical
  · intro ids current
    have ordered := NfaAccept.ordered_of_pairwise ids current.1
    rw [NfaAccept.checked_exact checked, NfaAccept.expected]
    simp only [ordered, ↓reduceIte]
    change RustNfaSubset.accepting graph ids = _
    simpa [model] using RustNfaSubset.isAccepting_correct graph ids current

theorem checked_linked_matches {image : Array String}
    (matchesChecked : NfaMatches.check image = true) (acceptChecked : NfaAccept.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) (input : String) (s : Store)
    (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    NfaMatches.runChecked image (linkedWorld image graph slots) input s =
      (RustNfaStep.«matches» graph slots (word input)).map Val.bool :=
  checked_matches matchesChecked valid slots room (linkedWorld image graph slots) nfa
    (linked_callees acceptChecked valid slots room nfa) input s receiver subject

def linkedStartWorld (image : Array String) (graph : Nfa) (slots : Nat) : World :=
  let base := linkedWorld image graph slots
  { base with call := fun name args s =>
      if name = "Nfa::start_subset" then
        match args with
        | [_] =>
          (NfaStart.runChecked image (RustNfaSubset.closureSubset graph slots) graph.start s).map (·, s)
        | _ => none
      else base.call name args s }

theorem linkedStart_callees {image : Array String}
    (startChecked : NfaStart.check image = true) (acceptChecked : NfaAccept.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) :
    NfaMatches.Callees (linkedStartWorld image graph slots) (model graph slots) nfa
      (RustNfaSubset.Canonical graph.states.length) := by
  have calls := linked_callees acceptChecked valid slots room nfa
  constructor
  · exact calls.noneTag
  · exact calls.someTag
  · intro s
    change (NfaStart.runChecked image (RustNfaSubset.closureSubset graph slots) graph.start s).map
      (fun v => (v, s)) = _
    rw [NfaStart.checked_model startChecked graph slots s]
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

theorem checked_linked_start_matches {image : Array String}
    (matchesChecked : NfaMatches.check image = true) (startChecked : NfaStart.check image = true)
    (acceptChecked : NfaAccept.check image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) (input : String) (s : Store)
    (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    NfaMatches.runChecked image (linkedStartWorld image graph slots) input s =
      (RustNfaStep.«matches» graph slots (word input)).map Val.bool :=
  checked_matches matchesChecked valid slots room (linkedStartWorld image graph slots) nfa
    (linkedStart_callees startChecked acceptChecked valid slots room nfa) input s receiver subject

end RegexRel.OneReader.NfaBridge
