import RegexRel.OneReader.NfaBridge
import RegexRel.OneReader.NfaStepBridge

/-! The pinned matcher calls the pinned start, transition, and acceptance
bodies. Transition labels use the pinned CharSet membership implementation. -/
namespace RegexRel.OneReader.NfaBridge

open RustNfaArena (Nfa NfaWF Resources)

private def callStep (image : Array String) (graph : Nfa) (slots : Nat)
    (ids : List Nat) (c : Char) (s : Store) : Option Val :=
  (NfaStep.runChecked image graph slots c ids (NfaStepBridge.contains image)
    (RustNfaSubset.closureSubset graph slots) s (NfaStep.fuel graph ids)).map Prod.fst

def linkedStepWorld (image : Array String) (graph : Nfa) (slots : Nat) : World :=
  NfaMatches.withStep (linkedStartWorld image graph slots) (callStep image graph slots)

theorem linkedStep_callees {image : Array String}
    (startChecked : NfaStart.check image = true) (stepChecked : NfaStep.check image = true)
    (acceptChecked : NfaAccept.check image = true) (containsChecked : CharSets.checkContains image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) :
    NfaMatches.Callees (linkedStepWorld image graph slots) (model graph slots) nfa
      (RustNfaSubset.Canonical graph.states.length) := by
  apply NfaMatches.withStep_callees (linkedStart_callees startChecked acceptChecked valid slots room nfa)
  intro ids c s admitted
  exact NfaStepBridge.checked_value stepChecked containsChecked valid slots room c ids admitted s

theorem checked_linked_step_matches {image : Array String}
    (matchesChecked : NfaMatches.check image = true) (startChecked : NfaStart.check image = true)
    (stepChecked : NfaStep.check image = true) (acceptChecked : NfaAccept.check image = true)
    (containsChecked : CharSets.checkContains image = true)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (nfa : Val) (input : String) (s : Store)
    (receiver : s 1 = nfa) (subject : s 2 = .str input) :
    NfaMatches.runChecked image (linkedStepWorld image graph slots) input s =
      (RustNfaStep.«matches» graph slots (word input)).map Val.bool :=
  checked_matches matchesChecked valid slots room (linkedStepWorld image graph slots) nfa
    (linkedStep_callees startChecked stepChecked acceptChecked containsChecked valid slots room nfa)
    input s receiver subject

end RegexRel.OneReader.NfaBridge
