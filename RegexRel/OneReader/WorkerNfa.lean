import RegexRel.OneReader.NfaClosureLinked
import RegexRel.OneReader.WorkerSpec
import RegexRel.MatchRelC3TimedRefinement

/-! Typed adapters for the compiled worker’s three NFA calls. Start and
step enter the same captured epsilon-closure implementation. Step also
enters the captured charset member test. Acceptance enters the compiled
ordered-subset check before its modeled standard-library search. -/
namespace RegexRel.OneReader.TimedWorker

open RustNfaArena (Nfa NfaWF Resources)
open RustNfaSubset (Canonical)

private theorem decode_encoded (result : Option (List Nat)) :
    (result.map NfaMatches.encoded).bind getVec = result := by
  change (result.map vec).bind getVec = result
  cases result <;> simp

private def callStore : Store := fun _ => .released

structure NfaChecks (image : Array String) : Prop where
  start : NfaStart.check image = true
  step : NfaStep.check image = true
  accept : NfaAccept.check image = true
  contains : CharSets.checkContains image = true
  closure : NfaClosure.check image = true

def checkNfa (image : Array String) : Bool :=
  NfaStart.check image && NfaStep.check image && NfaAccept.check image &&
    CharSets.checkContains image && NfaClosure.check image

theorem checkNfa_sound {image : Array String} (ok : checkNfa image = true) : NfaChecks image := by
  simp only [checkNfa, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨start, step⟩, accept⟩, contains⟩, closure⟩ := ok
  exact ⟨start, step, accept, contains, closure⟩

def compiledStart (image : Array String) (graph : Nfa) (slots : Nat) : Option (List Nat) :=
  (NfaBridge.closureStart image graph slots callStore).bind getVec

def compiledStep (image : Array String) (graph : Nfa) (slots : Nat)
    (ids : List Nat) (ch : Char) : Option (List Nat) :=
  (NfaBridge.closureStep image graph slots ids ch callStore).bind getVec

def compiledAccept (image : Array String) (graph : Nfa) (ids : List Nat) : Option Bool :=
  NfaAccept.runChecked image RustNfaSubset.checkedSearch ids graph.accept

theorem compiledStart_exact {image : Array String} (checked : NfaChecks image)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) :
    compiledStart image graph slots = RustNfaStep.startSubset graph slots := by
  rw [compiledStart, NfaBridge.closureStart_exact checked.start checked.closure valid slots room,
    decode_encoded]

theorem compiledStep_exact {image : Array String} (checked : NfaChecks image)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) (ids : List Nat)
    (canonical : Canonical graph.states.length ids) (ch : Char) :
    compiledStep image graph slots ids ch = RustNfaStep.step graph slots ids (RustDebugChar.ofChar ch) := by
  rw [compiledStep, NfaBridge.closureStep_exact checked.step checked.contains checked.closure valid
    slots room ids canonical, decode_encoded]

theorem compiledAccept_exact {image : Array String} (checked : NfaChecks image)
    (graph : Nfa) (ids : List Nat) (canonical : Canonical graph.states.length ids) :
    compiledAccept image graph ids = RustNfaSubset.accepting graph ids := by
  rw [compiledAccept, NfaAccept.checked_exact checked.accept, NfaAccept.expected,
    NfaAccept.ordered_of_pairwise ids canonical.1, ite_eq_left rfl]
  rfl

def compiledMethods (image : Array String) : MatchRelA4Matches.Methods where
  start := compiledStart image
  advance graph slots ids ch := compiledStep image graph slots ids (RustDebugChar.toChar ch)
  accept := compiledAccept image

theorem compiledMethods_agree {image : Array String} (checked : NfaChecks image)
    {resources : Resources} {graph : Nfa} (valid : NfaWF resources graph)
    (slots : Nat) (room : graph.states.length ≤ slots) :
    MatchRelC3Timed.CallsAgree (compiledMethods image) graph slots := by
  refine ⟨compiledStart_exact checked valid slots room, ?_, compiledAccept_exact checked graph⟩
  intro ids ch canonical
  simpa [compiledMethods] using compiledStep_exact checked valid slots room ids canonical (RustDebugChar.toChar ch)

end RegexRel.OneReader.TimedWorker
