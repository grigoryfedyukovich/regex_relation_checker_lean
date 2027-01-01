import RegexRel.OneReader.RelationProductTerminalModel
import RegexRel.OneReader.RelationSingleFoundExact
import RegexRel.OneReader.RelationSingleStoppedExact

/-! Singleton terminal packet linked to the original source report projection.
The graph, parent-chain and acceptance must be the actual reached values.
The scalar constant used by the compiled Found arm has its own capture gate. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query ProductQuery Profile Side)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (singleCode)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation
open RustSearchStorage (nodeAt)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def singleLanguageGate (img : Array String) : Bool :=
  img[64024]? == some "const IN_LANGUAGE: &str = const \"in_language\";"

theorem singleAdvance_component {g : Nfa} (profile : Side g) (word : List Scalar) (ids : List Nat) :
    RustSearchWitness.advance (query:=.single g) profile ids word = RustNfaStep.runFrom g profile.capacity word ids := by
  induction word generalizing ids with
  | nil => rfl
  | cons c cs ih => simp [RustSearchWitness.advance,RustSearchMachine.step,RustNfaStep.runFrom,ih]

theorem singleExecute_component {g : Nfa} (profile : Side g) (word : List Scalar) :
    RustSearchWitness.execute (.single g) profile word = RustNfaStep.runWord g profile.capacity word := by
  simp [RustSearchWitness.execute,RustSearchMachine.start,RustNfaStep.runWord,singleAdvance_component]

theorem single_replay_label {g : Nfa} (profile : Side g) (word : List Scalar) (ids : List Nat)
    (ran : RustSearchWitness.execute (.single g) profile word = some ids)
    (accept : RustNfaSubset.accepting g ids = some true) :
    (RustNfaBackend.replayTag (.single g) profile word).map Rendering.tagName = some "in_language" := by
  have actual := matches_of_run g profile.capacity word ids true (by simpa [singleExecute_component] using ran) accept
  rw [RustNfaBackend.replayTag,actual]
  rfl

theorem singleFoundResult_model {g : Nfa} (profile : Side g)
    (svc : Services) (st : State (.single g)) (word : List Scalar) (old i : Nat)
    (tag : (RustNfaBackend.replayTag (.single g) profile word).map Rendering.tagName = some "in_language") :
    singleFoundResult svc st word old i =
      AuxRoute.outcome (RustNfaBackend.project profile ⟨.found word,st⟩) (productFoundPhases svc old i) := by
  simp [singleFoundResult,productFoundRaw,AuxRoute.outcome,RustNfaBackend.project,productFoundPhases,tag]

theorem singleFound_source {img g svc st parent old i log drops s}
    (profile : Side g) (frame : SingleFoundFrame g st parent old i log drops s)
    (gate : RelationReconstruct.body.check img = true) (_language : singleLanguageGate img = true)
    (parents : RustSearchWitness.ParentWF st.store) (edges : RustSearchWitness.EdgesExact (.single g) profile st.store)
    (node : RustSearchStorage.Node (.single g)) (read : nodeAt st.store parent = some node)
    (accept : RustNfaSubset.accepting g node.key = some true)
    (enough : 4*st.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : old ≤ svc.now i) (monoExtract : svc.now (i+1) ≤ svc.now (i+2)) :
    ∃ word, RustSearchWitness.reconstruct st.store parent = some word ∧
      Returns (proofWorld img (.single g) svc) singleCode 21 s
      (TerminalReturn (AuxRoute.outcome (RustNfaBackend.project profile ⟨.found word,st⟩) (productFoundPhases svc old i))
        (i+3) (foundClockLog svc old i log) (drops++[directDrop s 17,directDrop s 14,directDrop s 8]) [17,14,8]) := by
  obtain ⟨word,reconstructed,ran⟩ := RustSearchWitness.reconstruct_path profile st.store parents edges parent node read
  have replay := single_replay_label profile word node.key ran accept
  have eq := singleFoundResult_model profile svc st word old i replay
  have actual := singleFound_exact frame gate reconstructed enough mono monoExtract
  rw [eq] at actual
  exact ⟨word,reconstructed,actual⟩

theorem singleStoppedResult_model {g : Nfa} (profile : Side g)
    (arm : ProductStopArm) (svc : Services) (st : State (.single g)) (old i id : Nat) (suffix : List Scalar) :
    singleStoppedResult arm svc st old i =
      AuxRoute.outcome (RustNfaBackend.project profile ⟨arm.sourceReason id suffix,st⟩) (stoppedPhases svc old i) := by
  cases arm <;> rfl

theorem singleStopped_source {img g svc st old i log drops s} (profile : Side g)
    (arm : ProductStopArm) (id : Nat) (suffix : List Scalar)
    (frame : SingleStoppedFrame g st old i log drops s)
    (gate : RelationStopped.body.check img = true) (mono : old ≤ svc.now i) :
    Returns (proofWorld img (.single g) svc) singleCode arm.singlePreparation s
      (TerminalReturn (AuxRoute.outcome (RustNfaBackend.project profile ⟨arm.sourceReason id suffix,st⟩) (stoppedPhases svc old i))
        (i+1) (log++[elapsedEvent old (svc.now i)]) (drops++arm.singleDropSlots.map (directDrop s)) arm.singleDropSlots) := by
  rw [← singleStoppedResult_model profile arm svc st old i id suffix]
  exact singleStopped_exact arm frame gate mono

end RegexRel.OneReader.RelationSearch
