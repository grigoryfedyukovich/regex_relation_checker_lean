import RegexRel.OneReader.RelationProductFoundExact
import RegexRel.OneReader.RelationProductStoppedExact
import RegexRel.SourceRelation.Checked.AuxRoute

/-! The actual terminal packet is the older semantic driver's report
projection, including the classifier obtained from replay of the actual
parent chain, not a witness injected by a caller. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query ProductQuery Profile Side)
open RustNfaArena
open RustSearchInit (State)
open RelationSearchCapture (productCode)
open RegexRel.SourceRelation.Checked
open RegexRel.SourceRelation
open RustSearchStorage (nodeAt)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

theorem productAdvance_components {k : ProductQuery} {l r : Nfa} (a : Side l) (b : Side r)
    (word : List Scalar) (ls rs : List Nat) :
    RustSearchWitness.advance (query:=.product k l r) (a,b) (ls,rs) word = (do
      let x ← RustNfaStep.runFrom l a.capacity word ls
      let y ← RustNfaStep.runFrom r b.capacity word rs
      pure (x,y)) := by
  induction word generalizing ls rs with
  | nil => rfl
  | cons c cs ih =>
    cases hl : RustNfaStep.step l a.capacity ls c with
    | none => simp [RustSearchWitness.advance,RustSearchMachine.step,RustNfaStep.runFrom,hl]
    | some nextL =>
      cases hr : RustNfaStep.step r b.capacity rs c with
      | none =>
        simp [RustSearchWitness.advance,RustSearchMachine.step,RustNfaStep.runFrom,hl,hr]
      | some nextR =>
        simpa [RustSearchWitness.advance,RustSearchMachine.step,RustNfaStep.runFrom,hl,hr] using ih nextL nextR

theorem productExecute_components {k : ProductQuery} {l r : Nfa} (a : Side l) (b : Side r)
    (word : List Scalar) :
    RustSearchWitness.execute (.product k l r) (a,b) word = (do
      let x ← RustNfaStep.runWord l a.capacity word
      let y ← RustNfaStep.runWord r b.capacity word
      pure (x,y)) := by
  cases hl : RustNfaStep.startSubset l a.capacity with
  | none => simp [RustSearchWitness.execute,RustSearchMachine.start,RustNfaStep.runWord,hl]
  | some ls =>
    cases hr : RustNfaStep.startSubset r b.capacity with
    | none =>
      simp [RustSearchWitness.execute,RustSearchMachine.start,RustNfaStep.runWord,hl,hr]
    | some rs =>
      simpa [RustSearchWitness.execute,RustSearchMachine.start,RustNfaStep.runWord,hl,hr] using productAdvance_components (k:=k) a b word ls rs

theorem matches_of_run (g : Nfa) (cap : Nat) (word : List Scalar) (ids : List Nat) (flag : Bool)
    (ran : RustNfaStep.runWord g cap word = some ids)
    (accept : RustNfaSubset.accepting g ids = some flag) :
    RustNfaStep.«matches» g cap word = some flag := by
  have normal : RustNfaStep.«matches» g cap word = (RustNfaStep.runWord g cap word).bind (RustNfaSubset.accepting g) := by
    simp only [RustNfaStep.«matches»,RustNfaStep.runWord,RustNfaStep.early_exit_preserves_result,Option.bind_assoc]
  rw [normal,ran]
  exact accept

theorem classifier_replay_label {k : ProductQuery} {l r : Nfa} (profile : Profile (.product k l r))
    (word : List Scalar) (ls rs : List Nat) (x y : Bool)
    (ran : RustSearchWitness.execute (.product k l r) profile word = some (ls,rs))
    (left : RustNfaSubset.accepting l ls = some x) (right : RustNfaSubset.accepting r rs = some y) :
    (RustNfaBackend.replayTag (.product k l r) profile word).map Rendering.tagName = RelationClassifier.label k x y := by
  obtain ⟨a,b⟩ := profile
  rw [productExecute_components a b] at ran
  cases hl : RustNfaStep.runWord l a.capacity word with
  | none => simp [hl] at ran
  | some us =>
    cases hr : RustNfaStep.runWord r b.capacity word with
    | none => simp [hl,hr] at ran
    | some vs =>
      have both : us = ls ∧ vs = rs := by simpa [hl,hr] using ran
      obtain ⟨rfl,rfl⟩ := both
      have al := matches_of_run l a.capacity word us x hl left
      have ar := matches_of_run r b.capacity word vs y hr right
      rw [RustNfaBackend.replayTag,al,ar]
      cases k <;> cases x <;> cases y <;> rfl

def productFoundPhases (svc : Services) (old i : Nat) : MatchJSON.Phases :=
  ⟨0,0,(svc.now i-old)/1000000,(svc.now (i+2)-svc.now (i+1))/1000000,0⟩

theorem productFoundResult_model {k : ProductQuery} {l r : Nfa} (profile : Profile (.product k l r))
    (svc : Services) (st : State (.product k l r)) (word : List Scalar) (label : String) (old i : Nat)
    (tag : (RustNfaBackend.replayTag (.product k l r) profile word).map Rendering.tagName = some label) :
    productFoundResult svc st word label old i =
      AuxRoute.outcome (RustNfaBackend.project profile ⟨.found word,st⟩) (productFoundPhases svc old i) := by
  simp [productFoundResult,productFoundRaw,AuxRoute.outcome,RustNfaBackend.project,productFoundPhases,tag]

theorem productFound_source {img k l r svc st parent label old i log drops s}
    (profile : Profile (.product k l r)) (frame : ProductFoundFrame k l r st parent label old i log drops s)
    (gate : RelationReconstruct.body.check img = true)
    (parents : RustSearchWitness.ParentWF st.store) (edges : RustSearchWitness.EdgesExact (.product k l r) profile st.store)
    (node : RustSearchStorage.Node (.product k l r)) (read : nodeAt st.store parent = some node)
    (a b : Bool) (acceptL : RustNfaSubset.accepting l node.key.1 = some a)
    (acceptR : RustNfaSubset.accepting r node.key.2 = some b) (classified : RelationClassifier.label k a b = some label)
    (enough : 4*st.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : old ≤ svc.now i) (monoExtract : svc.now (i+1) ≤ svc.now (i+2)) :
    ∃ word, RustSearchWitness.reconstruct st.store parent = some word ∧
      Returns (proofWorld img (.product k l r) svc) productCode 26 s
      (TerminalReturn (AuxRoute.outcome (RustNfaBackend.project profile ⟨.found word,st⟩) (productFoundPhases svc old i))
        (i+3) (foundClockLog svc old i log) (drops++[directDrop s 20,directDrop s 17,directDrop s 11]) [20,17,11]) := by
  obtain ⟨word,reconstructed,ran⟩ := RustSearchWitness.reconstruct_path profile st.store parents edges parent node read
  have replay := classifier_replay_label profile word node.key.1 node.key.2 a b ran acceptL acceptR
  have eq := productFoundResult_model profile svc st word label old i (replay.trans classified)
  have actual := productFound_exact frame gate reconstructed enough mono monoExtract
  rw [eq] at actual
  exact ⟨word,reconstructed,actual⟩

def ProductStopArm.sourceReason (arm : ProductStopArm) (id : Nat) (suffix : List Scalar) : RustSearchDriver.Stop :=
  match arm with
  | .exhausted => .exhausted
  | .headTimeout => .timeoutHead id
  | .expansionTimeout => .timeoutExpansion id suffix
  | .stateLimit => .stateLimit id suffix

def stoppedPhases (svc : Services) (old i : Nat) : MatchJSON.Phases :=
  ⟨0,0,(svc.now i-old)/1000000,0,0⟩

theorem productStoppedResult_model {k : ProductQuery} {l r : Nfa} (profile : Profile (.product k l r))
    (arm : ProductStopArm) (svc : Services) (st : State (.product k l r)) (old i id : Nat) (suffix : List Scalar) :
    productStoppedResult arm svc st old i =
      AuxRoute.outcome (RustNfaBackend.project profile ⟨arm.sourceReason id suffix,st⟩) (stoppedPhases svc old i) := by
  cases arm <;> rfl

theorem productStopped_source {img k l r svc st old i log drops s} (profile : Profile (.product k l r))
    (arm : ProductStopArm) (id : Nat) (suffix : List Scalar)
    (frame : ProductStoppedFrame k l r st old i log drops s)
    (gate : RelationStopped.body.check img = true) (mono : old ≤ svc.now i) :
    Returns (proofWorld img (.product k l r) svc) productCode arm.preparation s
      (TerminalReturn (AuxRoute.outcome (RustNfaBackend.project profile ⟨arm.sourceReason id suffix,st⟩) (stoppedPhases svc old i))
        (i+1) (log++[elapsedEvent old (svc.now i)]) (drops++arm.dropSlots.map (directDrop s)) arm.dropSlots) := by
  rw [← productStoppedResult_model profile arm svc st old i id suffix]
  exact productStopped_exact arm frame gate mono

end RegexRel.OneReader.RelationSearch
