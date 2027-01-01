import RegexRel.OneReader.RelationSingleRunTotal
import RegexRel.OneReader.RelationSingleTerminalModel

namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Side)
open RustNfaArena
open RustSearchInit (State)
open RustSearchDriver (Report Stop)
open RelationSearchCapture (singleCode)
open MatchReport (RawResult)
open SourceRelation.Checked
open SourceRelation
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def singleDriverPhases (svc : Services) (report : Report (.single g)) : MatchJSON.Phases :=
  match report.reason with
  | .found _ => productFoundPhases svc (svc.now 0) (report.after.observations+1)
  | _ => stoppedPhases svc (svc.now 0) (report.after.observations+1)

def singleTerminalRaw (profile : Side g) (svc : Services) (report : Report (.single g)) : RawResult :=
  AuxRoute.outcome (RustNfaBackend.project profile report) (singleDriverPhases svc report)

def SingleTerminalPost (raw : RawResult) (t : Store) : Prop :=
  ∃ i log drops slots, TerminalReturn raw i log drops slots t

private theorem single_stopped_common {img g svc cap deadline a cfgRest st s}
    (profile : Side g) (arm : ProductStopArm) (id : Nat) (suffix : List Scalar)
    (h : SingleCommon g st svc cap deadline a cfgRest s)
    (gate : RelationStopped.body.check img = true)
    (mono : ∀ i, svc.now 0 ≤ svc.now i) :
    Returns (proofWorld img (.single g) svc) singleCode arm.singlePreparation s
      (SingleTerminalPost (singleTerminalRaw profile svc ⟨arm.sourceReason id suffix,st⟩)) := by
  obtain ⟨log,j⟩ := h.clockLog
  obtain ⟨drops,d⟩ := h.dropLog
  have frame : SingleStoppedFrame g st (svc.now 0) (st.observations+1) log drops s :=
    ⟨h.state,h.started,h.cursor,j,d⟩
  obtain ⟨fuel,t,post,ran⟩ := singleStopped_source (img:=img) profile arm id suffix frame gate (mono _)
  refine ⟨fuel,t,?_,ran⟩
  cases arm <;> exact ⟨_,_,_,_,post⟩

theorem single_driver_terminal {img g svc cap deadline a cfgRest report s}
    (profile : Side g) (h : SingleTerminal g svc cap deadline a cfgRest report s)
    (stopped : RelationStopped.body.check img = true)
    (reconstruct : RelationReconstruct.body.check img = true)
    (_language : singleLanguageGate img = true)
    (enough : 4*report.after.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : ∀ i, svc.now 0 ≤ svc.now i)
    (monoExtract : ∀ i, svc.now i ≤ svc.now (i+1))
    (foundTag : ∀ word, report.reason = .found word →
      (RustNfaBackend.replayTag (.single g) profile word).map Rendering.tagName = some "in_language") :
    Returns (proofWorld img (.single g) svc) singleCode (singleStopPC report.reason) s
      (SingleTerminalPost (singleTerminalRaw profile svc report)) := by
  rcases report with ⟨reason,st⟩
  cases reason with
  | exhausted => exact single_stopped_common profile .exhausted 0 [] h.1 stopped mono
  | timeoutHead id => exact single_stopped_common profile .headTimeout id [] h.1 stopped mono
  | timeoutExpansion id suffix => exact single_stopped_common profile .expansionTimeout id suffix h.1 stopped mono
  | stateLimit id suffix => exact single_stopped_common profile .stateLimit id suffix h.1 stopped mono
  | found word =>
    obtain ⟨id,popped,_,witness⟩ := h.2
    obtain ⟨log,j⟩ := h.1.clockLog
    obtain ⟨drops,d⟩ := h.1.dropLog
    have frame : SingleFoundFrame g st id (svc.now 0) (st.observations+1) log drops s :=
      ⟨h.1.state,popped,h.1.started,h.1.cursor,j,d⟩
    rw [SourceRelation.Search.source_reconstruct_exact] at witness
    have eq := singleFoundResult_model profile svc st word (svc.now 0) (st.observations+1) (foundTag word rfl)
    obtain ⟨fuel,t,post,ran⟩ := singleFound_exact (img:=img) frame reconstruct witness enough (mono _) (monoExtract _)
    rw [eq] at post
    exact ⟨fuel,t,⟨_,_,_,_,post⟩,ran⟩

/-- The found tag follows from source search soundness, not from its MIR return. -/
theorem single_found_tag {g : Nfa} (profile : Side g) (cap deadline : Nat) (svc : Services)
    (positive : 0 < cap)
    (report : Report (.single g)) (word : List Scalar)
    (ran : SourceRelation.Search.run profile cap deadline (singleObservation svc) = some report)
    (found : report.reason = .found word) :
    (RustNfaBackend.replayTag (.single g) profile word).map Rendering.tagName = some "in_language" := by
  rw [SourceRelation.Search.run_exact _ _ _ _ positive] at ran
  obtain ⟨_,_,tag,_,_⟩ := RustSearchFound.run_found_minimum (query:=.single g) profile cap deadline
    (RustSearchResources.fanout (.single g)) (cap*RustSearchResources.fanout (.single g))
    (singleObservation svc) positive (Nat.le_refl _) (RustSearchResources.outgoing_bound (.single g)) report word ran found
  rw [RustNfaBackend.tag_replay_exact]
  change (if RustSearchMachine.semanticAccept g profile (RustSearchFound.queryEvaluation (.single g) profile word)
    then some RustSearchFound.RelationTag.accepted else none).isSome = true at tag
  change (if RustSearchMachine.semanticAccept g profile (RustSearchFound.queryEvaluation (.single g) profile word)
    then some RustSearchFound.RelationTag.accepted else none).map Rendering.tagName = some "in_language"
  split at tag <;> simp_all [Rendering.tagName]

end RegexRel.OneReader.RelationSearch
