import RegexRel.OneReader.RelationDispatchProductFromInit
import RegexRel.OneReader.RelationProductTerminalModel

/-! Compose the actual product initialization/driver with the original
found and all four stopped return and destructor paths. -/
namespace RegexRel.OneReader.RelationSearch
open RustSearchMachine (Query Key ProductQuery)
open RustNfaArena
open RustSearchDriver (Report Stop)
open RelationSearchCapture (productCode)
open MatchReport (RawResult)
open MatchSizeBuilderCalls (follow run_resume)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem productBetween_returns {w code p q s P Q} (firstPath : Between w code p q s P)
    (suffix : ∀ t, P t → Returns w code q t Q) : Returns w code p s Q := by
  obtain ⟨path,t,reached,h⟩ := firstPath
  obtain ⟨fuel,u,post,ran⟩ := suffix t h
  refine ⟨path.length+1+fuel,u,post,?_⟩
  intro k
  rw [show path.length+1+fuel+k = path.length+1+(fuel+k) by omega]
  rw [run_resume path p q (fuel+k) reached]
  exact ran k

def productDriverPhases (svc : Services) (report : Report (.product q l r)) : MatchJSON.Phases :=
  match report.reason with
  | .found _ => productFoundPhases svc (svc.now 0) (report.after.observations+1)
  | _ => stoppedPhases svc (svc.now 0) (report.after.observations+1)

def productTerminalRaw (profile : RustSearchMachine.Profile (.product q l r)) (svc : Services)
    (report : Report (.product q l r)) : RawResult :=
  SourceRelation.Checked.AuxRoute.outcome (RustNfaBackend.project profile report) (productDriverPhases svc report)

def ProductTerminalPost (raw : RawResult) (t : Store) : Prop :=
  ∃ i clock drops slots, TerminalReturn raw i clock drops slots t

private theorem product_stopped_from_common {img q l r svc cap deadline a cfgRest st s}
    (profile : RustSearchMachine.Profile (.product q l r))
    (arm : ProductStopArm) (id : Nat) (suffix : List Scalar)
    (h : ProductCommon q l r st svc cap deadline a cfgRest s)
    (gate : RelationStopped.body.check img = true)
    (mono : ∀ i, svc.now 0 ≤ svc.now i) :
    Returns (proofWorld img (.product q l r) svc) productCode arm.preparation s
      (ProductTerminalPost (productTerminalRaw profile svc ⟨arm.sourceReason id suffix,st⟩)) := by
  obtain ⟨log,j⟩ := h.clockLog
  obtain ⟨drops,d⟩ := h.dropLog
  have frame : ProductStoppedFrame q l r st (svc.now 0) (st.observations+1) log drops s :=
    ⟨h.state,h.started,h.cursor,j,d⟩
  obtain ⟨fuel,t,post,ran⟩ := productStopped_source (img:=img) profile arm id suffix frame gate (mono _)
  refine ⟨fuel,t,?_,ran⟩
  cases arm <;> exact ⟨_,_,_,_,post⟩

theorem product_driver_terminal {img q l r svc profile cap deadline a cfgRest report s}
    (h : ProductDriverExit q l r svc profile cap deadline a cfgRest report s)
    (stopped : RelationStopped.body.check img = true)
    (reconstruct : RelationReconstruct.body.check img = true)
    (enough : 4*report.after.store.nodes.length+4 ≤ svc.reconstructFuel)
    (mono : ∀ i, svc.now 0 ≤ svc.now i)
    (monoExtract : ∀ i, svc.now i ≤ svc.now (i+1)) :
    Returns (proofWorld img (.product q l r) svc) productCode (productDriverPC report.reason) s
      (ProductTerminalPost (productTerminalRaw profile svc report)) := by
  rcases report with ⟨reason,st⟩
  cases reason with
  | exhausted => exact product_stopped_from_common profile .exhausted 0 [] h.common stopped mono
  | timeoutHead id => exact product_stopped_from_common profile .headTimeout id [] h.common stopped mono
  | timeoutExpansion id suffix => exact product_stopped_from_common profile .expansionTimeout id suffix h.common stopped mono
  | stateLimit id suffix => exact product_stopped_from_common profile .stateLimit id suffix h.common stopped mono
  | found word =>
    obtain ⟨id,node,al,ar,label,fetched,witness,hl,hr,tag,popped,classed,ready⟩ := h.found
    obtain ⟨log,j⟩ := h.common.clockLog
    obtain ⟨drops,d⟩ := h.common.dropLog
    have frame : ProductFoundFrame q l r st id label (svc.now 0) (st.observations+1) log drops s :=
      ⟨h.common.state,popped,classed,h.common.started,h.common.cursor,j,d⟩
    obtain ⟨actual,source,ran⟩ := productFound_source (img:=img) profile frame reconstruct ready.parents ready.edges node fetched
      al ar hl hr tag enough (mono _) (monoExtract _)
    rw [SourceRelation.Search.source_reconstruct_exact] at witness
    have same : actual = word := Option.some.inj (source.symm.trans witness)
    subst actual
    obtain ⟨fuel,t,post,ran⟩ := ran
    exact ⟨fuel,t,⟨_,_,_,_,post⟩,ran⟩

end RegexRel.OneReader.RelationSearch
