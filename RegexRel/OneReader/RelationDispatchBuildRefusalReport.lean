import RegexRel.OneReader.RelationDispatchParserRefusalServices
import RegexRel.OneReader.BuilderErrorMessage
import RegexRel.OneReader.RelationBaseQuery

/-! Actual shared build-refusal constructor with arbitrary live relation
query and actual state counts. The report-local drops are recorded, and
the nested base_report runs its checked arbitrary-query interpreter. -/
namespace RegexRel.OneReader.RelationDispatch
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4MatchReport (modelBase)
open BuildRefusal
open BuildRefusalCapture
open BuilderErrorMessage (Kind message)
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
attribute [local simp] RelationFrontend.setSame RelationFrontend.setOther

def refusalQueryFrame (s : Store) (q : Val) (a : Input) : Store := (BuildRefusal.frame s a).set 1 q

def refusalQuerySelected (s : Store) (q : Val) (a : Input) : Store :=
  let t := (refusalQueryFrame s q a).set 11 (.nat (errorNumber a.kind))
  let u := t.set (statusSlot a.kind) (BaseReport.statusValue (statusOf a.kind))
  u.set 10 (.node "" [.str (idOf a.kind),BaseReport.statusValue (statusOf a.kind)])

def refusalQueryArgs (s : Store) (q : Val) (a : Input) : Store :=
  let t := ((refusalQuerySelected s q a).set 8 (.str (idOf a.kind))).set 9 (BaseReport.statusValue (statusOf a.kind))
  let u := ((t.set 16 (.node "None" [])).set 17 (.node "None" [])).set 15 (BaseReport.outcomeValue (baseArgs a).outcome)
  (u.set 19 (.node "Unknown" [])).set 20 (.node "None" [])

def refusalQueryPayload (s : Store) (q : Val) (a : Input) : Store :=
  (refusalQueryArgs s q a).set 21 (.str (message a.kind))

def refusalQueryBase (s : Store) (q : Val) (a : Input) : Store :=
  let t := ((refusalQueryPayload s q a).set 22 (.nat a.left)).set 23 (BaseReport.optionValue .nat a.right)
  (t.set 24 (.nat a.parseElapsed)).set 25 (.nat a.buildElapsed)

def relationRefusalShaped (r : Runtime) (enc : Value → Val) (q : Val) (a : Input) (label selection : Val) : Val :=
  let x := modelBase (baseArgs a)
  .node "Report" [.str "1",.str "0.1.2",
    .node "BackendInfo" [.str r.name,.str r.version,.str r.orientation,selection],
    q,.node "Unknown" [],.node "None" [],
    .node "Diagnostic" [.str (idOf a.kind),.str (message a.kind),label,.node "None" [],enc r.assumptions],
    .node "Statistics" [.nat a.left,BaseReport.optionValue .nat a.right,.nat 0,.nat 0,
      .nat a.config.cap,.nat a.config.timeout,BaseReport.alphabetValue a.config.ascii,
      Refresh.timings a.parseElapsed a.buildElapsed 0 0 0 0 (.nat x.total)],
    .node "Semantics" [.str "full_string",.str r.witnessOrder,.str "ascii_defined",
      .bool a.config.dotNewline,.bool false]]

def refusalQueryReport (r : Runtime) (enc : Value → Val) (s : Store) (q : Val) (a : Input) : Store :=
  (refusalQueryBase s q a).set 18 (relationRefusalShaped r enc q a (.node "None" []) (enc r.selection))

def relationBuildRefusal (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) (q : Val) (a : Input) : Option (Val × Val) := do
  guard (BuildRefusal.gate img)
  let g ← refusalRead
  let t ← run (ReportBackendMetadata.refusalWorld img r enc) g 8 0 (refusalQueryFrame s q a)
  return (t 0,t dropSlot)

structure BuildRefusalGates (img : Array String) : Prop where
  body : BuildRefusal.gate img = true
  assumptions : ReportAssumptions.gate img = true
  metadata : ReportBackendMetadata.Gates img

theorem refusal_query_prefix {img} (msgOk : BuilderErrorMessage.check img = true)
    (r : Runtime) (enc : Value → Val) (s : Store) (q : Val) (a : Input) (fuel : Nat) :
    run (ReportBackendMetadata.refusalWorld img r enc) refusalCode (fuel+3) 0 (refusalQueryFrame s q a) =
      run (ReportBackendMetadata.refusalWorld img r enc) refusalCode fuel 6 (refusalQueryPayload s q a) := by
  let w := ReportBackendMetadata.refusalWorld img r enc
  let t := (refusalQueryFrame s q a).set 11 (.nat (errorNumber a.kind))
  let picked := refusalQuerySelected s q a
  have h0 : advance w refusalCode[0] (refusalQueryFrame s q a) = some (branch a.kind,t) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have h1 : advance w (branchCode a.kind) t = some (5,picked) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have at1 : refusalCode[branch a.kind]? = some (branchCode a.kind) := by cases a.kind <;> rfl
  have live1 : (branchCode a.kind).last ≠ .ret := by cases a.kind <;> decide
  have h5 : advance w refusalCode[5] picked = some (6,refusalQueryPayload s q a) := by
    let prepared := refusalQueryArgs s q a
    have hass : assignAll w picked refusalCode[5].body = some prepared := by
      rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
    unfold advance
    rw [hass]
    have err : prepared 3 = BuilderErrorMessage.tag a.kind := by
      rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
    change ((BuilderErrorMessage.runMessage img (prepared 3)).bind (fun v => some (v,prepared))).bind
      (fun (v,t) => some (6,t.set 21 v)) = _
    rw [err,BuilderErrorMessage.exact msgOk]
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  rw [show fuel+3=(fuel+2)+1 by omega,BuildRefusal.runStep (fuel+2) rfl (by decide) h0,
    show fuel+2=(fuel+1)+1 by omega,BuildRefusal.runStep (fuel+1) at1 live1 h1,
    BuildRefusal.runStep fuel rfl (by decide) h5]

theorem refusal_query_base {img} (baseOk : BaseReport.admitted img = true)
    (cap : ReportAssumptions.gate img = true) (md : ReportBackendMetadata.Gates img)
    (r : Runtime) (enc : Value → Val) (s : Store) (q : Val) (a : Input)
    (fits : ReportBackendMetadata.Fits r enc)
    (fit : ReportAssumptions.WordFit a.config) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc a.config)
    (timing : a.parseElapsed+a.buildElapsed < 2^128) :
    advance (ReportBackendMetadata.refusalWorld img r enc) refusalCode[6] (refusalQueryPayload s q a) =
      some (7,refusalQueryReport r enc s q a) := by
  let w := ReportBackendMetadata.refusalWorld img r enc
  let b := refusalQueryBase s q a
  have hass : assignAll w (refusalQueryPayload s q a) refusalCode[6].body = some b := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have args : [b 1,b 19,b 20,b 8,b 21,b 22,b 23,b 15,b 5,b 24,b 25,b 7] =
      RelationBaseQuery.inputs q (baseArgs a) configRef := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have cfg : receiver b configRef = some (none,BaseReport.configValue a.config) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have widths : BaseReport.WordInputs (baseArgs a) := by
    change a.parseElapsed < 2^128 ∧ a.buildElapsed < 2^128 ∧ 0 < 2^128 ∧ 0 < 2^128
    exact ⟨by omega,by omega,by decide,by decide⟩
  have accepted : (modelBase (baseArgs a)).total < 340282366920938463463374607431768211456 := timing
  have nested : ReportBackendMetadata.baseInvokeArgs img r enc b (RelationBaseQuery.inputs q (baseArgs a) configRef) =
      some (relationRefusalShaped r enc q a (.node "None" []) (enc r.selection)) := by
    rw [ReportBackendMetadata.baseInvokeArgs_same md fits]
    simp only [ReportAssumptionsAdapter.baseInvokeArgs,RelationBaseQuery.input_exact (baseArgs a) q b configRef cfg,Option.bind_some]
    rw [ReportAssumptionsAdapter.baseInvoke_same baseOk cap fit runtime (RelationBaseQuery.config_kept q (baseArgs a)),
      RelationBaseQuery.exactQuery baseOk r enc q (baseArgs a) widths,if_pos accepted]
    rfl
  unfold advance
  rw [hass]
  change ((ReportBackendMetadata.baseInvokeArgs img r enc b [b 1,b 19,b 20,b 8,b 21,b 22,b 23,b 15,b 5,b 24,b 25,b 7]).map (·,b)).bind
    (fun (v,t) => some (7,t.set 18 v)) = _
  rw [args,nested]
  rfl

theorem refusal_query_suffix (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) (q : Val) (a : Input) :
    (run (ReportBackendMetadata.refusalWorld img r enc) refusalCode 4 7 (refusalQueryReport r enc s q a)).map
      (fun t => (t 0,t dropSlot)) =
      some (relationRefusalShaped r enc q a (.node "Some" [.str a.label]) (.node "None" []),expectedLog r enc) := by
  let w := ReportBackendMetadata.refusalWorld img r enc
  let f := refusalQueryReport r enc s q a
  let b := f.set 27 (.str a.label)
  let bb := b.set 26 (.node "Some" [.str a.label])
  let c := (bb.set dropSlot (dropLog [dropItem [6,2] (.node "None" [])])).set 18
    (relationRefusalShaped r enc q a .released (enc r.selection))
  let cc := (c.set 18 (relationRefusalShaped r enc q a (.node "Some" [.str a.label]) (enc r.selection))).set 28 (.node "None" [])
  let d := (cc.set dropSlot (expectedLog r enc)).set 18
    (relationRefusalShaped r enc q a (.node "Some" [.str a.label]) .released)
  let e := (d.set 18 (relationRefusalShaped r enc q a (.node "Some" [.str a.label]) (.node "None" []))).set 0
    (relationRefusalShaped r enc q a (.node "Some" [.str a.label]) (.node "None" []))
  have h7 : advance w refusalCode[7] f = some (8,b) := by
    rcases a with ⟨k,l,left,right,cfg,p,b⟩; cases k <;> rfl
  have h8 : advance w refusalCode[8] b = some (9,c) := by
    have old : bb 18 = relationRefusalShaped r enc q a (.node "None" []) (enc r.selection) := rfl
    have log : bb 74 = dropLog [] := by
      rcases a with ⟨k,l,left,right,cfg,p,z⟩; cases k <;> rfl
    change ((w.call "@drop" [.ref 18 [6,2],.node "None" []] bb).bind
      (finishDrop bb ⟨18,[.field 6,.field 2]⟩ 9)) = _
    simp [w,ReportBackendMetadata.refusalWorld,BuildRefusal.world,appendDrop,log,finishDrop,locate,walk,sub,put,
      Store.set,dropSlot,c,dropLog,old,relationRefusalShaped]
  have h9 : advance w refusalCode[9] c = some (10,d) := by
    have hass : assignAll w c refusalCode[9].body = some cc := by
      simp [refusalCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        cc,c,bb,b,dropSlot,relationRefusalShaped]
    unfold advance
    rw [hass]
    change ((w.call "@drop" [.ref 18 [2,3],enc r.selection] cc).bind
      (finishDrop cc ⟨18,[.field 2,.field 3]⟩ 10)) = _
    simp [w,ReportBackendMetadata.refusalWorld,BuildRefusal.world,appendDrop,finishDrop,locate,walk,sub,put,Store.set,
      dropSlot,d,cc,c,dropLog,expectedLog,relationRefusalShaped]
  have h10 : assignAll w d refusalCode[10].body = some e := by
    simp [refusalCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      e,d,cc,c,bb,b,dropSlot,relationRefusalShaped]
  rw [BuildRefusal.runStep 3 rfl (by decide) h7,BuildRefusal.runStep 2 rfl (by decide) h8,BuildRefusal.runStep 1 rfl (by decide) h9]
  simp only [run,show refusalCode[10]? = some refusalCode[10] from rfl,h10]
  change some (e 0,e dropSlot) = _
  simp [e,d,Store.set,dropSlot]

/-- Actual whole construction refusal, including all three kinds and
zero or two state counts. Both nested drops remain explicit. -/
theorem relation_build_refusal_exact {img}
    (gate : BuildRefusalGates img)
    (r : Runtime) (enc : Value → Val) (s : Store) (q : Val) (a : Input)
    (fits : ReportBackendMetadata.Fits r enc)
    (fit : ReportAssumptions.WordFit a.config) (runtime : ReportAssumptionsAdapter.RuntimeFits r enc a.config)
    (timing : a.parseElapsed+a.buildElapsed < 2^128) :
    relationBuildRefusal img r enc s q a =
      some (relationRefusalShaped r enc q a (.node "Some" [.str a.label]) (.node "None" []),expectedLog r enc) := by
  have ready := gate.body
  simp only [BuildRefusal.gate,Bool.and_eq_true] at ready
  obtain ⟨⟨bodyOk,msgOk⟩,baseOk⟩ := ready
  unfold relationBuildRefusal
  rw [gate.body,refusalLowered bodyOk]
  simp only [guard,ite_true,Option.bind_some]
  change (run _ refusalCode 8 0 (refusalQueryFrame s q a)).bind (fun t => some (t 0,t dropSlot)) = _
  have mapEq : ∀ v : Option Store, v.bind (fun t => some (t 0,t dropSlot)) = v.map (fun t => (t 0,t dropSlot)) := by intro v; cases v <;> rfl
  rw [mapEq,refusal_query_prefix msgOk r enc s q a 5]
  have advance := refusal_query_base baseOk gate.assumptions gate.metadata r enc s q a fits fit runtime timing
  rw [BuildRefusal.runStep 4 rfl (by decide) advance]
  exact refusal_query_suffix img r enc s q a

end RegexRel.OneReader.RelationDispatch
