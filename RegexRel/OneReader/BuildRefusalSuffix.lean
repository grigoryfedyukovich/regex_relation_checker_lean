import RegexRel.OneReader.BuildRefusalPrefix

namespace RegexRel.OneReader.BuildRefusal
open BuildRefusalCapture
open MatchRelA4BaseReport (Runtime)
open MatchRelA4MatchReport (modelBase)
open BaseReport (OpaqueValue)
open BuilderErrorMessage (message)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Representation of the existing model record, with the two locally
updated fields exposed. The two actual drops are allowed to produce the
released marker, not to keep their old values live. -/
def shaped (r : Runtime) (enc : OpaqueValue) (a : Input) (label selection : Val) : Val :=
  let x := modelBase (baseArgs a)
  .node "Report" [.str "1",.str "0.1.2",
    .node "BackendInfo" [.str r.name,.str r.version,.str r.orientation,selection],
    .node "Match" [],.node "Unknown" [],.node "None" [],
    .node "Diagnostic" [.str (idOf a.kind),.str (message a.kind),label,.node "None" [],enc r.assumptions],
    .node "Statistics" [.nat a.left,BaseReport.optionValue .nat a.right,.nat 0,.nat 0,
      .nat a.config.cap,.nat a.config.timeout,BaseReport.alphabetValue a.config.ascii,
      Refresh.timings a.parseElapsed a.buildElapsed 0 0 0 0 (.nat x.total)],
    .node "Semantics" [.str "full_string",.str r.witnessOrder,.str "ascii_defined",.bool a.config.dotNewline,.bool false]]

theorem baseShaped (r : Runtime) (enc : OpaqueValue) (a : Input) :
    baseValue r enc a = shaped r enc a (.node "None" []) (enc r.selection) := rfl

theorem expectedShaped (r : Runtime) (enc : OpaqueValue) (a : Input) :
    expectedValue r enc a = some (shaped r enc a (.node "Some" [.str a.label]) (.node "None" [])) := rfl

theorem suffixRun (img : Array String) (r : Runtime) (enc : OpaqueValue) (s : Store) (a : Input) :
    (run (world img r enc) refusalCode 4 7 (reportFrame r enc s a)).map
      (fun t => (t 0,t dropSlot)) = (expectedValue r enc a).map (·,expectedLog r enc) := by
  let f := reportFrame r enc s a
  let b := f.set 27 (.str a.label)
  let bb := b.set 26 (.node "Some" [.str a.label])
  let c := (bb.set dropSlot (dropLog [dropItem [6,2] (.node "None" [])])).set 18
    (shaped r enc a .released (enc r.selection))
  let cc := (c.set 18 (shaped r enc a (.node "Some" [.str a.label]) (enc r.selection))).set 28 (.node "None" [])
  let d := (cc.set dropSlot (expectedLog r enc)).set 18 (shaped r enc a (.node "Some" [.str a.label]) .released)
  let e := (d.set 18 (shaped r enc a (.node "Some" [.str a.label]) (.node "None" []))).set 0
    (shaped r enc a (.node "Some" [.str a.label]) (.node "None" []))
  have h7 : advance (world img r enc) refusalCode[7] f = some (8,b) := by
    have hlabel : f 2 = .str a.label := by rcases a with ⟨k,l,left,right,cfg,p,z⟩; cases k <;> rfl
    change ((world img r enc).call "<str as ToOwned>::to_owned" [f 2] f).bind
      (fun (v,t) => some (8,t.set 27 v)) = _
    rw [hlabel]; rfl
  have h8 : advance (world img r enc) refusalCode[8] b = some (9,c) := by
    have old : bb 18 = baseValue r enc a := rfl
    have log : bb 74 = dropLog [] := by
      rcases a with ⟨k,l,left,right,cfg,p,z⟩; cases k <;> rfl
    change ((world img r enc).call "@drop" [.ref 18 [6,2],.node "None" []] bb).bind
      (finishDrop bb ⟨18,[.field 6,.field 2]⟩ 9) = _
    simp [world,appendDrop,log,finishDrop,locate,walk,sub,put,Store.set,dropSlot,c,dropLog,
      old,baseShaped,shaped]
  have h9 : advance (world img r enc) refusalCode[9] c = some (10,d) := by
    have hass : assignAll (world img r enc) c refusalCode[9].body = some cc := by
      simp [refusalCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        cc,c,bb,b,dropSlot,shaped]
    unfold advance; rw [hass]
    change ((world img r enc).call "@drop" [.ref 18 [2,3],enc r.selection] cc).bind
      (finishDrop cc ⟨18,[.field 2,.field 3]⟩ 10) = _
    simp [world,appendDrop,finishDrop,locate,walk,sub,put,Store.set,dropSlot,d,cc,c,dropLog,
      expectedLog,shaped]
  have h10 : assignAll (world img r enc) d refusalCode[10].body = some e := by
    simp [refusalCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      e,d,cc,c,dropSlot,shaped]
  rw [runStep 3 rfl (by decide) h7,runStep 2 rfl (by decide) h8,runStep 1 rfl (by decide) h9]
  simp only [run,show refusalCode[10]? = some refusalCode[10] from rfl,h10]
  change some (e 0,e dropSlot) = _
  rw [expectedShaped]
  simp [e,d,Store.set,dropSlot]

end RegexRel.OneReader.BuildRefusal
