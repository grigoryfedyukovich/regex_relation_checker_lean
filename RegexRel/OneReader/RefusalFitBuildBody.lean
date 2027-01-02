import RegexRel.OneReader.RefusalFitBuildShape

/-! The captured construction refusal body executes on the actual synchronous
stack packet. Its two drops contribute their resolved paths and pre-drop
values, and the returned report keeps the caller's query and counts. -/
namespace RegexRel.OneReader.RefusalFit

open BuildRefusalCapture
open MatchRelA4BaseReport (Runtime Value)
open BuilderErrorMessage (Kind message)
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

/-- Primitive operations and the two actual checked child bodies beneath
the construction refusal. The configuration and receiver are passed
through in the subordinate base report packet. -/
structure BuildBodyOps (w : World) (r : Runtime) (enc : Value → Val)
    (q : Val) (owner : Nat) (tail : List Val) (backend : Val) (a : BuildRefusal.Input) : Prop where
  tags : w.tagNumber (buildKindName a.kind) =
      BuildRefusal.errorNumber a.kind
  messageCall : ∀ s, w.call "NfaBuildError::message" [BuilderErrorMessage.tag a.kind] s = some (.str (message a.kind),s)
  baseCall : ∀ s, s owner = reportConfig a.config tail →
    w.call "base_report" (buildBasePacket q (.ref owner []) backend a) s =
    some (refusalReportValue r enc q a (.node "None" []) (enc r.selection),s)
  own : ∀ s, w.call "<str as ToOwned>::to_owned" [.str a.label] s = some (.str a.label,s)
  drop : ∀ s path value items, s privateRefusalLog = BuildRefusal.dropLog items → sub (s 18) path = some value →
    w.call "@drop" [.ref 18 path,value] s =
      some (.node "()" [],s.set privateRefusalLog (BuildRefusal.dropLog (items ++ [BuildRefusal.dropItem path value])))

def buildEntered (s : Store) (q config backend : Val) (a : BuildRefusal.Input) : Store :=
  ((((((((s.set 1 q).set 2 (.str a.label)).set 3 (BuilderErrorMessage.tag a.kind)).set 4
      (.node "" [.nat a.left,BaseReport.optionValue .nat a.right])).set 5 config).set 6
      (.node "" [.nat a.parseElapsed,.nat a.buildElapsed])).set 7 backend).set
      privateRefusalLog (BuildRefusal.dropLog []))

private def buildOutput (r : Runtime) (enc : Value → Val) (q config backend : Val)
    (a : BuildRefusal.Input) (s : Store) : Store :=
  let started := buildEntered s q config backend a
  let discr := started.set 11 (.nat (BuildRefusal.errorNumber a.kind))
  let status := BaseReport.statusValue (BuildRefusal.statusOf a.kind)
  let chosen := (discr.set (BuildRefusal.statusSlot a.kind) status).set 10
    (.node "" [.str (BuildRefusal.idOf a.kind),status])
  let prepared := ((((((chosen.set 8 (.str (BuildRefusal.idOf a.kind))).set 9 status).set 16
    (.node "None" [])).set 17 (.node "None" [])).set 15 (BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome)).set 19
      (.node "Unknown" [])).set 20 (.node "None" [])
  let msg := prepared.set 21 (.str (message a.kind))
  let call := (((msg.set 22 (.nat a.left)).set 23 (BaseReport.optionValue .nat a.right)).set 24
    (.nat a.parseElapsed)).set 25 (.nat a.buildElapsed)
  let prior := refusalReportValue r enc q a (.node "None" []) (enc r.selection)
  let label := Val.node "Some" [.str a.label]
  let withLabel := refusalReportValue r enc q a label (enc r.selection)
  let droppedLabel := refusalReportValue r enc q a .released (enc r.selection)
  let droppedSelection := refusalReportValue r enc q a label .released
  let report := refusalReportValue r enc q a label (.node "None" [])
  let ready := ((call.set 18 prior).set 27 (.str a.label)).set 26 label
  let oldLabel := (ready.set privateRefusalLog (BuildRefusal.dropLog
    [BuildRefusal.dropItem [6,2] (.node "None" [])])).set 18 droppedLabel
  let clearSelection := (oldLabel.set 18 withLabel).set 28 (.node "None" [])
  let reset := (clearSelection.set privateRefusalLog (BuildRefusal.expectedLog r enc)).set 18 droppedSelection
  (reset.set 18 report).set 0 report

private theorem buildOutput_private (r : Runtime) (enc : Value → Val) (q config backend : Val)
    (a : BuildRefusal.Input) (s : Store) {bound : Nat} (wide : privateRefusalLog < bound) :
    privateUpdate bound s (buildOutput r enc q config backend a s) := by
  intro i hi
  have clear (k : Nat) (small : k ≤ 198) : i ≠ k := by unfold privateRefusalLog at wide; omega
  rcases a with ⟨kind,label,left,right,cfg,parse,build⟩
  cases kind <;> simp [buildOutput,buildEntered,Store.set,clear,privateRefusalLog,BuildRefusal.statusSlot]

local macro "buildStep" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refusalStep [refusalCode,buildEntered,BuilderErrorMessage.tag,BuildRefusal.errorNumber,BuildRefusal.statusSlot,
    BuildRefusal.idOf,BuildRefusal.statusOf,BaseReport.statusValue,BaseReport.outcomeValue,BuildRefusal.baseArgs,BaseReport.optionValue,
    buildBasePacket,privateRefusalLog,BuildRefusal.dropLog,BuildRefusal.dropItem,refusalReportValue,
    BuildRefusal.shaped,$hs,*])

private theorem buildProgram {w : World} {r : Runtime} {enc : Value → Val} {q backend : Val}
    {a : BuildRefusal.Input} {owner : Nat} {tail : List Val}
    (ops : BuildBodyOps w r enc q owner tail backend a) (s : Store) (fuel : Nat)
    (outside : privateRefusalLog < owner) (held : s owner = reportConfig a.config tail) :
    run w refusalCode (fuel+8) 0 (buildEntered s q (.ref owner []) backend a) =
      some (buildOutput r enc q (.ref owner []) backend a s) := by
  obtain ⟨tags,msg,base,own,drop⟩ := ops
  have untouched (i : Nat) (lo : i ≤ privateRefusalLog) : owner ≠ i := by omega
  have readOwner (t : Store) (i : Nat) (v : Val) (bound : i ≤ privateRefusalLog) :
      t.set i v owner = t owner := store_other t (untouched i bound) v
  have dropFirst := fun t => drop t [6,2] (.node "None" []) []
  have dropSecond := fun t => drop t [2,3] (enc r.selection)
    [BuildRefusal.dropItem [6,2] (.node "None" [])]
  change 198 < owner at outside
  rcases a with ⟨kind,label,left,right,cfg,parse,build⟩
  cases kind
  all_goals
    simp [BuilderErrorMessage.tag,BuildRefusal.errorNumber,buildKindName] at tags msg
    simp [buildBasePacket,BuildRefusal.idOf,BuildRefusal.statusOf,BaseReport.statusValue,BaseReport.outcomeValue,
      BuildRefusal.baseArgs,BaseReport.optionValue] at base
    iterate 4
      buildStep [tags,msg,own]
    rw [base]
    rotate_left
    · repeat rw [store_other _ (by omega)]
      exact held
    simp only [Option.bind_some]
    buildStep [tags,msg,own]
    buildStep [tags,msg,own]
    rw [dropFirst]
    rotate_left
    · rfl
    · rfl
    simp [finishDrop,locate,walk,sub,put,store_same,store_other,
      BuildRefusal.dropLog,BuildRefusal.dropItem,privateRefusalLog]
    buildStep [tags,msg,own]
    rw [dropSecond]
    rotate_left
    · rfl
    · rfl
    simp [finishDrop,locate,walk,sub,put,store_same,store_other,
      BuildRefusal.dropLog,BuildRefusal.dropItem,privateRefusalLog]
    refusalRet [refusalCode,buildOutput,buildEntered,BuilderErrorMessage.tag,BuildRefusal.errorNumber,BuildRefusal.statusSlot,
      BuildRefusal.idOf,BuildRefusal.statusOf,BaseReport.statusValue,BaseReport.outcomeValue,BuildRefusal.baseArgs,BaseReport.optionValue,
      privateRefusalLog,BuildRefusal.dropLog,BuildRefusal.dropItem,BuildRefusal.expectedLog,refusalReportValue,
      BuildRefusal.shaped]

theorem build_body_exact {w : World} {r : Runtime} {enc : Value → Val} {q backend : Val}
    {a : BuildRefusal.Input} {owner : Nat} {tail : List Val}
    (ops : BuildBodyOps w r enc q owner tail backend a)
    (s : Store) {fuel bound : Nat} (funded : 8 ≤ fuel) (wide : privateRefusalLog < bound)
    (outside : bound ≤ owner) (held : s owner = reportConfig a.config tail) :
    ∃ out, run w refusalCode fuel 0 (buildEntered s q (.ref owner []) backend a) = some out ∧
      out 0 = refusalReportValue r enc q a (.node "Some" [.str a.label]) (.node "None" []) ∧
      out privateRefusalLog = BuildRefusal.expectedLog r enc ∧ privateUpdate bound s out := by
  obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le funded
  rw [e,Nat.add_comm 8]
  refine ⟨_,buildProgram ops s extra (by omega) held,rfl,?_,buildOutput_private r enc q (.ref owner []) backend a s wide⟩
  simp [buildOutput,privateRefusalLog,Store.set]

end RegexRel.OneReader.RefusalFit
