import RegexRel.OneReader.RefusalFitBuildShape
import RegexRel.OneReader.RefusalFitUnsupportedBody

namespace RegexRel.OneReader.RefusalFit

open MatchRelA4BaseReport (Runtime Value)
open private BaseReport.loc BaseReport.arg BaseReport.assign BaseReport.read_ BaseReport.borrow
  BaseReport.call from RegexRel.OneReader.BaseReport

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def beforeBaseTimings (a : BuildRefusal.Input) : Val :=
  Refresh.timings a.parseElapsed a.buildElapsed 0 0 0 0 (.nat 0)

def finalBaseTimings (a : BuildRefusal.Input) : Val :=
  Refresh.timings a.parseElapsed a.buildElapsed 0 0 0 0 (.nat (a.parseElapsed+a.buildElapsed))

structure BaseOps (w : World) (r : Runtime) (enc : Value → Val)
    (owner : Nat) (tail : List Val) (backend : Val) (a : BuildRefusal.Input) : Prop where
  name : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::name" [backend] s = some (.str r.name,s)
  version : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::version" [backend] s = some (.str r.version,s)
  orientation : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::orientation" [backend] s = some (.str r.orientation,s)
  selection : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::orientation_selection" [backend] s =
    some (enc r.selection,s)
  own : ∀ s text, w.call "<str as ToOwned>::to_owned" [.str text] s = some (.str text,s)
  assumptions : ∀ s, s owner = reportConfig a.config tail →
    w.call "assumptions" [.ref owner []] s = some (enc r.assumptions,s)
  millis : ∀ s i n, s i = .nat n → w.call "Duration::as_millis" [.ref i []] s = some (.nat n,s)
  default : ∀ s, w.call "<Timings as Default>::default" [] s = some (timingInit 0,s)
  refresh : ∀ s, s 13 = beforeBaseTimings a →
    w.call "Timings::refresh_total" [.ref 13 []] s = some (.released,s.set 13 (finalBaseTimings a))
  semantics : ∀ s, s owner = reportConfig a.config tail →
    w.call "semantics" [.ref owner [],backend] s = some (reportSemantics r.witnessOrder a.config.dotNewline,s)
  drop : ∀ s, s 8 = BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome →
    w.call "@drop" [.ref 8 [],BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome] s = some (.node "()" [],s)

def baseEntered (s : Store) (q config backend : Val) (a : BuildRefusal.Input) : Store :=
  (((((((((((s.set 1 q).set 2 (.node "Unknown" [])).set 3 (.node "None" [])).set 4
      (.str (BuildRefusal.idOf a.kind))).set 5 (.str (BuilderErrorMessage.message a.kind))).set 6
      (.nat a.left)).set 7 (BaseReport.optionValue .nat a.right)).set 8
      (BaseReport.outcomeValue (BuildRefusal.baseArgs a).outcome)).set 9 config).set 10
      (.nat a.parseElapsed)).set 11 (.nat a.buildElapsed)).set 12 backend

private def baseOutput (s : Store) (r : Runtime) (enc : Value → Val) (q config backend : Val)
    (a : BuildRefusal.Input) : Store :=
  let entered := baseEntered s q config backend a
  let timing := finalBaseTimings a
  let untouched := (((((((entered.set 15 (.ref 10 [])).set 14 (.nat a.parseElapsed)).set 17 (.ref 11 [])).set 16
    (.nat a.buildElapsed)).set 18 (.nat 0)).set 19 (.nat 0)).set 20 (timingInit 0))
  let timed := ((((untouched.set 13 (beforeBaseTimings a)).set 22 (.ref 13 [])).set 13 timing).set 21 .released)
  let names := (((((timed.set 25 (.str r.name)).set 24 (.str r.name)).set 27 (.str r.version)).set 26
    (.str r.version)).set 29 (.str r.orientation)).set 28 (.str r.orientation)
  let info : Val := .node "BackendInfo" [.str r.name,.str r.version,.str r.orientation,enc r.selection]
  let payload := ((((((names.set 30 (enc r.selection)).set 23 info).set 32 (.str (BuildRefusal.idOf a.kind))).set
    33 (.str (BuilderErrorMessage.message a.kind))).set 34 (.node "None" [])).set 35 (.node "None" [])).set 36 (enc r.assumptions)
  let diag : Val := .node "Diagnostic" [.str (BuildRefusal.idOf a.kind),.str (BuilderErrorMessage.message a.kind),
    .node "None" [],.node "None" [],enc r.assumptions]
  let stats : Val := .node "Statistics" [.nat a.left,BaseReport.optionValue .nat a.right,.nat 0,.nat 0,
    .nat a.config.cap,.nat a.config.timeout,BaseReport.alphabetValue a.config.ascii,timing]
  let fields := ((((((payload.set 31 diag).set 38 (.nat 0)).set 39 (.nat 0)).set 40 (.nat a.config.cap)).set 41
    (.nat a.config.timeout)).set 42 (BaseReport.alphabetValue a.config.ascii)).set 43 timing
  ((((fields.set 37 stats).set 44 (reportSemantics r.witnessOrder a.config.dotNewline)).set 0
    (refusalReportValue r enc q a (.node "None" []) (enc r.selection))).set 8 .released)

private theorem baseOutput_private (s : Store) (r : Runtime) (enc : Value → Val) (q config backend : Val)
    (a : BuildRefusal.Input) {bound : Nat} (wide : 44 < bound) :
    privateUpdate bound s (baseOutput s r enc q config backend a) := by
  intro i hi
  have clear (k : Nat) (small : k ≤ 44) : i ≠ k := by omega
  simp [baseOutput,baseEntered,Store.set,clear]

local macro "baseStep" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refusalStep [BaseReport.body,BaseReport.loc,BaseReport.arg,BaseReport.assign,BaseReport.read_,BaseReport.borrow,
    BaseReport.call,baseEntered,reportConfig,timingInit,Refresh.timings,beforeBaseTimings,finalBaseTimings,
    BaseReport.outcomeValue,BuildRefusal.baseArgs,$hs,*])

private theorem baseProgram {w : World} {r : Runtime} {enc : Value → Val} {q backend : Val}
    {a : BuildRefusal.Input} {owner : Nat} {tail : List Val}
    (ops : BaseOps w r enc owner tail backend a) (s : Store) (fuel : Nat)
    (wide : 44 < owner) (held : s owner = reportConfig a.config tail) :
    run w BaseReport.body.code (fuel+17) 0 (baseEntered s q (.ref owner []) backend a) =
      some (baseOutput s r enc q (.ref owner []) backend a) := by
  obtain ⟨metadataFit,version,orientation,selection,own,assumes,millis,defaulted,refresh,sem,drop⟩ := ops
  simp [BaseReport.outcomeValue,BuildRefusal.baseArgs] at drop
  have nonlocals (i : Nat) (lo : i ≤ 44) : owner ≠ i := by omega
  have readOwner (t : Store) (i : Nat) (v : Val) (bound : i ≤ 44) :
      t.set i v owner = t owner := store_other t (nonlocals i bound) v
  iterate 4
    baseStep [metadataFit,version,orientation,selection,own,millis,defaulted,held,readOwner,nonlocals]
  rw [refresh]
  rotate_left
  · rfl
  simp only [Option.bind_some]
  iterate 10
    baseStep [metadataFit,version,orientation,selection,own,millis,defaulted,held,readOwner,nonlocals]
  rw [assumes]
  rotate_left
  · repeat rw [store_other _ (by omega)]
    exact held
  simp only [Option.bind_some]
  baseStep [metadataFit,version,orientation,selection,own,millis,defaulted,held,readOwner,nonlocals]
  rw [sem]
  rotate_left
  · repeat rw [store_other _ (by omega)]
    exact held
  simp only [Option.bind_some]
  baseStep [metadataFit,version,orientation,selection,own,millis,defaulted,held,readOwner,nonlocals]
  rw [drop]
  rotate_left
  · rfl
  simp [finishDrop,locate,walk,sub,put,store_same,store_other]
  refusalRet [BaseReport.body,baseOutput,baseEntered,timingInit,Refresh.timings,finalBaseTimings,beforeBaseTimings,
    refusalReportValue,BuildRefusal.shaped,reportSemantics,MatchRelA4MatchReport.modelBase,BuildRefusal.baseArgs,MatchReport.basePhases,MatchJSON.sum,BaseReport.outcomeValue,BaseReport.alphabetValue]

theorem base_body_exact {w : World} {r : Runtime} {enc : Value → Val} {q backend : Val}
    {a : BuildRefusal.Input} {owner : Nat} {tail : List Val}
    (ops : BaseOps w r enc owner tail backend a) (s : Store) {fuel bound : Nat}
    (funded : 17 ≤ fuel) (wide : 44 < bound) (outside : bound ≤ owner)
    (held : s owner = reportConfig a.config tail) :
    ∃ out, run w BaseReport.body.code fuel 0 (baseEntered s q (.ref owner []) backend a) = some out ∧
      out 0 = refusalReportValue r enc q a (.node "None" []) (enc r.selection) ∧
      privateUpdate bound s out := by
  obtain ⟨extra,e⟩ := Nat.exists_eq_add_of_le funded
  rw [e,Nat.add_comm 17]
  exact ⟨_,baseProgram ops s extra (by omega) held,rfl,baseOutput_private s r enc q (.ref owner []) backend a wide⟩

end RegexRel.OneReader.RefusalFit
