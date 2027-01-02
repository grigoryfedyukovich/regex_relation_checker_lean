import RegexRel.OneReader.RefusalFitConfig
import RegexRel.OneReader.UnsupportedReport
import Batteries.Tactic.OpenPrivate

/-! Direct execution of the captured unsupported constructor with its live
borrowed configuration and backend. This covers both Config layouts. -/
namespace RegexRel.OneReader.RefusalFit

open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open MatchJSON (Settings)
open private UnsupportedReport.loc UnsupportedReport.arg UnsupportedReport.assign
  UnsupportedReport.read_ UnsupportedReport.borrow UnsupportedReport.call
  from RegexRel.OneReader.UnsupportedReport

set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

def timingInit (parse : Nat) : Val := Refresh.timings parse 0 0 0 0 0 (.nat 0)

def reportSemantics (order : String) (dots : Bool) : Val :=
  .node "Semantics" [.str "full_string",.str order,.str "ascii_defined",.bool dots,.bool false]

/-- Contracts at the individual operations executed by the captured report.
None of the operations supplies an unsupported report or a final caller. -/
structure UnsupportedOps (w : World) (r : Runtime) (enc : Value → Val)
    (cfg : Settings) (configOwner : Nat) (configTail : List Val) (backend : Val) (parse : Nat) : Prop where
  name : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::name" [backend] s = some (.str r.name,s)
  version : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::version" [backend] s = some (.str r.version,s)
  orientation : ∀ s, w.call "<dyn RelationBackend as RelationBackend>::orientation" [backend] s = some (.str r.orientation,s)
  own : ∀ s text, w.call "<str as ToOwned>::to_owned" [.str text] s = some (.str text,s)
  clone : ∀ s text, sub (s 3) [1] = some (.str text) →
    w.call "<std::string::String as Clone>::clone" [.ref 3 [1]] s = some (.str text,s)
  assumptions : ∀ s, s configOwner = reportConfig cfg configTail →
    w.call "assumptions" [.ref configOwner []] s = some (enc r.assumptions,s)
  millis : ∀ s, s 5 = .nat parse →
    w.call "Duration::as_millis" [.ref 5 []] s = some (.nat parse,s)
  default : ∀ s, w.call "<Timings as Default>::default" [] s = some (timingInit 0,s)
  refresh : ∀ s, s 32 = timingInit parse →
    w.call "Timings::refresh_total" [.ref 32 []] s =
      some (.released,s.set 32 (Refresh.timings parse 0 0 0 0 0 (.nat parse)))
  semantics : ∀ s, s configOwner = reportConfig cfg configTail →
    w.call "semantics" [.ref configOwner [],backend] s = some (reportSemantics r.witnessOrder cfg.dotNewline,s)

def unsupportedEntered (s : Store) (q : Val) (label : String) (e : FrontendError)
    (owner : Nat) (backend : Val) (parse : Nat) : Store :=
  (((((s.set 1 q).set 2 (.str label)).set 3 (UnsupportedReport.failureValue e)).set 4
    (.ref owner [])).set 5 (.nat parse)).set 6 backend

private def unsupportedOutput (s : Store) (r : Runtime) (enc : Value → Val) (q : Val) (label : String)
    (e : FrontendError) (cfg : Settings) (owner : Nat) (backend : Val) (parse : Nat) : Store :=
  let entered := unsupportedEntered s q label e owner backend parse
  let names := (((((entered.set 9 (.str r.name)).set 8 (.str r.name)).set 11 (.str r.version)).set 10
    (.str r.version)).set 13 (.str r.orientation)).set 12 (.str r.orientation)
  let info : Val := .node "BackendInfo" [.str r.name,.str r.version,.str r.orientation,.node "None" []]
  let metadataFit := (((((names.set 14 (.node "None" [])).set 7 info).set 15 (.node "Unsupported" [])).set 16
    (.node "None" [])).set 19 (.str "RR_UNSUPPORTED")).set 18 (.str "RR_UNSUPPORTED")
  let tostring := (((metadataFit.set 21 (.ref 3 [1])).set 20 (.str e.message)).set 23 (.str label)).set 22
    (.node "Some" [.str label])
  let assumptions := (tostring.set 24 (.node "Some" [UnsupportedReport.failureValue e])).set 25
    (enc r.assumptions)
  let diagnostic : Val := .node "Diagnostic" [.str "RR_UNSUPPORTED",.str e.message,.node "Some" [.str label],
    .node "Some" [UnsupportedReport.failureValue e],enc r.assumptions]
  let fields := (((((assumptions.set 17 diagnostic).set 27 (.node "None" [])).set 28 (.nat cfg.cap)).set 29
    (.nat cfg.timeout)).set 30 (BaseReport.alphabetValue cfg.ascii)).set 34 (.ref 5 [])
  let timing := Refresh.timings parse 0 0 0 0 0 (.nat parse)
  let provided := ((fields.set 33 (.nat parse)).set 35 (timingInit 0)).set 32 (timingInit parse)
  let phase := ((provided.set 37 (.ref 32 [])).set 32 timing).set 36 .released
  let stats : Val := .node "Statistics" [.nat 0,.node "None" [],.nat 0,.nat 0,.nat cfg.cap,.nat cfg.timeout,
    BaseReport.alphabetValue cfg.ascii,timing]
  ((((phase.set 31 timing).set 26 stats).set 38
    (reportSemantics r.witnessOrder cfg.dotNewline)).set 0
      (UnsupportedReport.expected r enc q label e cfg parse))

private theorem unsupportedOutput_private (s : Store) (r : Runtime) (enc : Value → Val)
    (q : Val) (label : String) (e : FrontendError) (cfg : Settings) (owner : Nat) (backend : Val)
    (parse : Nat) {bound : Nat} (wide : 38 < bound) :
    privateUpdate bound s (unsupportedOutput s r enc q label e cfg owner backend parse) := by
  intro i hi
  have clear (k : Nat) (small : k ≤ 38) : i ≠ k := by omega
  simp [unsupportedOutput,unsupportedEntered,Store.set,clear]

local macro "unsupportedStep" : tactic => `(tactic|
  (rw [step_bind]
   case block => rfl
   case nonret => decide
   simp (config := { maxDischargeDepth := 10 }) [
    advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,store_same,store_other,
    UnsupportedReport.code,UnsupportedReport.loc,UnsupportedReport.arg,UnsupportedReport.assign,
    UnsupportedReport.read_,UnsupportedReport.borrow,UnsupportedReport.call,unsupportedEntered,
    reportConfig,timingInit,Refresh.timings, *]))

private theorem unsupported_program {w : World} {r : Runtime} {enc : Value → Val} {cfg : Settings}
    {owner : Nat} {tail : List Val} {backend : Val} {parse : Nat}
    (ops : UnsupportedOps w r enc cfg owner tail backend parse)
    (s : Store) (q : Val) (label : String) (e : FrontendError) (fuel : Nat)
    (wide : 38 < owner) (config : s owner = reportConfig cfg tail) :
    run w UnsupportedReport.code (fuel+15) 0 (unsupportedEntered s q label e owner backend parse) =
      some (unsupportedOutput s r enc q label e cfg owner backend parse) := by
  obtain ⟨metaName,version,orientation,own,clone,assumptions,millis,defaulted,refresh,semantics⟩ := ops
  have nonlocals (i : Nat) (lower : i ≤ 38) : owner ≠ i := by omega
  have readOwner (t : Store) (i : Nat) (v : Val) (bound : i ≤ 38) :
      t.set i v owner = t owner := store_other t (nonlocals i bound) v
  have atMessage (s' : Store) (known : s' 3 = UnsupportedReport.failureValue e) :
      w.call "<std::string::String as Clone>::clone" [.ref 3 [1]] s' = some (.str e.message,s') := by
    apply clone
    rw [known]
    rfl
  iterate 10
    unsupportedStep
  rw [assumptions]
  rotate_left
  · repeat rw [store_other _ (by omega)]
    exact config
  simp only [Option.bind_some]
  unsupportedStep
  unsupportedStep
  unsupportedStep
  rw [refresh]
  rotate_left
  · rfl
  simp only [Option.bind_some]
  unsupportedStep
  rw [semantics]
  rotate_left
  · repeat rw [store_other _ (by omega)]
    exact config
  simp only [Option.bind_some]
  refusalRet [UnsupportedReport.code,UnsupportedReport.loc,UnsupportedReport.arg,UnsupportedReport.assign,UnsupportedReport.read_,UnsupportedReport.borrow,UnsupportedReport.call,unsupportedEntered,
    unsupportedOutput,timingInit,reportSemantics,UnsupportedReport.expected,Refresh.timings,BaseReport.alphabetValue]

theorem unsupported_body_exact {w : World} {r : Runtime} {enc : Value → Val} {cfg : Settings}
    {owner : Nat} {tail : List Val} {backend : Val} {parse : Nat}
    (ops : UnsupportedOps w r enc cfg owner tail backend parse)
    (s : Store) (q : Val) (label : String) (e : FrontendError) {fuel bound : Nat}
    (enough : 15 ≤ fuel) (wide : 38 < bound) (outside : bound ≤ owner)
    (config : s owner = reportConfig cfg tail) :
    ∃ out, run w UnsupportedReport.code fuel 0 (unsupportedEntered s q label e owner backend parse) = some out ∧
      out 0 = UnsupportedReport.expected r enc q label e cfg parse ∧ privateUpdate bound s out := by
  obtain ⟨extra,fuelEq⟩ := Nat.exists_eq_add_of_le enough
  rw [fuelEq,Nat.add_comm 15]
  exact ⟨_,unsupported_program ops s q label e extra (by omega) config,rfl,
    unsupportedOutput_private s r enc q label e cfg owner backend parse wide⟩

end RegexRel.OneReader.RefusalFit
