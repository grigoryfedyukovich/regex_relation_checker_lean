import RegexRel.OneReader.UnsupportedReportCapture
import RegexRel.OneReader.BaseReport
import RegexRel.OneReader.FrontendErrors
import RegexRel.MatchRelA4Unsupported
namespace RegexRel.OneReader.UnsupportedReport
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchJSON (Settings)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private def loc (n : Nat) (path : List Step := []) : Loc := ⟨n,path⟩
private def arg (n : Nat) (path : List Step := []) : Arg := .at (loc n path)
private def assign (n : Nat) (rhs : Rhs) : Loc × Rhs := (loc n,rhs)
private def read_ (n : Nat) (a : Arg) : Loc × Rhs := assign n (.use a)
private def borrow (dest source : Nat) (path : List Step := []) : Loc × Rhs := assign dest (.ref (loc source path))
private def call (dest : Nat) (name : String) (args : List Arg) (next : Nat)
    (assignments : List (Loc × Rhs) := []) : Code :=
  ⟨assignments,.call (loc dest) name args next⟩
def code : List Code :=
  [call 9 "<dyn RelationBackend as RelationBackend>::name" [arg 6] 1,
   call 8 "<str as ToOwned>::to_owned" [arg 9] 2,
   call 11 "<dyn RelationBackend as RelationBackend>::version" [arg 6] 3,
   call 10 "<str as ToOwned>::to_owned" [arg 11] 4,
   call 13 "<dyn RelationBackend as RelationBackend>::orientation" [arg 6] 5,
   call 12 "<str as ToOwned>::to_owned" [arg 13] 6,
   call 18 "<str as ToOwned>::to_owned" [arg 19] 7
     [assign 14 (.make "None" []),assign 7 (.make "BackendInfo" [arg 8,arg 10,arg 12,arg 14]),
      assign 15 (.make "Unsupported" []),assign 16 (.make "None" []),read_ 19 (.str "RR_UNSUPPORTED")],
   call 20 "<std::string::String as Clone>::clone" [arg 21] 8 [borrow 21 3 [.field 1]],
   call 23 "<str as ToOwned>::to_owned" [arg 2] 9,
   call 25 "assumptions" [arg 4] 10
     [assign 22 (.make "Some" [arg 23]),assign 24 (.make "Some" [arg 3])],
   call 33 "Duration::as_millis" [arg 34] 11
     [assign 17 (.make "Diagnostic" [arg 18,arg 20,arg 22,arg 24,arg 25]),
      assign 27 (.make "None" []),read_ 28 (arg 4 [.deref,.field 1]),
      read_ 29 (arg 4 [.deref,.field 2]),read_ 30 (arg 4 [.deref,.field 0]),borrow 34 5],
   call 35 "<Timings as Default>::default" [] 12,
   call 36 "Timings::refresh_total" [arg 37] 13
     [assign 32 (.make "Timings" [arg 33,arg 35 [.field 1],arg 35 [.field 2],arg 35 [.field 3],
        arg 35 [.field 4],arg 35 [.field 5],arg 35 [.field 6]]),borrow 37 32],
   call 38 "semantics" [arg 4,arg 6] 14
     [read_ 31 (arg 32),assign 26 (.make "Statistics" [.nat 0,arg 27,.nat 0,.nat 0,
        arg 28,arg 29,arg 30,arg 31])],
   ⟨[assign 0 (.make "Report" [.str "1",.str "0.1.2",arg 7,arg 1,arg 15,arg 16,arg 17,arg 26,arg 38])],.ret⟩]
#guard body.lower == some code

def check (img : Array String) : Bool := body.check img && body.lower == some code &&
  ReportHelpers.defaultBody.check img && ReportHelpers.semanticsBody.check img &&
  BaseReport.refreshCapture.check img && Refresh.admitted Refresh.text && BaseReport.refreshLayout img

def failureValue (e : FrontendError) : Val :=
  FrontendErrors.error (.node (match e.kind with | .syntax => "Syntax" | .unsupported => "Unsupported") [])
    e.message e.location.start e.location.stop (BaseReport.optionValue .str e.hint)

def frame (query : Val) (input : String) (e : FrontendError) (cfg : Settings) (parse : Nat) : Store :=
  ((FrontendErrors.frame [query,.str input,failureValue e,.ref 45 [],.nat parse,BaseReport.backendToken]).set 45
      (BaseReport.configValue cfg))
def world (img : Array String) (r : Runtime) (enc : Value → Val) : World where
  tagNumber := (BaseReport.world img r enc).tagNumber
  const := (BaseReport.world img r enc).const
  call name args s :=
    if name = "<std::string::String as Clone>::clone" then
      match args with
      | [.ref root path] => do
        let .str v ← sub (s root) path | none
        return (.str v,s)
      | _ => none
    else (BaseReport.world img r enc).call name args s

def invoke (img : Array String) (r : Runtime) (enc : Value → Val) (s : Store) : Option Val :=
  if check img then (run (world img r enc) code 15 0 s).map (· 0) else none

def expected (r : Runtime) (enc : Value → Val) (query : Val) (input : String)
    (e : FrontendError) (cfg : Settings) (parse : Nat) : Val :=
  .node "Report" [.str "1",.str "0.1.2",
    .node "BackendInfo" [.str r.name,.str r.version,.str r.orientation,.node "None" []],
    query,.node "Unsupported" [],.node "None" [],
    .node "Diagnostic" [.str "RR_UNSUPPORTED",.str e.message,.node "Some" [.str input],
      .node "Some" [failureValue e],enc r.assumptions],
    .node "Statistics" [.nat 0,.node "None" [],.nat 0,.nat 0,.nat cfg.cap,.nat cfg.timeout,
      BaseReport.alphabetValue cfg.ascii,Refresh.timings parse 0 0 0 0 0 (.nat parse)],
    .node "Semantics" [.str "full_string",.str r.witnessOrder,.str "ascii_defined",.bool cfg.dotNewline,.bool false]]

private theorem storeReadSame (s : Store) (n : Nat) (v : Val) : s.set n v n = v := by simp [Store.set]
private theorem storeReadOther (s : Store) (n m : Nat) (v : Val) (other : m ≠ n) : s.set n v m = s m := by
  simp [Store.set,other]
private theorem runStep (w : World) (g : List Code) (fuel pc : Nat) (s : Store) (c : Code)
    (found : g[pc]? = some c) (live : c.last ≠ .ret) {result : Option (Nat × Store)}
    (moved : advance w c s = result) :
    run w g (fuel+1) pc s = result.bind fun (next,t) => run w g fuel next t := by
  rw [← moved]
  simp [run,found,live,advance,Option.bind_assoc]

private theorem cfgFields (cfg : Settings) :
    BaseReport.configModel (.node "Config" [.node (if cfg.ascii then "Ascii" else "Unicode") [],
      .nat cfg.cap,.nat cfg.timeout,.nat cfg.repeatBound,.bool cfg.dotNewline]) = some cfg :=
  BaseReport.configModel_value cfg

local macro "reportStep" : tactic => `(tactic|
  (rewrite [runStep]
   case found => rfl
   case live => decide
   case moved =>
     simp [advance,code,call,assign,read_,borrow,loc,arg,frame,FrontendErrors.frame,
       world,BaseReport.world,BaseReport.resolveConfig,BaseReport.configModel_value,cfgFields,
       BaseReport.configValue,BaseReport.alphabetValue,receiver,BaseReport.backendToken,
       failureValue,FrontendErrors.error,Refresh.timings,assignAll,Rhs.eval,Arg.eval,
       load,store,locate,walk,sub,put,storeReadSame,storeReadOther,End.next, *] <;> rfl
   simp only [Option.bind_none,Option.bind_some,Option.map_none,Option.map_some]))

/-- Complete actual body on a representable parse-time word. The report
preserves the original structured error, supplies zero counters, and calls
the checked timing and semantics bodies rather than assuming a report. -/
theorem exact (img : Array String) (gate : check img = true) (r : Runtime) (enc : Value → Val)
    (query : Val) (input : String) (e : FrontendError) (cfg : Settings) (parse : Nat)
    (fits : parse < 2^128) :
    invoke img r enc (frame query input e cfg parse) = some (expected r enc query input e cfg parse) := by
  have parts : body.check img = true ∧ (body.lower == some code) = true ∧
      ReportHelpers.defaultBody.check img = true ∧ ReportHelpers.semanticsBody.check img = true ∧
      BaseReport.refreshCapture.check img = true ∧ Refresh.admitted Refresh.text = true ∧
      BaseReport.refreshLayout img = true := by
    simpa only [check,Bool.and_eq_true,and_assoc] using gate
  obtain ⟨_,_,defaultOk,semOk,refreshOk,refreshTyped,_⟩ := parts
  have defaulted :
      ReportHelpers.defaultBody.invoke img
        (ReportHelpers.defaultWorld (MatchRelA4BaseReport.standardRuntime r)) BaseReport.scratch =
        some (Refresh.timings 0 0 0 0 0 0 (.nat 0)) := by
    rw [ReportHelpers.default_exact defaultOk,MatchRelA4BaseReport.default_timings_exact]
    rfl
  have sem :
      ReportHelpers.semanticsBody.invoke img (ReportHelpers.semanticsWorld r)
        (ReportHelpers.semanticsInput BaseReport.scratch cfg) =
      some (.node "Semantics" [.str "full_string",.str r.witnessOrder,.str "ascii_defined",
        .bool cfg.dotNewline,.bool false]) := by
    rw [ReportHelpers.semantics_exact semOk,MatchRelA4BaseReport.semantics_exact]
    rfl
  have refreshed : BaseReport.refreshValue img (Refresh.timings parse 0 0 0 0 0 (.nat 0)) =
      some (Refresh.timings parse 0 0 0 0 0 (.nat parse)) := by
    have totalFit : Refresh.total parse 0 0 0 0 0 < 340282366920938463463374607431768211456 := by
      simpa [Refresh.total,MatchJSON.sum,Refresh.limit_eq] using fits
    have ran := Refresh.exact (⟨fun _ => 0,fun _ => none,fun _ _ _ => none⟩ : World)
      BaseReport.scratch parse 0 0 0 0 0 (.nat 0) totalFit
    have seen := congrArg (Option.map Prod.snd) ran
    rw [BaseReport.refreshValue, if_pos refreshOk]
    change (Refresh.runTyped Refresh.text (⟨fun _ => 0,fun _ => none,fun _ _ _ => none⟩ : World)
      (Refresh.entered BaseReport.scratch (Refresh.timings parse 0 0 0 0 0 (.nat 0)))).map (· 17) = _
    rw [Refresh.runTyped_eq refreshTyped]
    simpa [Option.map_map,Function.comp_def,Refresh.total,MatchJSON.sum] using seen
  simp only [Refresh.timings] at defaulted refreshed
  simp only [invoke,gate,ite_true]
  iterate 14 reportStep
  simp [code,assign,loc,arg,frame,FrontendErrors.frame,run,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,
    sub,put,storeReadSame,storeReadOther,expected,Refresh.timings,BaseReport.alphabetValue,
    BaseReport.configValue,failureValue,FrontendErrors.error]

end RegexRel.OneReader.UnsupportedReport

namespace RegexRel.OneReader.UnsupportedReport
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchJSON (Settings)

def packHint : Value → Option Val
  | .absent => some (.node "None" [])
  | .row [.text s] => some (.node "Some" [.str s])
  | _ => none

def packFailure : Value → Option Val
  | .row [.text k,.text msg,.number start,.number stop,hint] => do
    let h ← packHint hint
    let kind ← if k == "syntax" then some "Syntax"
      else if k == "unsupported" then some "Unsupported" else none
    return FrontendErrors.error (.node kind []) msg start stop h
  | _ => none

/-- Translate the independently specified report representation, not the MIR
register contents, to the shared value layout. -/
def packOld (enc : Value → Val) : Value → Option Val
  | .row [.text schema,.text tool,.row [.text name,.text version,.text orientation,.absent],
      .query q,.status verdict,.absent,
      .row [.text id,.text message,.row [.text input],.row [failure],assumptions],
      .row [.number left,.absent,.number visited,.number generated,.number cap,.number timeout,.flag ascii,timings],
      semantics] => do
    let f ← packFailure failure
    let t ← ReportHelpers.timingValue timings
    let sem ← ReportHelpers.encodeSemantics semantics
    return .node "Report" [.str schema,.str tool,
      .node "BackendInfo" [.str name,.str version,.str orientation,.node "None" []],
      BaseReport.queryValue q,BaseReport.verdictValue verdict,.node "None" [],
      .node "Diagnostic" [.str id,.str message,.node "Some" [.str input],.node "Some" [f],enc assumptions],
      .node "Statistics" [.nat left,.node "None" [],.nat visited,.nat generated,.nat cap,.nat timeout,
         BaseReport.alphabetValue ascii,t],sem]
  | _ => none

theorem packFailure_exact (e : FrontendError) :
    packFailure e.toValue = some (failureValue e) := by
  rcases e with ⟨kind,msg,loc,hint⟩
  cases kind <;> cases hint <;> rfl

theorem packOld_expected (r : Runtime) (enc : Value → Val) (input : String) (e : FrontendError)
    (cfg : Settings) (parse : Nat) :
    packOld enc (MatchRelA4Unsupported.expectedUnsupported r input e cfg parse parse) =
      some (expected r enc (.node "Match" []) input e cfg parse) := by
  simp [packOld,MatchRelA4Unsupported.expectedUnsupported,MatchRelA4Unsupported.expectedDiagnostic,
    MatchRelA4Unsupported.earlyTimes,MatchRelA4BaseReport.expectedSemantics,packFailure_exact,
    ReportHelpers.timingValue,ReportHelpers.encodeSemantics,expected,BaseReport.queryValue,
    BaseReport.verdictValue,Refresh.timings]

theorem model_exact (img : Array String) (gate : check img = true) (r : Runtime) (enc : Value → Val)
    (input : String) (e : FrontendError) (cfg : Settings) (parse : Nat) (fits : parse < 2^128) :
    invoke img r enc (frame (.node "Match" []) input e cfg parse) =
      (MatchRelA4Unsupported.runUnsupported MatchRelA4Unsupported.pinnedUnsupported r input e cfg parse).bind
        (packOld enc) := by
  rw [exact img gate r enc _ input e cfg parse fits,MatchRelA4Unsupported.unsupported_report_exact]
  simp [Refresh.limit_eq] at fits
  simp [fits,packOld_expected]

end RegexRel.OneReader.UnsupportedReport
