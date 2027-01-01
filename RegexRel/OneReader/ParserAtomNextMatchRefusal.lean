import RegexRel.OneReader.ParserAtomNextUnsupportedCall
import RegexRel.OneReader.MatchRouteCode

namespace RegexRel.OneReader.MatchParserRefusal
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchRelA4BaseReport (Runtime Value)
open SourceMatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def noWorker : Val := .node "NoWorker" []
abbrev Observation := (Val × Val) × Val

/-- The parse-time observation is E3 clock service data. Other methods
are not called by either captured parse-failure branch. The arbitrary
fallback therefore does not supply a parser, diagnostic or report. -/
def clock (fallback : World) (parse : Nat) : World where
  tagNumber t := if t == "Err" || t == "Some" || t == "Break" then 1 else 0
  const n := if n = "analysis::analyze_match_with_backend::promoted[0]" then some (.ref 72 [])
    else fallback.const n
  call name args s :=
    match name,args with
    | "Instant::now",[] => some (.node "Instant" [],s)
    | "Instant::elapsed",[.ref 5 []] => some (.nat parse,s)
    | _,_ => fallback.call name args s

def world (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat) : World :=
  installUnsupportedCall
    (installReportErrorLeaves (installReportParser (clock fallback parse) img budget cfg form) img)
    img rt enc cfg form

def runCore (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val)
    (parse : Nat) (s : Store) (pattern subject : String) (fuel : Nat) : Option Observation := do
  guard (MatchRoute.check img)
  let code ← compile MatchRoute.coreText
  let t ← run (world fallback img budget cfg form rt enc parse) code fuel 0
    (MatchRoute.initial (s.set 94 noWorker) (.str pattern) (.str subject) (form.packet cfg) matchReceiver)
  return ((t 0,t 73),t 94)

def expected (rt : Runtime) (enc : Value → Val) (cfg : NativeConfig) (parse : Nat)
    (e : FrontendError) : Val :=
  if e.kind = .unsupported then
    .node "Ok" [UnsupportedReport.expected rt enc (.node "Match" []) "regex" e cfg.settings parse]
  else .node "Err" [.node "Input" [FrontendErrors.encoded e]]

@[simp] theorem tag (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat)
    (t : String) : (world fallback img budget cfg form rt enc parse).tagNumber t =
      (if t == "Err" || t == "Some" || t == "Break" then 1 else 0) := rfl

@[simp] theorem promoted (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat) :
    (world fallback img budget cfg form rt enc parse).const "analysis::analyze_match_with_backend::promoted[0]" =
      some (.ref 72 []) := rfl

@[simp] theorem clockNow (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat) (s : Store) :
    (world fallback img budget cfg form rt enc parse).call "Instant::now" [] s =
      some (.node "Instant" [],s) := rfl

@[simp] theorem clockElapsed (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat) (s : Store) :
    (world fallback img budget cfg form rt enc parse).call "Instant::elapsed" [.ref 5 []] s =
      some (.nat parse,s) := rfl

theorem callParse (fallback : World) (img : Array String) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat)
    (input : String) (s : Store) (e : FrontendError)
    (config : s 70 = form.packet cfg)
    (ran : checkedReportParse img budget cfg form (.str input) (form.packet cfg) =
      some (.node "Err" [FrontendErrors.encoded e])) :
    (world fallback img budget cfg form rt enc parse).call "parse" [.str input,.ref 70 []] s =
      some (.node "Err" [FrontendErrors.encoded e],s) := by
  simp [world,installUnsupportedCall,installReportErrorLeaves,installReportParser,config,ran]

theorem callKind {img : Array String} (gate : errorLeafGate img = true)
    (fallback : World) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat)
    (s : Store) (e : FrontendError)
    (fromParse : s 7 = .node "Err" [FrontendErrors.encoded e])
    (promotion : s 72 = .node "Unsupported" []) :
    (world fallback img budget cfg form rt enc parse).call "<FrontendErrorKind as PartialEq>::eq"
      [.ref 7 [0,0],.ref 72 []] s =
      some (.bool (decide (e.kind = .unsupported)),s) := by
  simp [world,installUnsupportedCall,installedKindEq_exact gate _ s e fromParse promotion]

theorem callInto {img : Array String} (gate : errorLeafGate img = true)
    (fallback : World) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat)
    (s : Store) (e : FrontendError) :
    (world fallback img budget cfg form rt enc parse).call "<FrontendError as Into<AnalyzeError>>::into"
      [FrontendErrors.encoded e] s =
      some (.node "Input" [FrontendErrors.encoded e],s) := by
  simp [world,installUnsupportedCall,installedErrorInto_exact gate _ s e]

theorem callUnsupported {img : Array String} (gate : UnsupportedReport.check img = true)
    (fallback : World) (budget : PublicParserBudget)
    (cfg : NativeConfig) (form : ConfigForm) (rt : Runtime) (enc : Value → Val) (parse : Nat)
    (s : Store) (e : FrontendError) (fits : parse < 2^128)
    (config : s 70 = form.packet cfg) (owner : s 71 = .node "AutomataBackend" []) :
    (world fallback img budget cfg form rt enc parse).call "unsupported_report"
      [.node "Match" [],.str "regex",FrontendErrors.encoded e,.ref 70 [],.nat parse,matchReceiver] s =
      some (UnsupportedReport.expected rt enc (.node "Match" []) "regex" e cfg.settings parse,s) :=
  installedUnsupported_exact gate _ rt enc cfg form e parse fits s config owner

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,MatchRoute.initial, $h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))
local macro "stop" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.done rfl rfl rfl ?_
   simp [MatchRoute.initial,$h,*]))

theorem returns {img : Array String} (errGate : errorLeafGate img = true)
    (unsupportedGate : UnsupportedReport.check img = true)
    (fallback : World) (budget : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (rt : Runtime) (enc : Value → Val) (parse : Nat) (fits : parse < 2^128)
    (s : Store) (owner : s 71 = .node "AutomataBackend" []) (pattern subject : String)
    (e : FrontendError)
    (ran : checkedReportParse img budget cfg form (.str pattern) (form.packet cfg) =
      some (.node "Err" [FrontendErrors.encoded e])) :
    Returns (world fallback img budget cfg form rt enc parse) MatchRoute.coreCode 0
      (MatchRoute.initial (s.set 94 noWorker) (.str pattern) (.str subject) (form.packet cfg) matchReceiver)
      (fun t => ((t 0,t 73),t 94) = ((expected rt enc cfg parse e,s 73),noWorker)) := by
  have parsedCall (t : Store) (config : t 70 = form.packet cfg) :=
    callParse fallback img budget cfg form rt enc parse pattern t e config ran
  have kindCall (t : Store) (parsed : t 7 = .node "Err" [FrontendErrors.encoded e])
      (promotion : t 72 = .node "Unsupported" []) :=
    callKind errGate fallback budget cfg form rt enc parse t e parsed promotion
  have unsupportedCall (t : Store) (config : t 70 = form.packet cfg)
      (owner : t 71 = .node "AutomataBackend" []) :=
    callUnsupported unsupportedGate fallback budget cfg form rt enc parse t e fits config owner
  go []
  go [parsedCall]
  go []
  go [kindCall]
  by_cases kind : e.kind = .unsupported
  · go [kind]
    go []
    refine Returns.back rfl (by simp) (by
      simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
        dropArgs,finishDrop,MatchRoute.initial]
      rw [unsupportedCall]
      all_goals first | rfl | simp [owner]) ?_
    go []
    stop [expected,kind]
  · go [kind]
    go [callInto errGate]
    go []
    stop [expected,kind]

/-- Captured Match core (pin 75947), complete early-return branches. The
only outcome premise is which case of the independent guarded parser
model holds. The captured parser actually computes that refusal; its
error value is passed to the captured equality, From, or unsupported
report bodies, in the original caller order. No size/build/worker
callback is reached. The conclusion retains the caller drop journal and
the NoWorker observation. -/
theorem exact {img : Array String} (coreGate : MatchRoute.check img = true)
    (parseGate : parserPublicGate img = true) (errGate : errorLeafGate img = true)
    (unsupportedGate : UnsupportedReport.check img = true)
    (fallback : World) (cfg : NativeConfig) (form : ConfigForm)
    (rt : Runtime) (enc : Value → Val) (parse : Nat) (fits : parse < 2^128)
    (s : Store) (owner : s 71 = .node "AutomataBackend" [])
    (texts : List String) (scope : Scope.Canonical cfg texts) (pattern subject : String)
    (member : pattern ∈ texts) (e : FrontendError) (refusal : Guarded.parse cfg pattern = .error e) :
    ∃ budget fuel, ∀ k,
      runCore fallback img budget cfg form rt enc parse s pattern subject (fuel+k) =
        some ((expected rt enc cfg parse e,s 73),noWorker) := by
  obtain ⟨budget,ran⟩ := checkedReportParse_exact parseGate cfg form texts scope pattern member
  rw [refusal] at ran
  change checkedReportParse _ _ _ _ _ _ = some (.node "Err" [FrontendErrors.encoded e]) at ran
  obtain ⟨fuel,t,post,exec⟩ := returns errGate unsupportedGate fallback budget cfg form rt enc parse fits s owner pattern subject e ran
  have checks := coreGate
  simp only [MatchRoute.check,Bool.and_eq_true,decide_eq_true_eq] at checks
  refine ⟨budget,fuel,fun k => ?_⟩
  unfold runCore
  rw [coreGate]
  rw [checks.2.1]
  change (run _ MatchRoute.coreCode (fuel+k) 0 _).bind (fun t => some ((t 0,t 73),t 94)) = _
  rw [exec k]
  exact congrArg some post

end RegexRel.OneReader.MatchParserRefusal
