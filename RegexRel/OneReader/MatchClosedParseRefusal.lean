import RegexRel.OneReader.MatchClosedWorld

namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open MatchSource (Samples)
open SourceMatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
    simp [advance,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,truth,
      dropArgs,finishDrop,callerInitial,MatchRoute.initial, $h,*]
    <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

/-- Actual parse-refusal branches in the same closed service table as
the successful frontend. Error kind comparison and report calls consume
the live refusal packet, and neither worker nor builder is reached. -/
theorem closedParseReturns {img : Array String} (errGate : errorLeafGate img = true)
    (unsupportedGate : UnsupportedReport.check img = true)
    (samples : Samples) (pb : PublicParserBudget) (cfg : NativeConfig) (form : ConfigForm)
    (r : Runtime) (enc : Value → Val) (parse build sf B R d bf : Nat) (fits : parse < 2^128)
    (s : Store) (owner : s 71 = graphWorkerBackend) (pattern subject : String)
    (e : FrontendError)
    (ran : checkedReportParse img pb cfg form (.str pattern) (form.packet cfg) =
      some (.node "Err" [FrontendErrors.encoded e])) :
    Returns (closedWorld img samples pb cfg form r enc parse build sf B R d bf) MatchRoute.coreCode 0
      (callerInitial (s.set 94 MatchParserRefusal.noWorker) cfg form pattern subject graphWorkerReceiver)
      (fun t => ((t 0,t 73),t 94) = ((MatchParserRefusal.expected r enc cfg parse e,s 73),MatchParserRefusal.noWorker)) := by
  let w := closedWorld img samples pb cfg form r enc parse build sf B R d bf
  have clockNow (t : Store) : w.call "Instant::now" [] t = some (.node "Instant" [],t) := rfl
  have clockElapsed (t : Store) : w.call "Instant::elapsed" [.ref 5 []] t = some (.nat parse,t) := rfl
  have promoted : w.const "analysis::analyze_match_with_backend::promoted[0]" = some (.ref 72 []) := rfl
  have errTag : w.tagNumber "Err" = 1 := rfl
  have parsedCall (t : Store) (config : t 70 = form.packet cfg) :
      w.call "parse" [.str pattern,.ref 70 []] t = some (.node "Err" [FrontendErrors.encoded e],t) :=
    MatchParserRefusal.callParse (externalWorld parse build) img pb cfg form r enc parse pattern t e config ran
  have kindCall (t : Store) (parsed : t 7 = .node "Err" [FrontendErrors.encoded e])
      (promotion : t 72 = .node "Unsupported" []) :
      w.call "<FrontendErrorKind as PartialEq>::eq" [.ref 7 [0,0],.ref 72 []] t =
        some (.bool (decide (e.kind = .unsupported)),t) :=
    MatchParserRefusal.callKind errGate (externalWorld parse build) pb cfg form r enc parse t e parsed promotion
  have intoCall (t : Store) :
      w.call "<FrontendError as Into<AnalyzeError>>::into" [FrontendErrors.encoded e] t =
        some (.node "Input" [FrontendErrors.encoded e],t) :=
    MatchParserRefusal.callInto errGate (externalWorld parse build) pb cfg form r enc parse t e
  have unsupportedCall (t : Store) (config : t 70 = form.packet cfg) (own : t 71 = .node "AutomataBackend" []) :
      w.call "unsupported_report" [.node "Match" [],.str "regex",FrontendErrors.encoded e,.ref 70 [],.nat parse,matchReceiver] t =
        some (UnsupportedReport.expected r enc (.node "Match" []) "regex" e cfg.settings parse,t) :=
    MatchParserRefusal.callUnsupported unsupportedGate (externalWorld parse build) pb cfg form r enc parse t e fits config own
  change Returns w MatchRoute.coreCode 0 _ _
  have own : s 71 = .node "AutomataBackend" [] := owner
  have recv : graphWorkerReceiver = matchReceiver := rfl
  go [clockNow]
  go [parsedCall]
  go [errTag]
  go [kindCall,promoted]
  by_cases kind : e.kind = .unsupported
  · go [kind]
    go [clockElapsed]
    refine Returns.back rfl (by simp) (by
      simp [advance,assignAll,Rhs.eval,End.next,Arg.eval,load,store,locate,walk,sub,put,callerInitial,MatchRoute.initial,recv]
      rw [unsupportedCall]
      all_goals first | rfl | simp [own]) ?_
    go []
    refine Returns.done rfl rfl rfl ?_
    simp [MatchParserRefusal.expected,callerInitial,MatchRoute.initial,kind]
  · go [kind]
    go [intoCall]
    go []
    refine Returns.done rfl rfl rfl ?_
    simp [MatchParserRefusal.expected,callerInitial,MatchRoute.initial,kind]

theorem closedParseRefusal {img : Array String} (parseGate : parserPublicGate img = true)
    (errGate : errorLeafGate img = true) (unsupportedGate : UnsupportedReport.check img = true)
    (samples : Samples) (cfg : NativeConfig) (form : ConfigForm) (r : Runtime) (enc : Value → Val)
    (parse build sf B R d bf : Nat) (fits : parse < 2^128)
    (s : Store) (owner : s 71 = graphWorkerBackend) (texts : List String) (scope : Scope.Canonical cfg texts)
    (pattern subject : String) (member : pattern ∈ texts) (e : FrontendError)
    (refusal : Guarded.parse cfg pattern = .error e) :
    ∃ pb, Returns (closedWorld img samples pb cfg form r enc parse build sf B R d bf) MatchRoute.coreCode 0
      (callerInitial (s.set 94 MatchParserRefusal.noWorker) cfg form pattern subject graphWorkerReceiver)
      (fun t => ((t 0,t 73),t 94) = ((MatchParserRefusal.expected r enc cfg parse e,s 73),MatchParserRefusal.noWorker)) := by
  obtain ⟨pb,ran⟩ := checkedReportParse_exact parseGate cfg form texts scope pattern member
  rw [refusal] at ran
  exact ⟨pb,closedParseReturns errGate unsupportedGate samples pb cfg form r enc parse build sf B R d bf
    fits s owner pattern subject e ran⟩

end RegexRel.OneReader.MatchSizeBuilderCalls
