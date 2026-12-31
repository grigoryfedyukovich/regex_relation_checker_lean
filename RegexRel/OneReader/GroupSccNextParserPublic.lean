import RegexRel.OneReader.GroupSccNextParserInner
import RegexRel.OneReader.ParserAtomNextAnchorWidth
import RegexRel.OneReader.GroupDepthModel

namespace RegexRel.OneReader.ParserOuter
open RustParserStream
open RustParserRecursive (Parsed)
open MatchRelA4Unsupported (FrontendError rejectionError)
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def publicParserValue : Except FrontendError Parsed → Val
  | .ok x => okVal (ParserGroup.modelValue x.expr)
  | .error e => errVal (FrontendErrors.encoded e)

def sitePublic (r : ParserSites.Result Parsed) : Val :=
  publicParserValue (r.mapError fun f => rejectionError f.report)

theorem mapDefault_raw {img : Array String} (gate : FrontendErrors.defaultHintCheck img = true)
    (r : ParserSites.Result Parsed) :
    ∃ dropped, mapDefault img (rawParserValue r) = some (sitePublic r,dropped) := by
  cases r with
  | ok x => exact ⟨none,rfl⟩
  | error fault =>
    cases report : fault.report with
    | invalid issue =>
      rcases issue with ⟨loc,msg,advice⟩
      by_cases general : advice = .general
      · subst advice
        exact ⟨some FrontendErrors.absent,by
          simp [rawParserValue,sitePublic,publicParserValue,report,Brace.rawError,Decimal.syntaxValue,
            mapDefault,errVal,FrontendErrors.default_missing gate,FrontendErrors.encoded,FrontendErrors.kindVal,
            FrontendErrors.hintVal,rejectionError,MatchRelA4Unsupported.ofSyntax,MatchRelA4Unsupported.withHint,
            MatchRelA4Unsupported.captured_frontend_new,MatchCLI.help,MatchCLI.fallback,FrontendErrors.defaultText]
          exact FrontendErrors.default_missing gate _ _ _ _⟩
      · exact ⟨some .released,by
          simp [rawParserValue,sitePublic,publicParserValue,report,Brace.rawError,Decimal.syntaxValue,general,
            mapDefault,errVal,FrontendErrors.default_present gate,FrontendErrors.encoded,FrontendErrors.kindVal,
            FrontendErrors.hintVal,rejectionError,MatchRelA4Unsupported.ofSyntax,MatchRelA4Unsupported.withHint,
            MatchRelA4Unsupported.captured_frontend_new]
          exact FrontendErrors.default_present gate _ _ _ _ _⟩
    | declined issue =>
      rcases issue with ⟨msg,loc,tip⟩
      by_cases general : tip = .general
      · subst tip
        exact ⟨some FrontendErrors.absent,by
          simp [rawParserValue,sitePublic,publicParserValue,report,Brace.rawError,
            mapDefault,errVal,FrontendErrors.default_missing gate,FrontendErrors.encoded,FrontendErrors.kindVal,
            FrontendErrors.hintVal,rejectionError,MatchRelA4Unsupported.ofIssue,MatchRelA4Unsupported.withHint,
            MatchRelA4Unsupported.captured_frontend_new,MatchCLI.hint,MatchCLI.fallback,FrontendErrors.defaultText]⟩
      · exact ⟨some .released,by
          simp [rawParserValue,sitePublic,publicParserValue,report,Brace.rawError,general,
            mapDefault,errVal,FrontendErrors.default_present gate,FrontendErrors.encoded,FrontendErrors.kindVal,
            FrontendErrors.hintVal,rejectionError,MatchRelA4Unsupported.ofIssue,MatchRelA4Unsupported.withHint,
            MatchRelA4Unsupported.captured_frontend_new]⟩

/-- The parser-owned native fields are encoded in their captured Config order.
The actual brace callback's limit is the same native repeatLimit that
appears in Config; the policy word maximum is fixed by the pinned route. -/
def nativeParserCfg (cfg : NativeConfig) (rest : List Val) : Val :=
  ParserAtomLeaves.leafCfg cfg.policy.alphabet (.nat cfg.cap.toNat) (.nat cfg.deadline.toNat)
    (.nat cfg.policy.maxRepeat) cfg.policy.dotMatchesNewline rest

/-- Every representable native parser invocation, success or refusal,
through the actual public wrapper, nesting guard, recursive SCC, trailing
check, anchor checker and default-hint code, agrees with the pre-existing
Guarded.parse model. No abstract first-party result remains. The budget
schedule and all other witnesses are interpreter fuel only. -/
theorem rankedPublic_exact {img : Array String}
    (parseReady : parseGate img = true) (innerReady : innerGate img = true)
    (sccReady : ParserGroup.sccCheck img = true)
    (outerOK : AnchorReader.validateCheck img = true) (innerOK : AnchorReader.nestedCheck img = true)
    (newOK : FrontendErrors.newCheck img = true) (unsupportedOK : FrontendErrors.unsupportedCheck img = true)
    (cfg : NativeConfig) (input : String) (rest : List Val)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) :
    ∃ schedule projectFuel anchorBlocks anchorDepth innerFuel guardFuel, ∀ extra, ∃ blocks, ∀ k,
      runParse img (guardFuel+extra) (blocks+k)
        (innerValue img innerFuel (rankedAlt img cfg.policy schedule (4*input.toList.length+5))
          (runAnchorValue img projectFuel anchorBlocks anchorDepth))
        input (nativeParserCfg cfg rest) = some (publicParserValue (Guarded.parse cfg input)) := by
  let p := cfg.policy
  let valueCfg := nativeParserCfg cfg rest
  let depth := 4*input.toList.length+5
  have word : p.wordMax = Decimal.maximum := rfl
  have defaultOK := (Bool.and_eq_true_iff.mp parseReady).2
  have guardModel : GroupDepth.scan GroupDepth.initial 0 input.toList = GroupDepth.encodeResult (Nesting.scan input) :=
    GroupDepth.scan_model Nesting.initial 0 input.toList
  have width : GroupDepth.bytes input.toList < 2^64 := by rwa [GroupDepth.bytes_width]
  cases nesting : Nesting.scan input with
  | error refusal =>
    rw [nesting] at guardModel
    rcases scanner_shape GroupDepth.initial 0 input.toList with accepted | ⟨off,rejected⟩
    · rw [accepted] at guardModel
      simp [GroupDepth.okValue,GroupDepth.encodeResult] at guardModel
    · let schedule : ParserGroup.SccBudgetSchedule := fun _ _ _ => ParserGroup.sccTestBudget
      let inner := innerValue img 0 (rankedAlt img p schedule depth) (runAnchorValue img 0 0 0)
      obtain ⟨guardFuel,ran⟩ := guard_refusal parseReady input valueCfg inner width off rejected
      refine ⟨schedule,0,0,0,0,guardFuel,fun extra => ?_⟩
      obtain ⟨blocks,run⟩ := ran extra
      refine ⟨blocks,fun k => ?_⟩
      rw [rejected] at guardModel
      simpa [inner,p,depth,valueCfg,guardModel,GroupDepth.encodeResult,Guarded.parse_guarded,nesting,publicParserValue,errVal] using run k
  | ok accepted =>
    cases accepted
    have acc : GroupDepth.scan GroupDepth.initial 0 input.toList = GroupDepth.okValue := by simpa [nesting,GroupDepth.encodeResult] using guardModel
    obtain ⟨schedule,pf,ab,ad,inf,ran⟩ := rankedInner_exact innerReady sccReady outerOK innerOK newOK unsupportedOK
      p word input (.nat cfg.cap.toNat) (.nat cfg.deadline.toNat) rest
      len scalarFits bytes (fun x h => ParserGroup.layerAlt_topWidth p input _ 0 (by omega) (by omega) x h)
    let inner := innerValue img inf (rankedAlt img p schedule depth) (runAnchorValue img pf ab ad)
    have actual : inner input valueCfg = some (rawParserValue (ParserSites.parse p input)) := by
      simpa [inner,p,depth,valueCfg,nativeParserCfg] using ran 0
    obtain ⟨dropped,default⟩ := mapDefault_raw defaultOK (ParserSites.parse p input)
    obtain ⟨guardFuel,run⟩ := guard_pass parseReady input valueCfg inner width acc
      (rawParserValue (ParserSites.parse p input)) (sitePublic (ParserSites.parse p input)) dropped actual default
    refine ⟨schedule,pf,ab,ad,inf,guardFuel,fun extra => ?_⟩
    obtain ⟨blocks,proof⟩ := run extra
    refine ⟨blocks,fun k => ?_⟩
    have model : sitePublic (ParserSites.parse p input) = publicParserValue (Guarded.parse cfg input) := by
      rw [Guarded.parse_guarded,nesting,Parse.run_exact]
      cases h : ParserSites.parse p input <;> rfl
    simpa [inner,p,depth,valueCfg,model] using proof k

end RegexRel.OneReader.ParserOuter
