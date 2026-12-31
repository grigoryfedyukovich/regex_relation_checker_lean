import RegexRel.OneReader.ParserAtomNextSccClosed
import RegexRel.OneReader.BaseReport
import RegexRel.MatchRelG3RawApi

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open MatchRelG3RawNfa (NativeConfig)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- The public Match reporting/worker path projects away only the CI
exit code: the alphabet, state cap, deadline, max_repeat and dot flag
are in the same positions as the compiled parser's actual Config. -/
theorem publicConfig_leafCfg (cfg : NativeConfig) :
    BaseReport.configValue cfg.settings =
      ParserAtomLeaves.leafCfg cfg.policy.alphabet (.nat cfg.cap.toNat)
        (.nat cfg.deadline.toNat) (.nat cfg.repeatLimit.toNat) cfg.policy.dotMatchesNewline [] := by
  cases h : cfg.alphabet <;> simp [BaseReport.configValue,BaseReport.alphabetValue,
    NativeConfig.settings,NativeConfig.policy,NativeConfig.values,RegexConfig.sourceProfile,
    MatchJSON.settings,h,ParserAtomLeaves.leafCfg,ClassParser.cfgValue,ScalarIntervals.tag]

/-- Every parser-sensitive field is the actual native config field; the
machine-word cap is the pinned 64-bit command endpoint constant. -/
theorem nativePolicy_fields (cfg : NativeConfig) :
    cfg.policy.alphabet = cfg.alphabet ∧ cfg.policy.dotMatchesNewline = cfg.dot ∧
      cfg.policy.maxRepeat = cfg.repeatLimit.toNat ∧ cfg.policy.wordMax = Decimal.maximum :=
  ⟨rfl,rfl,rfl,rfl⟩

def fullParserConfig (cfg : NativeConfig) : Val :=
  ParserAtomLeaves.leafCfg cfg.policy.alphabet (.nat cfg.cap.toNat)
    (.nat cfg.deadline.toNat) (.nat cfg.repeatLimit.toNat) cfg.policy.dotMatchesNewline [.int cfg.ciExit.toInt]

def settingsOfParserConfig (v : Val) : Option MatchJSON.Settings :=
  match v with
  | .node "Config" [a,b,c,d,e,.int code] =>
    if (-2^31 : Int) ≤ code ∧ code < 2^31 then BaseReport.configModel (.node "Config" [a,b,c,d,e]) else none
  | _ => BaseReport.configModel v

/-- At the actual public call boundary the repeat limit is read from the
real config packet, never supplied by an unrelated policy or caller.
The parser ignores CI status but its optional native field must still
have the pinned Int32 representation. -/
def policyOfParserConfig (v : Val) : Option Policy := do
  let s ← settingsOfParserConfig v
  guard (decide (s.cap < Decimal.bound ∧ s.timeout < Decimal.bound ∧ s.repeatBound < Decimal.bound))
  return ⟨if s.ascii then .ascii else .unicode, s.dotNewline,s.repeatBound,Decimal.maximum⟩

theorem settingsOf_public (cfg : NativeConfig) :
    settingsOfParserConfig (BaseReport.configValue cfg.settings) = some cfg.settings := by
  change BaseReport.configModel (BaseReport.configValue cfg.settings) = _
  exact BaseReport.configModel_value cfg.settings

theorem settingsOf_full (cfg : NativeConfig) :
    settingsOfParserConfig (fullParserConfig cfg) = some cfg.settings := by
  have bounds : (-2^31 : Int) ≤ cfg.ciExit.toInt ∧ cfg.ciExit.toInt < 2^31 := by
    exact ⟨Int32.le_toInt _,Int32.toInt_lt _⟩
  unfold fullParserConfig ParserAtomLeaves.leafCfg ClassParser.cfgValue settingsOfParserConfig
  simp [bounds]
  have eq : .node "Config" [ScalarIntervals.tag cfg.policy.alphabet,.nat cfg.cap.toNat,
      .nat cfg.deadline.toNat,.nat cfg.repeatLimit.toNat,.bool cfg.policy.dotMatchesNewline] =
      BaseReport.configValue cfg.settings := (publicConfig_leafCfg cfg).symm
  rw [eq,BaseReport.configModel_value]
  exact ⟨bounds,rfl⟩

private theorem settingsWordBounds (cfg : NativeConfig) :
    cfg.settings.cap < Decimal.bound ∧ cfg.settings.timeout < Decimal.bound ∧ cfg.settings.repeatBound < Decimal.bound := by
  change cfg.cap.toNat < 2^64 ∧ cfg.deadline.toNat < 2^64 ∧ cfg.repeatLimit.toNat < 2^64
  exact ⟨cfg.cap.toNat_lt,cfg.deadline.toNat_lt,cfg.repeatLimit.toNat_lt⟩

theorem policyOf_public (cfg : NativeConfig) :
    policyOfParserConfig (BaseReport.configValue cfg.settings) = some cfg.policy := by
  simp [policyOfParserConfig,settingsOf_public,settingsWordBounds,guard]
  cases h : cfg.alphabet <;> simp [NativeConfig.settings,MatchJSON.settings,NativeConfig.policy,
    NativeConfig.values,RegexConfig.sourceProfile,h,Decimal.maximum,Decimal.bound,MatchRelG3CliEndpoint.wordMax]

theorem policyOf_full (cfg : NativeConfig) :
    policyOfParserConfig (fullParserConfig cfg) = some cfg.policy := by
  simp [policyOfParserConfig,settingsOf_full,settingsWordBounds,guard]
  cases h : cfg.alphabet <;> simp [NativeConfig.settings,MatchJSON.settings,NativeConfig.policy,
    NativeConfig.values,RegexConfig.sourceProfile,h,Decimal.maximum,Decimal.bound,MatchRelG3CliEndpoint.wordMax]

/-- Capture-checked actual recursive dispatcher, wired to the actual
value-config of the public parser owner. Rebase used by the brace closure
therefore receives the very same max_repeat read from the config packet.
Unsupported shape or out-of-word field is refused before any body runs. -/
def checkedPublicScc (img : Array String) (schedule : SccBudgetSchedule) (depth : Nat) : Invoke :=
  fun id owner => do
    let .node "Parser" [_,_,_,config] := owner | none
    let policy ← policyOfParserConfig config
    checkedScc img policy.maxRepeat schedule depth id owner

theorem checkedPublicScc_native (img : Array String) (schedule : SccBudgetSchedule) (depth : Nat)
    (id : Id) (input : String) (pos : Nat) (cfg : NativeConfig) :
    checkedPublicScc img schedule depth id (Owner input pos (BaseReport.configValue cfg.settings)) =
      checkedScc img cfg.repeatLimit.toNat schedule depth id (Owner input pos (BaseReport.configValue cfg.settings)) := by
  simp [checkedPublicScc,Owner,Cursor.parser,LinkedBodies.ParserState.encoded,policyOf_public,nativePolicy_fields]

theorem checkedPublicScc_fullNative (img : Array String) (schedule : SccBudgetSchedule) (depth : Nat)
    (id : Id) (input : String) (pos : Nat) (cfg : NativeConfig) :
    checkedPublicScc img schedule depth id (Owner input pos (fullParserConfig cfg)) =
      checkedScc img cfg.repeatLimit.toNat schedule depth id (Owner input pos (fullParserConfig cfg)) := by
  simp [checkedPublicScc,Owner,Cursor.parser,LinkedBodies.ParserState.encoded,policyOf_full,nativePolicy_fields]

theorem checkedPublicScc_badConfig (img : Array String) (schedule : SccBudgetSchedule) (depth : Nat)
    (id : Id) (input : String) (pos : Nat) (v : Val) (bad : policyOfParserConfig v = none) :
    checkedPublicScc img schedule depth id (Owner input pos v) = none := by
  simp [checkedPublicScc,Owner,Cursor.parser,LinkedBodies.ParserState.encoded,bad]

theorem checkedPublicScc_badImage {img : Array String} (bad : sccCheck img = false)
    (schedule : SccBudgetSchedule) (depth : Nat) (id : Id) (input : String) (pos : Nat) (cfg : NativeConfig) :
    checkedPublicScc img schedule depth id (Owner input pos (BaseReport.configValue cfg.settings)) = none := by
  rw [checkedPublicScc_native]
  simp [checkedScc,bad]

/-- The Match-route public config, including max_repeat, is coupled to the
same one actual checked interpreter and independent policy. This has no
free maxRepeat, alphabet, newline flag, or config tail parameter. -/
theorem sccRanked_checked_native {img : Array String} (gate : sccCheck img = true)
    (cfg : NativeConfig) (input : String)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (bytes : input.utf8ByteSize < 2^64) :
    let config := BaseReport.configValue cfg.settings
    ∃ schedule, ∀ id pos, pos ≤ input.toList.length →
      ∀ fuel, 6*(input.toList.length-pos)+3 ≤ fuel →
      SccSiteRefines cfg.policy input config fuel id pos
        (checkedPublicScc img schedule (4*input.toList.length+5) id (Owner input pos config)) := by
  obtain ⟨schedule,ran⟩ := sccRanked_checked_leafCfg gate cfg.policy (nativePolicy_fields cfg).2.2.2 input
    (.nat cfg.cap.toNat) (.nat cfg.deadline.toNat) (.nat cfg.repeatLimit.toNat) [] len scalarFits bytes
  refine ⟨schedule,?_⟩
  intro id pos inside fuel enough
  rw [checkedPublicScc_native]
  change SccSiteRefines cfg.policy input (BaseReport.configValue cfg.settings) fuel id pos
    (checkedScc img cfg.repeatLimit.toNat schedule (4*input.toList.length+5) id (Owner input pos (BaseReport.configValue cfg.settings)))
  rw [publicConfig_leafCfg,←(nativePolicy_fields cfg).2.2.1]
  exact ran id pos inside fuel enough

end RegexRel.OneReader.ParserGroup
