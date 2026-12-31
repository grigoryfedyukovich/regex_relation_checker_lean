import RegexRel.OneReader.ParserAtomNextWorkerConfig
import RegexRel.OneReader.RemainingBudget

namespace RegexRel.OneReader.ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch

/-- The captured remaining_budget body's native six-field Config value
is exactly the parser's full native packet, not just policy-equivalent. -/
theorem remainingConfig_full (cfg : NativeConfig) :
    RemainingBudget.configValue cfg = ParserGroup.fullParserConfig cfg := by
  cases h : cfg.alphabet <;> simp [RemainingBudget.configValue,ParserGroup.fullParserConfig,
    ParserAtomLeaves.leafCfg,ClassParser.cfgValue,ScalarIntervals.tag,NativeConfig.policy,
    NativeConfig.values,RegexConfig.sourceProfile,h]

theorem remainingConfig_workerFields {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) :
    RemainingBudget.configValue worker =
      ParserAtomLeaves.leafCfg cfg.policy.alphabet (.nat cfg.cap.toNat)
        (.nat (cfg.deadline.toNat - ms)) (.nat cfg.repeatLimit.toNat)
        cfg.policy.dotMatchesNewline [.int cfg.ciExit.toInt] := by
  rw [remainingConfig_full]
  exact workerFullFields h

theorem remainingConfig_workerPolicy {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) :
    ParserGroup.policyOfParserConfig (RemainingBudget.configValue worker) = some cfg.policy := by
  rw [remainingConfig_full]
  exact workerFullPolicy h

end RegexRel.OneReader.ParserOuter
