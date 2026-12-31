import RegexRel.OneReader.GroupSccNextParserScoped

namespace RegexRel.OneReader.ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch

/-- Remaining-budget clones the original config and changes only its
deadline. The independent parser result is exactly invariant under this
change; in particular the repeat limit cannot accidentally be read from
the revised deadline. The actual enclosing Match body parses before
computing the remaining budget, so this does not reorder those calls. -/
theorem workerParse_same {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) (input : String) :
    Guarded.parse worker input = Guarded.parse cfg input := by
  have samePolicy := (Guarded.remaining_some h).2.2.2.1
  rw [Guarded.parse_guarded,Guarded.parse_guarded]
  split <;> simp [Parse.run_exact,samePolicy]

theorem workerScope {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) (texts : List String)
    (scope : Scope.Canonical cfg texts) : Scope.Canonical worker texts := by
  obtain ⟨lt,deadline,cap,_,_⟩ := Guarded.remaining_some h
  refine ⟨scope.bytes,?_,?_⟩
  · rw [cap]; exact scope.cap
  · rw [deadline]; have bound := scope.deadline.2; omega

theorem workerPublicFields {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) :
    BaseReport.configValue worker.settings =
      ParserAtomLeaves.leafCfg cfg.policy.alphabet (.nat cfg.cap.toNat)
        (.nat (cfg.deadline.toNat - ms)) (.nat cfg.repeatLimit.toNat)
        cfg.policy.dotMatchesNewline [] := by
  obtain ⟨_,deadline,cap,policy,_⟩ := Guarded.remaining_some h
  have repeatBound : worker.repeatLimit.toNat = cfg.repeatLimit.toNat :=
    congrArg RegexSourceLanguage.Policy.maxRepeat policy
  rw [ParserGroup.publicConfig_leafCfg,cap,deadline,repeatBound,policy]

theorem workerFullFields {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) :
    ParserGroup.fullParserConfig worker =
      ParserAtomLeaves.leafCfg cfg.policy.alphabet (.nat cfg.cap.toNat)
        (.nat (cfg.deadline.toNat - ms)) (.nat cfg.repeatLimit.toNat)
        cfg.policy.dotMatchesNewline [.int cfg.ciExit.toInt] := by
  obtain ⟨_,deadline,cap,policy,ci⟩ := Guarded.remaining_some h
  have repeatBound : worker.repeatLimit.toNat = cfg.repeatLimit.toNat :=
    congrArg RegexSourceLanguage.Policy.maxRepeat policy
  unfold ParserGroup.fullParserConfig
  rw [cap,deadline,repeatBound,policy,ci]

theorem workerPublicPolicy {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) :
    ParserGroup.policyOfParserConfig (BaseReport.configValue worker.settings) =
      some cfg.policy := by
  rw [ParserGroup.policyOf_public,(Guarded.remaining_some h).2.2.2.1]

theorem workerFullPolicy {cfg worker : NativeConfig} {ms : Nat}
    (h : Guarded.remaining cfg ms = some worker) :
    ParserGroup.policyOfParserConfig (ParserGroup.fullParserConfig worker) =
      some cfg.policy := by
  rw [ParserGroup.policyOf_full,(Guarded.remaining_some h).2.2.2.1]

end RegexRel.OneReader.ParserOuter
