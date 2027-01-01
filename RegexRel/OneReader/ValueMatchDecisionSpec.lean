import RegexRel.OneReader.ValueMatchOldAnswer

/-! Public Match branch decision, using the original independent resource
profile for the funded branch. The error and build-refusal branches are
the actual encoded report/error values, not hypothetical worker results. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open SourceMatch SourceMatch.Trust
open ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig resultRecord observedRaw)
open MatchSource (clock)
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def ValueMatchDecision (cfg : NativeConfig) (pattern input : String)
    (time : Public.Time) (obs : MatchCheckedEntry.Observation) : Prop :=
  match Guarded.parse cfg pattern with
  | .error e => obs.result = MatchParserRefusal.expected (nativeRuntime cfg) nativeOpaque cfg time.measured.parsingMs e
  | .ok tree =>
    match Size.required tree.expr cfg.cap.toNat with
    | .error why => obs.result = .node "Ok" [MatchSizeRefusal.reportValue (nativeRuntime cfg) nativeOpaque cfg why time.measured.parsingMs]
    | .ok n =>
      match Guarded.remaining cfg time.measured.buildMs with
      | none => obs.result = .node "Ok" [MatchSizeRefusal.timeoutReportValue (nativeRuntime cfg) nativeOpaque cfg n time.measured.parsingMs time.measured.buildMs]
      | some worker => ∃ y : MatchReport.Record,
          obs.result = .node "Ok" [BaseReport.encodeRecord (nativeRuntime cfg) nativeOpaque .«match» none y] ∧
          y.cfg = cfg.settings ∧ y.total = MatchJSON.sum y.phases 0 ∧ y.total < 2^128 ∧
          Public.Answer (Public.Fit (ArenaPlan.reserve tree) time worker pattern input)
            (Public.Member cfg pattern input) y

theorem publicVM_oldAnswer {img cfg pattern input s obs}
    (time : Public.Time) (small : cfg.cap.toNat ≤ 2^20)
    (width : ∀ i, time.measured.parsingMs+time.measured.buildMs+clock time.worker i+time.measured.validationMs < 2^128)
    (source : PublicVMSpec img time.worker cfg (nativeRuntime cfg) nativeOpaque
      time.measured.parsingMs time.measured.buildMs time.measured.validationMs s pattern input obs) :
    ValueMatchDecision cfg pattern input time obs := by
  unfold PublicVMSpec at source
  unfold ValueMatchDecision
  cases parsed : Guarded.parse cfg pattern with
  | error e =>
    simp only [parsed] at source ⊢
    exact source.1
  | ok tree =>
    simp only [parsed] at source ⊢
    cases sized : Size.required tree.expr cfg.cap.toNat with
    | error why =>
      simp only [sized] at source ⊢
      exact source.1
    | ok n =>
      simp only [sized] at source ⊢
      cases funded : Guarded.remaining cfg time.measured.buildMs with
      | none =>
        simp only [funded] at source ⊢
        obtain ⟨g,built,answer,_⟩ := source
        exact answer
      | some worker =>
        simp only [funded] at source ⊢
        obtain ⟨g,logical,out,report,contract,answer,drops,journal,trace,retire⟩ := source
        let y := resultRecord cfg time.measured g time.worker input logical
        have reportEq : finalReport (nativeRuntime cfg) nativeOpaque cfg g input out
            time.measured.parsingMs time.measured.buildMs time.measured.validationMs =
              BaseReport.encodeRecord (nativeRuntime cfg) nativeOpaque .«match» none y := by
          unfold finalReport y resultRecord
          rw [contract.2.2.2.2.1]
          rfl
        have inv := resultRecord_invariants cfg time g input logical width
        exact ⟨y,by rw [answer,reportEq],inv.1,inv.2.1,inv.2.2,
          sourceWorker_old_answer time parsed sized small funded contract⟩

end RegexRel.OneReader.MatchSizeBuilderCalls
