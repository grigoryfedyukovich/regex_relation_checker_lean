import RegexRel.OneReader.MatchNativeStrictCanonical
import RegexRel.SourceMatch.PublicAnswer

/-! Reuse the *original* public Match mathematical decision, with its
resource-relative completeness biconditionals, rather than merely
proving that a definitive result is sound. The compiled native worker
and source graph determine the same historical profile. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open SourceMatch SourceMatch.Trust
open ParserOuter TimedWorker
open MatchRelG3RawNfa (NativeConfig resultRecord observedRaw)
open MatchSource (clock)
open RustParserRecursive (Parsed)
open RustNfaArena (Nfa NfaWF Resources)
open RustPublicParsedMatch (sourceWord)
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem sourceWorker_old_answer {img cfg worker pattern input tree n g logical out}
    (time : Public.Time)
    (parsed : Guarded.parse cfg pattern = .ok tree)
    (sized : Size.required tree.expr cfg.cap.toNat = .ok n)
    (small : cfg.cap.toNat ≤ 2^20)
    (funded : Guarded.remaining cfg time.measured.buildMs = some worker)
    (contract : SourceWorkerContract img cfg pattern input worker.deadline.toNat time.worker tree g logical out) :
    Public.Answer (Public.Fit (ArenaPlan.reserve tree) time worker pattern input)
      (Public.Member cfg pattern input)
      (resultRecord cfg time.measured g time.worker input logical) := by
  obtain ⟨other,built,wf,cap,language⟩ := canonicalGraph parsed sized small
  have eq : other = g := Option.some.inj (built.symm.trans contract.1)
  subst other
  have pol := (Guarded.remaining_some funded).2.2.2.1
  have budget := (Guarded.remaining_some funded).2.2.1
  have parsed' : ParserSites.parse worker.policy pattern = .ok tree := by
    rw [pol]
    rw [Guarded.parse_guarded] at parsed
    split at parsed
    · contradiction
    · exact (Parse.run_ok ..).mp parsed
  have compiled : RustNfaCompile.fromExpr (ArenaPlan.reserve tree) (RustParserAnchors.eraseAnchors tree.expr) = some g :=
    (Build.run_eq ..).symm.trans contract.1
  have meaning : (RustNfaArena.interpret g wf).toMathlib.accepts =
      RegexSourceLanguage.PatternLanguage worker.policy pattern.toList := by
    rw [pol]
    ext word
    exact language word
  have slots : g.states.length = (ArenaPlan.reserve tree).stateSlots := congrArg Resources.stateSlots contract.2.1
  let inv := Public.invocation (ArenaPlan.reserve tree) time.worker worker g input
  have ran : NfaProfile.Runs inv logical := by
    unfold NfaProfile.Runs inv Public.invocation
    dsimp
    rw [← slots,budget]
    exact contract.2.2.1
  have stop := NfaProfile.exact_stop wf (by change g.states.length ≤ (ArenaPlan.reserve tree).stateSlots; omega) ran
  obtain ⟨_,_,answer⟩ := Public.ideal_answer parsed' compiled wf meaning ran stop
  have status : (resultRecord cfg time.measured g time.worker input logical).verdict =
      (resultRecord worker time.measured g time.worker input logical).verdict := by
    unfold resultRecord
    rw [(MatchReport.kept ..).2.2,(MatchReport.kept ..).2.2]
  have sameMember : Public.Member worker pattern input = Public.Member cfg pattern input := by
    unfold Public.Member
    rw [pol]
  exact ⟨by rw [status]; exact answer.definite,by rw [status,← sameMember]; exact answer.yes,
    by rw [status,← sameMember]; exact answer.no,by rw [status]; exact answer.unknown⟩

theorem resultRecord_invariants (cfg : NativeConfig) (time : Public.Time) (g : Nfa)
    (input : String) (logical : RustNfaMatch.Report)
    (width : ∀ i, time.measured.parsingMs+time.measured.buildMs+clock time.worker i+time.measured.validationMs < 2^128) :
    let y := resultRecord cfg time.measured g time.worker input logical
    y.cfg = cfg.settings ∧ y.total = MatchJSON.sum y.phases 0 ∧ y.total < 2^128 := by
  have fit := width logical.polls
  unfold resultRecord
  dsimp only
  rw [MatchReport.afterCheck]
  split <;> simp [MatchReport.assemble,MatchReport.commitCheck,
      MatchReport.baseReport,MatchReport.basePhases,MatchRelG3RawNfa.parameters,MatchJSON.sum,
      observedRaw,MatchOrient.nfaRaw,MatchOrient.emit] <;> omega

end RegexRel.OneReader.MatchSizeBuilderCalls
