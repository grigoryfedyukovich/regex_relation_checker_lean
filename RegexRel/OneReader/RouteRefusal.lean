import RegexRel.OneReader.RouteRank
import RegexRel.OneReader.RefusalFitMatchedSource
import RegexRel.OneReader.RefusalFitReached
import RegexRel.OneReader.RankMatch

/-! Derive the refusal calls in the canonical membership theorem from
their checked bodies. Preserve the worker and both binary operand calls. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RouteLanguage RefusalFit
open MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (clock)
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def Portal.essential (p : Portal) (b : Branch) : List String :=
  (needed p.triple b).filter (fun n => n != "unsupported_report" && n != "build_refusal_report")

theorem Portal.essential_cases (p : Portal) (b : Branch) :
    p.essential b = match b with
      | .diagnostic | .unsupported | .sizeRefusal => ["parse"]
      | .budgetRefusal => ["parse","Nfa::from_expr"]
      | .worker => ["parse","Nfa::from_expr"] ++ p.triple := by
  cases p <;> cases b <;> decide

theorem Portal.essential_iff (p : Portal) (b : Branch) (n : String) :
    n ∈ p.essential b ↔ n ∈ needed p.triple b ∧ ¬ RefusalName n := by
  simp [essential,RefusalName,not_or]

def Invocation.essentialOn (a : Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, r.name ∈ a.command.portal.essential (a.pathKind w) →
    r.Exact (a.rooted w).evaluator

theorem Invocation.reduced (a : Invocation) (w : World) :
    ReducedRemaining a w ↔ a.essentialOn w := by
  unfold ReducedRemaining essentialOn
  rw [a.by_path w (fun r => ¬ RefusalName r.name → r.Exact (a.rooted w).evaluator)]
  simp only [Portal.essential_iff,pathCalls,and_imp]

theorem Invocation.reduced_pending (a : Invocation) (w : World) :
    ReducedPending a w ↔
      ∀ r ∈ a.reached w, r.name ∈ a.command.portal.essential (a.pathKind w) →
        ¬ LiveRelation.AbsentCall a r → r.Exact (LiveRelation.evaluator (a.rooted w)) := by
  unfold ReducedPending
  rw [a.by_path w (fun r => ¬ LiveRelation.AbsentCall a r → ¬ RefusalName r.name →
    r.Exact (LiveRelation.evaluator (a.rooted w)))]
  simp only [Portal.essential_iff,pathCalls,and_imp]
  exact ⟨fun h r m n u v => h r m n v u,fun h r m n u v => h r m n v u⟩

theorem ranked_match_refusals {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (ready : Ranked.ready img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : nativeStrictMatchCheck img = true) (typed : Portal.membership.checked img = true)
    (children : descendantsGate pin img = true) (alphabet : alphabetGate img = true)
    (selected : refusalGate pin img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern input : String) (member : pattern ∈ texts) (subjectMember : input ∈ texts)
    (form : ConfigForm) (s : Store) (time : SourceMatch.Public.Time)
    (extra : Nat) (width : ∀ i, time.measured.parsingMs + time.measured.buildMs +
      clock time.worker i + time.measured.validationMs < 2^128) :
    ∃ budget fuel obs,
      PublicVMSpec img time.worker cfg (nativeRuntime cfg) nativeOpaque time.measured.parsingMs
        time.measured.buildMs time.measured.validationMs s pattern input obs ∧
      ValueMatchDecision cfg pattern input time obs ∧
      ∀ (k d : Nat) (services : Services),
        let operands := matchPlan cfg form budget
        let base := Invocation.membership ⟨pin,img,fuel+(29+k),services,some operands⟩
          (4+d) s pattern input (form.packet cfg)
        let w := matchReference img cfg form time budget
        let a := base.withRoom operands.ranks w
        a.accept cli candidate = true ∧
        (∀ address journal, ReportE3 a.setup address journal → AllocationFit address →
          a.essentialOn w → a.Agrees w MatchCheckedEntry.observe obs) := by
  obtain ⟨budget,fuel,obs,spec,decision,applyRun⟩ := ranked_match pin cli candidate ready checked gate
    typed texts scope pattern input member subjectMember form s time extra width
  refine ⟨budget,fuel,obs,spec,decision,?_⟩
  intro k d services operands base w a
  obtain ⟨accepted,agree⟩ := applyRun (29+k) (4+d) services
  refine ⟨accepted,?_⟩
  intro address journal ext allocated left
  have gates : ReportGates a.setup := ⟨children,alphabet,by change 29 ≤ fuel + (29 + k); omega⟩
  have depth : 4 ≤ a.depth := by
    change 4 ≤ Ranked.needed operands.ranks (base.reached w) + 1 + (4+d)
    omega
  have fit := ReportBackendMetadata.native_fits cfg.settings nativeOpaque rfl
  have runtime := ReportAssumptionsAdapter.native_runtime_fit cfg.settings .automata .forward nativeOpaque (fun _ => rfl)
  apply agree
  apply (RefusalFit.remaining_iff a w cfg form (nativeRuntime cfg) nativeOpaque ext allocated gates
    selected (match_packet_source img cfg form time budget gate) fit runtime depth).mpr
  exact (a.reduced w).mpr left

end RegexRel.OneReader.ClosedRegistry
