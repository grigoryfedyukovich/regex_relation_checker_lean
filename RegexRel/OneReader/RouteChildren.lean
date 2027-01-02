import RegexRel.OneReader.RouteParse

/-! Instantiate the selected parser and both refusal bodies in the
canonical Match statement. Recursive parsing and its immediate service
contracts remain explicit. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RouteLanguage RefusalFit
open MatchSizeBuilderCalls ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open MatchSource (clock)
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def Portal.later (p : Portal) (b : Branch) : List String :=
  (p.essential b).filter (· != "parse")

theorem Portal.later_cases (p : Portal) (b : Branch) :
    p.later b = match b with
      | .diagnostic | .unsupported | .sizeRefusal => []
      | .budgetRefusal => ["Nfa::from_expr"]
      | .worker => ["Nfa::from_expr"] ++ p.triple := by
  cases p <;> cases b <;> decide

def Invocation.laterCalls (a : Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, r.name ∈ a.command.portal.later (a.pathKind w) →
    r.Exact (a.rooted w).evaluator

theorem Invocation.no_later (a : Invocation) (w : World)
    (exit : a.pathKind w = .diagnostic ∨ a.pathKind w = .unsupported ∨ a.pathKind w = .sizeRefusal) :
    a.laterCalls w := by
  intro r mem name
  rw [Portal.later_cases] at name
  rcases exit with h|h|h <;> simp [h] at name

theorem Invocation.essential_of_children (a : Invocation) (cfg : NativeConfig) (form : ConfigForm)
    (time : SourceMatch.Public.Time) (budget : PublicVMPlan)
    (portal : a.command.portal = .membership) (gate : ParseFit.parseFrameCheck a.setup.pin = true)
    (fuel : 7 ≤ a.setup.fuel) :
    let w := matchReference a.setup.img cfg form time budget
    ParseFit.ChildrenOn a w cfg form → a.laterCalls w → a.essentialOn w := by
  intro w child rest r mem site
  by_cases parser : r.name = "parse"
  · exact ParseFit.match_exact a cfg form time budget portal gate fuel child r mem parser
  · exact rest r mem (List.mem_filter.mpr ⟨site,by simpa using parser⟩)

theorem ranked_match_children {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (ready : Ranked.ready img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : nativeStrictMatchCheck img = true) (typed : Portal.membership.checked img = true)
    (children : descendantsGate pin img = true) (alphabet : alphabetGate img = true)
    (parseCheck : ParseFit.parseFrameCheck pin = true)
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
          ParseFit.ChildrenOn a w cfg form → a.laterCalls w → a.Agrees w MatchCheckedEntry.observe obs) := by
  obtain ⟨budget,fuel,obs,spec,decision,applyRun⟩ := ranked_match_refusals pin cli candidate
    ready checked gate typed children alphabet selected texts scope pattern input member subjectMember
    form s time extra width
  refine ⟨budget,fuel,obs,spec,decision,?_⟩
  intro k d services operands base w a
  obtain ⟨accepted,agree⟩ := applyRun k d services
  refine ⟨accepted,?_⟩
  intro address journal ext allocated parse rest
  apply agree address journal ext allocated
  exact a.essential_of_children cfg form time budget rfl parseCheck
    (by change 7 ≤ fuel + (29 + k); omega) parse rest

end RegexRel.OneReader.ClosedRegistry
