module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.PublicBudget
public import RegexRel.SourceMatch.PublicCases
public import RegexRel.SourceMatch.ParseControls
public import RegexRel.SourceMatch.ConfigControls
public import RegexRel.SourceMatch.ReportControls
public import RegexRel.SourceMatch.BuildControls

/-! Nonempty physical and logical envelopes and concrete public results. -/

@[expose] public section
namespace RegexRel.SourceMatch.Public.Examples

open MatchRelG3RawNfa (NativeConfig api api_on_compiled_route resultRecord)
open MatchRelG3RawNfa.Controls (tree graph emptyNo timeout stateLimit admittedYes noCap
  noBudget badCI payload files input formatter)
open MatchRelM3Coverage (resources)
open Cases (time valid)

def normal : NativeConfig := {cap := 2, deadline := 1}

theorem parsed (cfg : NativeConfig) (same : cfg.policy = ({} : NativeConfig).policy) :
    ParserSites.parse cfg.policy "a" = .ok tree := by
  have good : RegexConfig.ValidConfig ⟨.ascii, 1, 1, 1000, false, 10⟩ := by
    simp [RegexConfig.ValidConfig]
  exact same ▸ MatchRelB4TypedLiteral.parse_exact .ascii 1 1 1000 false 10 .never true good

theorem room : Build.Space resources tree := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩ <;> (try unfold MatchRelC1NfaResource.FitsLayout) <;> decide +kernel

theorem domain (cfg : NativeConfig) (same : cfg.policy = ({} : NativeConfig).policy)
    (subject : String) (small : subject.utf8ByteSize ≤ 1) :
    Domain resources (time 1) cfg "a" subject := by
  have n : subject.length ≤ 1 := (MatchSubjectIdentity.source_length subject).symm.le.trans
    ((MatchRelA3Counters.scalar_count_le_utf8_bytes subject).trans small)
  refine ⟨rfl,(Parse.ready_iff _).mpr (by decide),by omega,by omega,valid _ _ (by omega),?_⟩
  intro t h
  rw [parsed _ same] at h
  cases Except.ok.inj h
  exact room

variable {f : PublicPin.Files} {p : MatchRelA1MirDecode.Lookup}

theorem fixture (pin : Fix04.PublicPin.load f = some p) (cfg : NativeConfig)
    (same : cfg.policy = ({} : NativeConfig).policy)
    (s : String) (short : s.utf8ByteSize ≤ 1) (r : RustNfaMatch.Report)
    (backend : MatchPolledLoop.backend graph resources.stateSlots cfg.cap.toNat cfg.deadline.toNat
      (MatchSource.clock (time 1).worker) s = some r)
    (total : (resultRecord cfg (time 1).measured graph (time 1).worker s r).total < 2^128) :
    analyze f resources (time 1) cfg "a" s =
      some (.ok (.inl (resultRecord cfg (time 1).measured graph (time 1).worker s r)),
        [.graph,.expression]) := by
  have h := domain cfg same s short
  have ready := MatchRelB4TypedLiteral.graph_exact .ascii
  rw [(analyze_match_source_complete pin h).agrees,
    api_on_compiled_route _ _ _ _ _ (g := graph) (parsed cfg same) ready.1 ready.2.1
      h.scalarWidth backend, ite_eq_left total]

theorem raw_examples (pin : Fix04.PublicPin.load f = some p) :
    payload (analyze f resources (time 1) badCI "a" "a") =
      some (.yes,"match.yes",2,1,some ⟨"a","in_language",1⟩) ∧
    payload (analyze f resources (time 1) noBudget "a" "") = some (.no,"match.no",1,0,none) ∧
    payload (analyze f resources (time 1) noCap "a" "a") = some (.unknown,"match.state_limit",1,1,none) ∧
    payload (analyze f resources (time 1) noBudget "a" "a") = some (.unknown,"match.timeout",1,0,none) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [fixture pin badCI rfl "a" (by decide) admittedYes (by with_unfolding_all rfl) (by decide)]
    rfl
  · rw [fixture pin noBudget rfl "" (by decide) emptyNo (by with_unfolding_all rfl) (by decide)]
    rfl
  · rw [fixture pin noCap rfl "a" (by decide) stateLimit (by with_unfolding_all rfl) (by decide)]
    rfl
  · rw [fixture pin noBudget rfl "a" (by decide) timeout (by with_unfolding_all rfl) (by decide)]
    rfl

theorem r01 (pin : Fix04.PublicPin.load f = some p) :
    Ready resources (time 1) (input normal) files formatter ∧
    ∃ y, configured f resources (time 1) (input normal) files formatter =
      .ok (ByteArray.empty, some (some (.ok (.inl y), [.graph,.expression]))) ∧
      y.verdict = .yes ∧ y.witness = some ⟨"a","in_language",1⟩ := by
  have started : Config.startup (input normal) files formatter = .ok (normal,ByteArray.empty) := rfl
  have selected' : Canonical (input normal) normal := ⟨rfl,rfl⟩
  constructor
  · intro cfg header start _
    rw [started] at start
    cases Except.ok.inj start
    exact domain normal rfl "a" (by decide)
  · rw [selected _ _ _ _ _ _ started selected']
    change ∃ y, Except.ok (ε := MatchCLI.Process) (ByteArray.empty, some
      (analyze f resources (time 1) normal "a" "a")) = _ ∧ _
    rw [fixture pin normal rfl "a" (by decide) admittedYes (by with_unfolding_all rfl) (by decide)]
    exact ⟨_,rfl,rfl,rfl⟩

theorem rejected {cfg : NativeConfig} {pat : String} {e : MatchRelA4Unsupported.FrontendError}
    (pin : Fix04.PublicPin.load f = some p) (ready : Parse.Ready pat)
    (failure : Parse.run cfg pat = .error e) :
    ∃ reads, Early cfg (time 1) pat "" (analyze f resources (time 1) cfg pat "") reads := by
  rw [analyze_eq pin _ _ _ _ _ ready]
  exact early_cases failure (valid _ _ (by decide))

theorem early_examples (pin : Fix04.PublicPin.load f = some p) :
    (∃ err, analyze f resources (time 1) {} "a{2" "" = some (.error err, [])) ∧
    (∃ decl, analyze f resources (time 1) {} "a(^b)" "" = some (.ok (.inr decl), [])) := by
  have invalid : Parse.run {} "a{2" = .error
      ⟨.syntax, "unterminated repetition", ⟨1,3⟩, some MatchCLI.fallback⟩ := by
    rw [Parse.run_exact]
    with_unfolding_all rfl
  constructor
  · rw [analyze_eq pin _ _ _ _ _ ((Parse.ready_iff _).mpr (by decide))]
    rw [run, MatchRelG3ApiEntry.default_api_contract]
    simp only [MatchRelG3Analyze.contract,calls,invalid,Option.bind_eq_bind,Option.bind_some]
    exact ⟨_,rfl⟩
  · have h := Parse.Controls.nested_anchor
    obtain ⟨fault,_,eq⟩ := (Parse.run_error ..).mp h
    have failed : Parse.run {} "a(^b)" = .error (MatchRelA4Unsupported.rejectionError fault.report) := by
      rw [eq]
      exact h
    cases k : fault.report with
    | invalid issue =>
      rw [k] at eq
      have kind := congrArg MatchRelA4Unsupported.FrontendError.kind eq
      exact False.elim (MatchRelA4Unsupported.ErrorKind.noConfusion
        (show MatchRelA4Unsupported.ErrorKind.syntax = .unsupported from kind))
    | declined issue =>
      rw [k] at failed
      rw [analyze_eq pin _ _ _ _ _ ((Parse.ready_iff _).mpr (by decide)),
        run_declined failed (valid 1 0 (by decide))]
      exact ⟨_,rfl⟩

end RegexRel.SourceMatch.Public.Examples
