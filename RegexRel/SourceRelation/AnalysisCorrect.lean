module

public import RegexRel.SourceRelation.AnalysisEntry
public import RegexRel.SourceRelation.Routes
public import RegexRel.RelationModel.Driver

@[expose] public section
namespace RegexRel.SourceRelation

open RustSearchMachine
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport SoundReport foundVerdict relationLanguage)
open RustSearchExpand (ObservationSupply)
open RelationModel (Fit)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch

theorem analyze_status_iff_fit (built : Prepared) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * RustSearchResources.fanout built.query ≤ wordLimit) :
    ∃ report, analyzePrepared built cap deadline clock = some report ∧
      (report.status = .decided ↔ Fit built.profile cap deadline clock) := by
  obtain ⟨result, ran, _⟩ := RustSearchDriver.run_admitted built.profile cap deadline
    (RustSearchResources.fanout built.query) wordLimit clock positive arithmetic
    (RustSearchResources.outgoing_bound built.query)
  refine ⟨RustNfaBackend.project built.profile result, ?_, ?_⟩
  · simp [analyzePrepared_exact built cap deadline wordLimit clock positive arithmetic, ran]
  · have h := RelationModel.run_unknown_iff_not_fit built.profile cap deadline clock result ran
    have definitive : RustSearchResources.Definitive result ↔ Fit built.profile cap deadline clock := by
      classical
      exact Decidable.not_iff_not.mp h
    have ready : (RustNfaBackend.project built.profile result).status = .decided ↔
        RustSearchResources.Definitive result := by
      cases stop : result.reason <;> simp [RustNfaBackend.project, RustSearchResources.Definitive, stop]
    exact ready.trans definitive

theorem analyze_bound_language (built : Prepared) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * RustSearchResources.fanout built.query ≤ wordLimit)
    (language : Set (List Scalar))
    (described : RustSearchFound.witnessLanguage built.query built.profile = language) :
    ∃ report, analyzePrepared built cap deadline clock = some report ∧
      (report.status = .decided ↔ Fit built.profile cap deadline clock) ∧
      SoundReport language (foundVerdict built.query) report := by
  obtain ⟨report, returned, fit⟩ := analyze_status_iff_fit built cap deadline wordLimit clock positive arithmetic
  have result := returned
  rw [analyzePrepared_exact built cap deadline wordLimit clock positive arithmetic] at result
  obtain ⟨raw, ran, h⟩ := Option.map_eq_some_iff.mp result
  exact ⟨report, returned, fit, h ▸ RustNfaBackend.backend_report_sound built.profile cap deadline
    wordLimit clock positive arithmetic raw ran language described⟩

theorem canonical_binary_analysis_iff (mir : String) (cfg : NativeConfig) (route : Route)
    (pin : Pin.check mir = true) (admitted : route.admitted cfg) (kind : ProductQuery) (left right : String)
    (first second : Parsed) (leftReserve rightReserve : Resources) (payloadBytes : Nat)
    (firstMachine : leftReserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (secondMachine : rightReserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : parsePair cfg left right = .ok (first, second))
    (space : PairReserve leftReserve rightReserve first second payloadBytes)
    (clock : ObservationSupply)
    (counterRoom : ∀ built, buildPair kind leftReserve rightReserve (first, second) = some built →
      cfg.cap.toNat * RustSearchResources.fanout built.query ≤ MatchRelG3CliEndpoint.wordMax) :
    ∃ built report, buildPair kind leftReserve rightReserve (first, second) = some built ∧
      analyzeBinary mir route cfg kind left right leftReserve rightReserve clock = some (.success report) ∧
      (report.status = .decided ↔ Fit built.profile cfg.cap.toNat cfg.deadline.toNat clock) ∧
      SoundReport (relationLanguage kind (RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
        (RegexSourceLanguage.PatternLanguage cfg.policy right.toList))
        (match kind with | .overlap => true | _ => false) report := by
  obtain ⟨a, b, compiled, leftMeaning, rightMeaning, _, _⟩ :=
    binary_graphs cfg kind left right first second leftReserve rightReserve payloadBytes
      firstMachine secondMachine parsed space
  let built : Prepared := ⟨.product kind a.nfa b.nfa, (a.side, b.side)⟩
  have described : RustSearchFound.witnessLanguage built.query built.profile =
      relationLanguage kind (RegexSourceLanguage.PatternLanguage cfg.policy left.toList)
        (RegexSourceLanguage.PatternLanguage cfg.policy right.toList) := by
    ext word
    change _ ∈ RustSearchFound.witnessLanguage (.product kind a.nfa b.nfa) (a.side, b.side) ↔ _
    rw [RustSearchFound.product_witness_language]
    cases kind <;> simp [relationLanguage, leftMeaning, rightMeaning]
    case overlap => rfl
    case inclusion => rfl
    case equivalence =>
      exact ⟨fun h => h.elim Or.inl (fun both => Or.inr both.symm),
        fun h => h.elim Or.inl (fun both => Or.inr both.symm)⟩
  obtain ⟨report, returned, fit, meaning⟩ := analyze_bound_language built cfg.cap.toNat cfg.deadline.toNat
    MatchRelG3CliEndpoint.wordMax clock admitted.2.2 (counterRoom built compiled) _ described
  refine ⟨built, report, compiled, ?_, fit, ?_⟩
  · simp [analyzeBinary, (gate_exact _ _ _).mpr ⟨pin, admitted⟩, parsed, compiled]
    exact finish_accepted cfg clock built report returned
  · cases kind <;> exact meaning

theorem canonical_empty_analysis_iff (mir : String) (cfg : NativeConfig) (route : Route)
    (pin : Pin.check mir = true) (admitted : route.admitted cfg) (pattern : String) (tree : Parsed) (reserve : Resources)
    (machine : reserve.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parsed : Parse.run cfg pattern = .ok tree) (space : Build.Space reserve tree)
    (clock : ObservationSupply)
    (counterRoom : ∀ built, buildOne reserve tree = some built →
      cfg.cap.toNat * RustSearchResources.fanout built.query ≤ MatchRelG3CliEndpoint.wordMax) :
    ∃ built report, buildOne reserve tree = some built ∧
      analyzeEmpty mir route cfg pattern reserve clock = some (.success report) ∧
      (report.status = .decided ↔ Fit built.profile cfg.cap.toNat cfg.deadline.toNat clock) ∧
      SoundReport (RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList) false report := by
  obtain ⟨a, compiled, language, _⟩ := compile_source_graph cfg pattern tree reserve machine parsed space
  let built : Prepared := ⟨.single a.nfa, a.side⟩
  have prepared : buildOne reserve tree = some built := by simp [buildOne, compiled, built]
  have described : RustSearchFound.witnessLanguage built.query built.profile =
      RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList := by
    ext word
    change _ ∈ RustSearchFound.witnessLanguage (.single a.nfa) a.side ↔ _
    rw [RustSearchFound.single_witness_language, language]
    rfl
  obtain ⟨report, returned, fit, meaning⟩ := analyze_bound_language built cfg.cap.toNat cfg.deadline.toNat
    MatchRelG3CliEndpoint.wordMax clock admitted.2.2 (counterRoom built prepared) _ described
  refine ⟨built, report, prepared, ?_, fit, meaning⟩
  simp [analyzeEmpty, (gate_exact _ _ _).mpr ⟨pin, admitted⟩, parsed, prepared,
    finish_accepted cfg clock built report returned]

end RegexRel.SourceRelation
