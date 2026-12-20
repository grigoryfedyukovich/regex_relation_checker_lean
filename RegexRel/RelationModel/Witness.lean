module

public import RegexRel.RelationModel.Semantics
public import RegexRel.RustSearchResources

@[expose] public section

namespace RegexRel.RelationModel

open RegexScalarCodec (QueryInput)
open RegexAbsenceCertificate (Prepared prepare counterexampleLanguage absenceVerdict)
open RegexWitnessCertificate (TagMeaning)
open RustNfaArena (Resources)
open RustNfaBackend (BackendReport project replayTag validate)
open RustSearchDriver (DriverTrace Report)
open RustSearchExpand (ObservationSupply)
open RustSearchFound (RelationTag witnessLanguage)
open RustSearchInit (State)
open RustSearchMachine (Query Profile)
open RustSearchStorage (nodeAt)
open RustSearchWitness (reconstruct encode decode)

private theorem tagged_word_mem (request : QueryInput) (word : List Scalar) (tag : RelationTag)
    (accepted : TagMeaning request word tag) : word ∈ counterexampleLanguage request := by
  cases request with
  | single operand =>
    cases tag with
    | accepted => exact accepted
    | overlap | leftOnly | rightOnly => exact False.elim accepted
  | paired kind left right =>
    cases kind <;> cases tag <;>
      simp only [TagMeaning, counterexampleLanguage, RustNfaBackend.relationLanguage,
        Set.mem_union] at accepted ⊢
    all_goals first | exact accepted | exact Or.inl accepted |
      exact Or.inr ⟨accepted.2, accepted.1⟩

private theorem tag_unique (request : QueryInput) (word : List Scalar) (first second : RelationTag)
    (ha : TagMeaning request word first) (hb : TagMeaning request word second) :
    first = second := by
  cases request with
  | single operand => cases first <;> cases second <;> simp_all [TagMeaning]
  | paired kind left right => cases kind <;> cases first <;> cases second <;> simp_all [TagMeaning]

/-- Rechecking a concrete word recovers exactly its tag in the original
operands. This describes the validator for supplied words as well as for the
search's own witness. -/
theorem validate_word_iff (resources : Resources) (request : QueryInput) (built : Prepared)
    (prepared : prepare resources request = some built) (word : List Scalar) (tag : RelationTag) :
    replayTag built.query built.profile word = some tag ↔ TagMeaning request word tag := by
  constructor
  · exact RegexWitnessCertificate.prepared_tag_meaning resources request built prepared word tag
  · intro specifies
    have accepted := (replay_acceptance_iff resources request built prepared word).mpr
      (tagged_word_mem request word tag specifies)
    obtain ⟨actual, ran⟩ := Option.isSome_iff_exists.mp accepted
    have meaning := RegexWitnessCertificate.prepared_tag_meaning resources request built prepared word actual ran
    rw [tag_unique request word actual tag meaning specifies] at ran
    exact ran

private def RebuiltFound {query : Query} (report : Report query) : Prop :=
  match report.reason with
  | .found word => ∃ id, id < report.after.store.nodes.length ∧
      reconstruct report.after.store id = some word ∧ word.length ≤ id
  | _ => True

private theorem trace_found_rebuilt {query : Query} {profile : Profile query} {cap deadline : Nat}
    {clock : ObservationSupply} {initial : State query} {next : Nat} {report : Report query}
    (trace : DriverTrace profile cap deadline clock initial next report) :
    RebuiltFound report := by
  induction trace with
  | @found before active index word node visit fetched reconstructed _ =>
    have bound := (List.getElem?_eq_some_iff.mp fetched).1
    exact ⟨index, bound, reconstructed,
      (RustSearchWitness.reconstruct_length active.store visit.ready.parents index bound word reconstructed).1⟩
  | advance _ _ _ _ _ _ ih => exact ih
  | exhausted | headTimeout | expansionTimeout | stateLimit => trivial

/-- A returned witness replays its predecessor chain within the actual
allocated arena and is shorter than both the configured cap and the finite
universe of canonical keys. -/
theorem found_reconstruction {query : Query} (profile : Profile query) (cap deadline wordMax : Nat)
    (clock : ObservationSupply) (positive : 0 < cap)
    (arithmetic : cap * RustSearchResources.fanout query ≤ wordMax)
    (report : Report query) (word : List Scalar)
    (ran : RustSearchDriver.run profile cap deadline clock = some report)
    (found : report.reason = .found word) :
    ∃ id, reconstruct report.after.store id = some word ∧ word.length ≤ id ∧
      id < report.after.store.nodes.length ∧ report.after.store.nodes.length ≤ cap ∧
      report.after.store.nodes.length ≤ RustSearchResources.keyBudget query := by
  obtain ⟨actual, initial, checked, safe, _, trace⟩ :=
    RustSearchDriver.run_with_trace profile cap deadline (RustSearchResources.fanout query) wordMax
      clock positive arithmetic (RustSearchResources.outgoing_bound query)
  obtain rfl := Option.some.inj (checked.symm.trans ran)
  have rebuilt := trace_found_rebuilt trace
  unfold RebuiltFound at rebuilt
  rw [found] at rebuilt
  obtain ⟨id, inArena, reconstructed, length⟩ := rebuilt
  unfold RustSearchDriver.StoreSafe at safe
  rw [found] at safe
  refine ⟨id, reconstructed, length, inArena, safe.store.nodesFit, ?_⟩
  rw [← safe.counts]
  exact RustSearchResources.visited_key_bound safe.store

/-- Canonical forward witnesses certify their original query, minimize
scalar shortlex (hence length), and pass the independent membership replay.
The returned word is counted in Unicode scalars. -/
theorem canonical_witness_correct (resources : Resources) (request : QueryInput) (built : Prepared)
    (prepared : prepare resources request = some built) (cap deadline : Nat)
    (clock : ObservationSupply) (report : Report built.query) (word : List Scalar)
    (ran : RustSearchDriver.run built.profile cap deadline clock = some report)
    (found : report.reason = .found word) :
    word ∈ counterexampleLanguage request ∧
      (∀ alternative ∈ counterexampleLanguage request, RustSearchOrder.Shortlex word alternative) ∧
      (∀ alternative ∈ counterexampleLanguage request, word.length ≤ alternative.length) ∧
      word.length < cap ∧ word.length < RustSearchResources.keyBudget built.query ∧
      decode (encode word) = word ∧ (encode word).length = word.length ∧
      (project built.profile report).verdict = some (witnessVerdict request) ∧
      (project built.profile report).witness = some (encode word) ∧
      validate built.profile (project built.profile report) = some (project built.profile report) ∧
      ∃ tag, (project built.profile report).relation = some tag ∧ TagMeaning request word tag := by
  have positive : 0 < cap := by
    cases cap with
    | zero => simp [RustSearchDriver.run, RustSearchInit.zero_cap_rejected] at ran
    | succ => exact Nat.succ_pos _
  let work := cap * RustSearchResources.fanout built.query
  have arithmetic : cap * RustSearchResources.fanout built.query ≤ work := le_rfl
  obtain ⟨meaning, _⟩ := RegexAbsenceCertificate.prepare_exact resources request built prepared
  obtain ⟨valid, minimum, _, decoded, codeLength⟩ :=
    RustSearchFound.run_found_minimum built.profile cap deadline (RustSearchResources.fanout built.query)
      work clock positive arithmetic (RustSearchResources.outgoing_bound built.query) report word ran found
  obtain ⟨id, _, length, inArena, nodesFit, finite⟩ :=
    found_reconstruction built.profile cap deadline work clock positive arithmetic report word ran found
  obtain ⟨present, checked⟩ := RustNfaBackend.validate_witness_accepts_generated built.profile report word found valid
  rw [meaning] at valid minimum
  have yes := (replay_acceptance_iff resources request built prepared word).mpr valid
  obtain ⟨tag, replayed⟩ := Option.isSome_iff_exists.mp yes
  have verdict := prepared_found_polarity resources request built prepared
  refine ⟨valid, minimum, fun alternative inside => RustSearchOrder.shortlex_length (minimum alternative inside),
    length.trans_lt (inArena.trans_le nodesFit), length.trans_lt (inArena.trans_le finite), decoded,
    codeLength, ?_, present, checked, tag, ?_, (validate_word_iff resources request built prepared word tag).mp replayed⟩
  · simp [project, found, verdict]
  · simp [project, found, replayed]

theorem unique_minimum {language : Set (List Scalar)} {first second : List Scalar}
    (firstMem : first ∈ language) (secondMem : second ∈ language)
    (firstMinimum : ∀ word ∈ language, RustSearchOrder.Shortlex first word)
    (secondMinimum : ∀ word ∈ language, RustSearchOrder.Shortlex second word) :
    first = second := by
  have same : RustSearchOrder.scalars first = RustSearchOrder.scalars second :=
    WordOrder.antisymm (firstMinimum second secondMem) (secondMinimum first firstMem)
  exact List.map_injective_iff.mpr (fun _ _ h => Subtype.ext h) same

theorem empty_word_is_first {language : Set (List Scalar)} {word : List Scalar}
    (empty : [] ∈ language) (minimum : ∀ alternative ∈ language, RustSearchOrder.Shortlex word alternative) :
    word = [] := by
  have length := RustSearchOrder.shortlex_length (minimum [] empty)
  exact List.length_eq_zero_iff.mp (by simpa using length)

/-- The reported Boolean is equivalent to the named language predicate on
definitive runs, and the backend reports precisely the appropriate polarity. -/
theorem prepared_report_correct (resources : Resources) (request : QueryInput) (built : Prepared)
    (prepared : prepare resources request = some built) (cap deadline : Nat)
    (clock : ObservationSupply) (report : Report built.query)
    (ran : RustSearchDriver.run built.profile cap deadline clock = some report) :
    let receipt := project built.profile report
    (RustSearchResources.Definitive report →
      ∃ verdict : Bool, receipt.verdict = some verdict ∧ (verdict = true ↔ Positive request)) ∧
    RustNfaBackend.SoundReport (counterexampleLanguage request) (witnessVerdict request) receipt := by
  have positive : 0 < cap := by
    cases cap with
    | zero => simp [RustSearchDriver.run, RustSearchInit.zero_cap_rejected] at ran
    | succ => exact Nat.succ_pos _
  let work := cap * RustSearchResources.fanout built.query
  have arithmetic : cap * RustSearchResources.fanout built.query ≤ work := le_rfl
  obtain ⟨language, absence⟩ := RegexAbsenceCertificate.prepare_exact resources request built prepared
  have polarity := prepared_found_polarity resources request built prepared
  have reportSound := RustNfaBackend.backend_report_sound built.profile cap deadline work
    clock positive arithmetic report ran _ language
  rw [polarity] at reportSound
  refine ⟨?_, reportSound⟩
  intro definitive
  cases stop : report.reason with
  | found word =>
    obtain ⟨valid, _, _, _, _⟩ := RustSearchFound.run_found_minimum built.profile cap deadline
      (RustSearchResources.fanout built.query) work clock positive arithmetic
      (RustSearchResources.outgoing_bound built.query) report word ran stop
    exact ⟨witnessVerdict request, by simp [project, stop, polarity],
      witness_verdict_correct request word (language ▸ valid)⟩
  | exhausted =>
    have absent := RustSearchExhausted.run_exhausted_no_witness built.profile cap deadline
      (RustSearchResources.fanout built.query) work clock positive arithmetic
      (RustSearchResources.outgoing_bound built.query) report ran stop
    exact ⟨absenceVerdict request, by simp [project, stop, absence],
      absence_verdict_correct request (language ▸ absent)⟩
  | timeoutHead | timeoutExpansion | stateLimit =>
    simp [RustSearchResources.Definitive, stop] at definitive

end RegexRel.RelationModel
