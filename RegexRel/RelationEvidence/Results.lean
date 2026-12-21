module

public import RegexRel.RelationEvidence.Checker
public import RegexRel.RelationModel.Certificates

/-! Bind interpreted evidence to the original request, the expected graph
and externally supplied clock. The transport supplies the encoded size
of the structured data. Neither a clock reading nor a graph is trusted
merely because it appears in a certificate. -/

@[expose] public section
namespace RegexRel.RelationEvidence

open RustSearchMachine RustSearchStorage
open RustSearchDriver (Report)
open RustSearchResources (Definitive)
open RustSearchExpand (ObservationSupply)
open SourceRelation.Checked (PollPrefix Worker)
open RegexAbsenceCertificate (Prepared prepare)
open RegexSourceLanguage (Policy)
open RelationModel (Request Fit Complete)
open RustNfaBackend (project)
open Schema (Envelope Trusted)
open RustSearchFound (RelationTag)

variable {q : Query} {i : Input q} {rows : List Row} {report : Report q}

theorem worker_agreement {mir : String} {image : SourceRelation.Checked.Image}
    (admitted : SourceRelation.Checked.decode mir = some image)
    (accepted : check i rows = some report) :
    SourceRelation.Checked.execute image i.profile i.cap i.deadline i.clock = some report := by
  obtain ⟨positive, actual, _⟩ := check_sound accepted
  exact (Worker.typed_exact (SourceRelation.Checked.worker_refines admitted q) i.profile i.cap
    i.deadline i.clock positive).trans actual

theorem worker_emits {mir : String} {image : SourceRelation.Checked.Image}
    (admitted : SourceRelation.Checked.decode mir = some image) (positive : 0 < i.cap)
    (ran : SourceRelation.Checked.execute image i.profile i.cap i.deadline i.clock = some report) :
    ∃ payload, emit i = some payload ∧ check i payload = some report := by
  rw [Worker.typed_exact (SourceRelation.Checked.worker_refines admitted q) _ _ _ _ positive] at ran
  exact emit_complete positive ran

theorem decisive_iff (accepted : check i rows = some report) :
    Definitive report ↔ Fit i.profile i.cap i.deadline i.clock := by
  classical
  exact Decidable.not_iff_not.mp (RelationModel.run_unknown_iff_not_fit _ _ _ _ _ (check_sound accepted).2.1)

theorem found_least (accepted : check i rows = some report) {word : List Scalar}
    (found : report.reason = .found word) :
    word ∈ RustSearchFound.witnessLanguage q i.profile ∧
    ∀ other ∈ RustSearchFound.witnessLanguage q i.profile, RustSearchOrder.Shortlex word other := by
  obtain ⟨pos, ran, _⟩ := check_sound accepted
  have proved := RustSearchFound.run_found_minimum i.profile i.cap i.deadline (RustSearchResources.fanout q)
    (i.cap * RustSearchResources.fanout q) i.clock pos (Nat.le_refl _)
    (RustSearchResources.outgoing_bound q) report word ran found
  exact ⟨proved.1, proved.2.1⟩

theorem closed_negative (accepted : check i rows = some report)
    (exhausted : report.reason = .exhausted) :
    RustSearchFound.witnessLanguage q i.profile = ∅ :=
  RelationModel.exhausted_is_empty _ _ _ _ (check_sound accepted).1 _ (check_sound accepted).2.1 exhausted

theorem observations (accepted : check i rows = some report) :
    PollPrefix i.clock i.deadline 0 report.after.observations
      (SourceRelation.Checked.Stop.timedOut report.reason) := by
  obtain ⟨positive, checked, _⟩ := check_sound accepted
  have same : Worker.Refines (query := q) SourceRelation.Search.run := fun _ _ _ _ _ => rfl
  exact Worker.first_clock_stop same i.profile i.cap i.deadline i.clock positive report
    ((SourceRelation.Search.run_exact _ _ _ _ positive).trans checked)

theorem first_deadline (accepted : check i rows = some report)
    (late : SourceRelation.Checked.Stop.timedOut report.reason = true) :
    0 < report.after.observations ∧
    (∀ k, k < report.after.observations - 1 → i.clock k < i.deadline) ∧
    i.deadline ≤ i.clock (report.after.observations - 1) ∧
    (project i.profile report).verdict = none ∧ ¬ Fit i.profile i.cap i.deadline i.clock := by
  obtain ⟨_, earlier, last⟩ := observations accepted
  obtain ⟨nonempty, missed⟩ := last late
  rw [late] at earlier
  refine ⟨nonempty, fun k lt => earlier k (Nat.zero_le _) lt, missed, ?_, ?_⟩
  · cases stop : report.reason <;> simp [SourceRelation.Checked.Stop.timedOut, project, stop] at late ⊢
  · rw [← decisive_iff accepted]
    cases stop : report.reason <;> simp [SourceRelation.Checked.Stop.timedOut, Definitive, stop] at late ⊢

theorem first_refusal (accepted : check i rows = some report) {parent : Nat} {later : List Scalar}
    (refused : report.reason = .stateLimit parent later) :
    report.after.store.nodes.length = i.cap ∧ report.after.store.visited.length = i.cap + 1 ∧
    (∃ key, StoreWF (forCap i.cap) report.after.store (some key) ∧ key ∉ allocatedKeys report.after.store) ∧
    (∀ k, k < report.after.observations → i.clock k < i.deadline) ∧
    (project i.profile report).verdict = none ∧ ¬ Fit i.profile i.cap i.deadline i.clock := by
  obtain ⟨pos, ran, _⟩ := check_sound accepted
  obtain ⟨full, extra, pending⟩ := RelationModel.limit_is_first_excess_key _ _ _ _ pos _ _ _ ran refused
  have timely := (observations accepted).2.1
  rw [refused] at timely
  refine ⟨full, extra, pending, fun k lt => timely k (Nat.zero_le _) (by simpa
    [SourceRelation.Checked.Stop.timedOut] using lt), by simp [project, refused], ?_⟩
  rw [← decisive_iff accepted]
  simp [Definitive, refused]

/-- The wire reader must supply the measured byte count, including the
header. The verifier counts rows itself and checks the bound graph. -/
structure Context where
  request : Request
  policy : Policy
  grammarRevision : Nat
  pins : Schema.PinBinding
  limits : Schema.Limits
  byteSize : Schema.Header → List Row → Nat

def expected (ctx : Context) (i : Input q) : Trusted (List Row) :=
  ⟨⟨Schema.currentVersion, ctx.request, Schema.Grammar.ofPolicy ctx.grammarRevision ctx.policy,
    Schema.GraphBinding.ofQuery q, ctx.pins, i.cap, i.deadline⟩, ctx.limits, ctx.byteSize, List.length⟩

def checkBound (ctx : Context) (i : Input q) (record : Envelope (List Row)) : Option (Report q) :=
  (Schema.unwrap (expected ctx i) record).bind (check i)

theorem bound_exact {ctx : Context} {record : Envelope (List Row)} :
    checkBound ctx i record = some report ↔
      Schema.Bound (expected ctx i) record ∧ check i record.payload = some report := by
  unfold checkBound
  by_cases ok : Schema.Bound (expected ctx i) record <;> simp [Schema.unwrap, ok]

theorem bound_emission (ctx : Context) (accepted : check i rows = some report)
    (bytes : ctx.byteSize (expected ctx i).header rows ≤ ctx.limits.bytes)
    (count : rows.length ≤ ctx.limits.records) :
    checkBound ctx i (Schema.wrap (expected ctx i) rows) = some report := by
  rw [checkBound, Schema.unwrap_wrap _ _ rfl bytes count]
  exact accepted

def inputFor (b : Prepared) (cap deadline : Nat) (clock : ObservationSupply) : Input b.query :=
  ⟨b.profile, cap, deadline, clock⟩

theorem original_text {ctx : Context} {record : Envelope (List Row)}
    {x : RegexScalarCodec.QueryInput} {b : Prepared} {cap deadline : Nat} {clock : ObservationSupply}
    {actual : Report b.query} {rs : RustNfaArena.Resources}
    (wide : 1 ≤ ctx.policy.wordMax) (repeats : ctx.policy.maxRepeat ≤ ctx.policy.wordMax)
    (read : RelationModel.parse ctx.policy ctx.request = .ok x) (built : prepare rs x = some b)
    (accepted : checkBound ctx (inputFor b cap deadline clock) record = some actual) :
    Complete ctx.policy ctx.request b cap deadline clock (project b.profile actual) ∧
    ∀ word tag, ((project b.profile actual).witness.map RustSearchWitness.decode = some word ∧
        (project b.profile actual).relation = some tag) ↔
      Fit b.profile cap deadline clock ∧ word ∈ Request.target ctx.policy ctx.request ∧
      (∀ other ∈ Request.target ctx.policy ctx.request, RustSearchOrder.Shortlex word other) ∧
      RegexWitnessCertificate.TagMeaning x word tag := by
  have ran : RustSearchDriver.run b.profile cap deadline clock = some actual :=
    (check_sound (bound_exact.mp accepted).2).2.1
  have released : RelationModel.release ctx.policy rs ctx.request cap deadline clock =
      .ok (project b.profile actual) :=
    RelationModel.release_ok_iff.mpr ⟨x, b, read, built, by simp [RelationModel.evaluate, ran]⟩
  obtain ⟨y, c, parsed, prepared, correct⟩ := RelationModel.release_complete wide repeats released
  have eq := Except.ok.inj (parsed.symm.trans read)
  subst y
  have eq := Option.some.inj (prepared.symm.trans built)
  subst c
  exact ⟨correct, RelationModel.certificate_iff correct built⟩

end RegexRel.RelationEvidence
