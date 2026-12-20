module

public import RegexRel.RelationModel.Driver
public import RegexRel.RelationModel.Endpoint

@[expose] public section

/-!
Resource-relative completeness for the unminimized forward relation model.
The compiler must first admit the inputs. All subsequent counts in this
module use mathematical naturals. Native counter widths are a separate gate.
-/
namespace RegexRel.RelationModel

open RegexSourceLanguage (Policy)
open RegexScalarCodec (QueryInput)
open RustNfaArena (Resources)
open RegexAbsenceCertificate (Prepared prepare counterexampleLanguage)
open RustNfaBackend (BackendReport SoundReport project foundVerdict)
open RustSearchExpand (ObservationSupply)
open RustSearchResources (Definitive fanout keyBudget)
open RustSearchWitness (decode)

def Request.onWitness : Request → Bool
  | .pair .overlap .. => true
  | _ => false

theorem parsed_polarity {p : Policy} {x : Request} {q : QueryInput}
    (read : parse p x = .ok q) : witnessVerdict q = x.onWitness := by
  cases x with
  | empty t =>
    simp only [parse] at read
    split at read <;> cases read
    rfl
  | pair k l r =>
    simp only [parse] at read
    split at read
    · contradiction
    · split at read
      · contradiction
      · cases read; cases k <;> rfl

theorem evaluated_iff (b : Prepared) (cap deadline : Nat) (clock : ObservationSupply) :
    (evaluate b cap deadline clock).verdict.isSome = true ↔ Fit b.profile cap deadline clock := by
  rw [← run_definitive_iff_fit]
  unfold evaluate
  cases ran : RustSearchDriver.run b.profile cap deadline clock with
  | none => simp [refused]
  | some r =>
    simp only [Option.some.injEq, exists_eq_left]
    cases h : r.reason <;> simp [project, Definitive, h]

theorem evaluated_sound {res : Resources} {q : QueryInput} {b : Prepared}
    (prep : prepare res q = some b) (cap deadline : Nat) (clock : ObservationSupply) :
    let out := evaluate b cap deadline clock
    SoundReport (counterexampleLanguage q) (witnessVerdict q) out ∧
    (∀ v, out.verdict = some v → (v = true ↔ Positive q)) ∧
    RustNfaBackend.validate b.profile out = some out := by
  have language := (RegexAbsenceCertificate.prepare_exact res q b prep).1
  have pol := prepared_found_polarity res q b prep
  unfold evaluate
  cases ran : RustSearchDriver.run b.profile cap deadline clock with
  | none => simp [refused, SoundReport, RustNfaBackend.validate]
  | some r =>
    have pos : 0 < cap := by
      cases cap with
      | zero => simp [RustSearchDriver.run, RustSearchInit.initSearch] at ran
      | succ => exact Nat.succ_pos _
    have sr := RustNfaBackend.backend_report_sound b.profile cap deadline (cap * fanout b.query)
      clock pos (Nat.le_refl _) r ran _ language
    rw [pol] at sr
    refine ⟨sr, ?_⟩
    cases h : r.reason with
    | found word =>
      have member := found_is_witness b.profile cap deadline clock pos r word ran h
      refine ⟨?_, (RustNfaBackend.validate_witness_accepts_generated b.profile r word h member).2⟩
      intro v hv
      simp only [project, h, Option.some.injEq, pol] at hv
      rw [← hv]
      exact witness_verdict_correct q word (language ▸ member)
    | exhausted =>
      have none := exhausted_is_empty b.profile cap deadline clock pos r ran h
      have abs := absence_verdict_correct q (language.symm.trans none)
      have polarity := (RegexAbsenceCertificate.prepare_exact res q b prep).2
      refine ⟨?_, RustNfaBackend.missing_witness_validation _ _ (by simp [project, h])⟩
      intro v hv
      simp only [project, h, Option.some.injEq, polarity] at hv
      rw [← hv]
      exact abs
    | _ => simp [project, h, RustNfaBackend.validate]

/-- The public contract distinguishes an empty witness from a missing one. -/
structure Complete (p : Policy) (x : Request) (b : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) (out : BackendReport) : Prop where
  definitive : out.verdict.isSome = true ↔ Fit b.profile cap deadline clock
  yes : out.verdict = some true ↔ Fit b.profile cap deadline clock ∧ Request.holds p x
  no : out.verdict = some false ↔ Fit b.profile cap deadline clock ∧ ¬ Request.holds p x
  unknown : out.verdict = none ↔ ¬ Fit b.profile cap deadline clock
  witnesses : SoundReport (Request.target p x) x.onWitness out
  validated : RustNfaBackend.validate b.profile out = some out

private theorem classify (answer : Option Bool) (fits holds : Prop)
    (defined : answer.isSome = true ↔ fits)
    (correct : ∀ v, answer = some v → (v = true ↔ holds)) :
    (answer = some true ↔ fits ∧ holds) ∧
    (answer = some false ↔ fits ∧ ¬ holds) ∧
    (answer = none ↔ ¬ fits) := by
  cases answer with
  | none => simp at defined; simp [defined]
  | some v =>
    have valid := correct v rfl
    cases v <;> simp_all

/-- Exact decision polarities on the original pattern strings, conditional
only on parser policy validity and successful graph admission. -/
theorem release_complete {p : Policy} {res : Resources} {x : Request}
    {cap deadline : Nat} {clock : ObservationSupply} {out : BackendReport}
    (wide : 1 ≤ p.wordMax) (repeatFits : p.maxRepeat ≤ p.wordMax)
    (ran : release p res x cap deadline clock = .ok out) :
    ∃ q b, parse p x = .ok q ∧ prepare res q = some b ∧
      Complete p x b cap deadline clock out := by
  obtain ⟨q,b,read,prep,rfl⟩ := release_ok_iff.mp ran
  obtain ⟨_,target,truth⟩ := parse_meaning wide repeatFits read
  have defn := evaluated_iff b cap deadline clock
  obtain ⟨sr,correct,valid⟩ := evaluated_sound prep cap deadline clock
  obtain ⟨yes,no,unknown⟩ := classify _ _ (Request.holds p x) defn
    (fun v h => (correct v h).trans truth)
  rw [target, parsed_polarity read] at sr
  exact ⟨q,b,read,prep,defn,yes,no,unknown,sr,valid⟩

theorem sufficient_decision {p : Policy} {res : Resources} {x : Request}
    {q : QueryInput} {b : Prepared} (read : parse p x = .ok q) (prep : prepare res q = some b)
    (cap deadline : Nat) (clock : ObservationSupply) (room : keyBudget b.query ≤ cap)
    (early : ∀ i < keyBudget b.query * (fanout b.query + 1), clock i < deadline) :
    ∃ out, release p res x cap deadline clock = .ok out ∧ out.verdict.isSome = true :=
  ⟨evaluate b cap deadline clock, release_ok_iff.mpr ⟨q,b,read,prep,rfl⟩,
    (evaluated_iff ..).mpr (sufficient_fit b.profile cap deadline clock room early)⟩

theorem finite_release {p : Policy} {res : Resources} {x : Request}
    {q : QueryInput} {b : Prepared} (read : parse p x = .ok q) (prep : prepare res q = some b) :
    ∃ out, release p res x (keyBudget b.query) 1 (fun _ => 0) = .ok out ∧ out.verdict.isSome = true :=
  sufficient_decision read prep _ _ _ (Nat.le_refl _) (fun _ _ => by decide)

/-- Two successful budgets cannot change even the spelling of the returned
witness. Transport to the common ideal queue fixes the whole backend report. -/
theorem fitted_equal (b : Prepared) {cap₁ cap₂ d₁ d₂ : Nat} {t₁ t₂ : ObservationSupply}
    (a : Fit b.profile cap₁ d₁ t₁) (c : Fit b.profile cap₂ d₂ t₂) :
    evaluate b cap₁ d₁ t₁ = evaluate b cap₂ d₂ t₂ := by
  obtain ⟨r,ran,done⟩ := (run_definitive_iff_fit ..).mpr a
  obtain ⟨s,ran',done'⟩ := (run_definitive_iff_fit ..).mpr c
  have pos : 0 < cap₁ := by
    cases cap₁ <;> first | exact Nat.succ_pos _ | simp [RustSearchDriver.run, RustSearchInit.initSearch] at ran
  have pos' : 0 < cap₂ := by
    cases cap₂ <;> first | exact Nat.succ_pos _ | simp [RustSearchDriver.run, RustSearchInit.initSearch] at ran'
  have same := Option.some.inj ((transport_definitive _ _ _ _ pos r ran done).1.symm.trans
    (transport_definitive _ _ _ _ pos' s ran' done').1)
  simp only [evaluate, ran, ran', same]

end RegexRel.RelationModel
