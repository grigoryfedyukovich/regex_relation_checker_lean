import RegexRel.OneReader.RelationDispatchSingleValidationSound
import RegexRel.RelationModel.Release

namespace RegexRel.OneReader.RelationDispatch
open RelationSearch
open RustNfaArena (Nfa NfaWF interpret)
open RustSearchMachine (Side)
open RustSearchDriver (Report)
open RustSearchFound (witnessLanguage)
open RustNfaBackend (BackendReport SoundReport project)
open RustSearchResources (Definitive fanout)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open TimedWorker (graphReserve)
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

/-- A pure source-level classification theorem, independent of native code. -/
theorem empty_report_polarities {L : Set (List Scalar)} {out : BackendReport}
    (sound : SoundReport L false out) :
    ∀ bit, out.verdict = some bit → (bit = true ↔ L = ∅) := by
  intro bit verdict
  cases status : out.status with
  | decided =>
    change _ at sound
    rw [SoundReport,status] at sound
    rcases sound with ⟨text,negative,_,member,_,_⟩ | ⟨positive,_,empty⟩
    · have eq : bit = false := Option.some.inj (verdict.symm.trans negative)
      subst bit
      have nonempty : L ≠ ∅ := by intro e; rw [e] at member; exact member
      simp [nonempty]
    · have eq : bit = true := Option.some.inj (verdict.symm.trans positive)
      subst bit
      simp [empty]
  | timeout =>
    rw [SoundReport,status] at sound
    rw [sound.1] at verdict
    contradiction
  | stateLimit =>
    rw [SoundReport,status] at sound
    rw [sound.1] at verdict
    contradiction

theorem empty_classify {out : BackendReport} {L : Set (List Scalar)} {fits : Prop}
    (defined : out.verdict.isSome = true ↔ fits)
    (correct : ∀ bit, out.verdict = some bit → (bit = true ↔ L = ∅)) :
    (out.verdict = some true ↔ fits ∧ L = ∅) ∧
    (out.verdict = some false ↔ fits ∧ ¬ L = ∅) ∧
    (out.verdict = none ↔ ¬ fits) := by
  cases h : out.verdict with
  | none =>
    have no : ¬ fits := by intro f; have yes := defined.mpr f; simp [h] at yes
    simp [h,no]
  | some bit =>
    have yes := defined.mp (by simp [h])
    have polar := correct bit h
    cases bit with
    | false =>
      have nonempty : L ≠ ∅ := by intro e; exact Bool.noConfusion (polar.mpr e)
      simp [h,yes,nonempty]
    | true =>
      have empty := polar.mp rfl
      simp [h,yes,empty]

theorem single_out_defined {g : Nfa} (profile : Side g) (cap deadline : Nat) (svc : Services)
    (report : Report (.single g))
    (ran : RustSearchDriver.run (query:=.single g) profile cap deadline (singleObservation svc) = some report) :
    (project (query:=.single g) profile report).verdict.isSome = true ↔
      RelationModel.Fit (query:=.single g) profile cap deadline (singleObservation svc) := by
  have same : (project (query:=.single g) profile report).verdict.isSome = true ↔ Definitive report := by
    cases reason : report.reason <;> simp [project,reason,Definitive,RustNfaBackend.foundVerdict]
  rw [same,← RelationModel.run_definitive_iff_fit]
  constructor
  · intro done; exact ⟨report,ran,done⟩
  · rintro ⟨actual,h,done⟩
    have eq := Option.some.inj (h.symm.trans ran)
    exact eq ▸ done

/-- Soundness, exact resource-fit polarities and validator fixed point for
the actual canonical singleton graph and independently computed source run. -/
theorem empty_source_complete {cfg : NativeConfig} {pattern : String} {g : Nfa}
    (wf : NfaWF (graphReserve g) g)
    (language : ∀ word, word ∈ (interpret g wf).toMathlib.accepts ↔
      word ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList)
    (svc : Services) (cap deadline : Nat) (positive : 0 < cap)
    (report : Report (.single g))
    (model : SourceRelation.Search.run (query:=.single g) (tightSide g wf) cap deadline (singleObservation svc) = some report) :
    RelationModel.Complete cfg.policy (.empty pattern)
      (⟨.single g,tightSide g wf⟩ : Prepared) cap deadline (singleObservation svc)
      (project (query:=.single g) (tightSide g wf) report) := by
  let profile : Side g := tightSide g wf
  let L := RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList
  have lang : witnessLanguage (.single g) profile = L := by
    ext word
    exact (RustSearchFound.single_witness_language g profile word).trans (language word)
  have ran := (SourceRelation.Search.run_exact (query:=.single g) profile cap deadline (singleObservation svc) positive).symm.trans model
  have snd : SoundReport L false (project (query:=.single g) profile report) :=
    RustNfaBackend.backend_report_sound (query:=.single g) profile cap deadline (cap*fanout (.single g))
      (singleObservation svc) positive (Nat.le_refl _) report ran L lang
  have defined := single_out_defined profile cap deadline svc report ran
  have polar := empty_classify defined (empty_report_polarities snd)
  have valid : RustNfaBackend.validate (query:=.single g) profile (project (query:=.single g) profile report) =
      some (project (query:=.single g) profile report) := by
    cases reason : report.reason with
    | found word =>
      exact (RustNfaBackend.found_report_minimum (query:=.single g) profile cap deadline (cap*fanout (.single g))
        (singleObservation svc) positive (Nat.le_refl _) report word ran reason).2.1
    | exhausted | timeoutHead | timeoutExpansion | stateLimit =>
      simp only [project,reason,RustNfaBackend.validate]
  exact ⟨defined,polar.1,polar.2.1,polar.2.2,snd,valid⟩

end RegexRel.OneReader.RelationDispatch
