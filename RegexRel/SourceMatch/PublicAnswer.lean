module

public import RegexRel.SourceMatch.PublicRun
public import RegexRel.SourceMatch.BuildCapacity
public import RegexRel.SourceMatch.ReportFields

/-! A resource test that does not call the analyzer, timed worker or validator. -/

@[expose] public section
namespace RegexRel.SourceMatch.Public

open MatchRelG3RawNfa (NativeConfig resultRecord profile_exact Fits)
open RustNfaArena (Resources Nfa NfaWF interpret)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open RustParserAnchors (eraseAnchors)
open MatchReport (Record)
open MatchRelE3 (Profile)

def Member (cfg : NativeConfig) (pattern subject : String) : Prop :=
  sourceWord subject ∈ RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList

def Ideal (rs : Resources) (cfg : NativeConfig) (pattern subject : String)
    (tree : Parsed) (g : Nfa) (profile : Profile) : Prop :=
  ParserSites.parse cfg.policy pattern = .ok tree ∧
    RustNfaCompile.fromExpr rs (eraseAnchors tree.expr) = some g ∧
    MatchRelG1.idealProfile .nfa rs g (eraseAnchors tree.expr) .forward subject = some profile

def Fit (rs : Resources) (t : Time) (cfg : NativeConfig) (pattern subject : String) : Prop :=
  ∃ tree g profile, Ideal rs cfg pattern subject tree g profile ∧
    Fits profile t.worker cfg.cap.toNat cfg.deadline.toNat

structure Answer (fit member : Prop) (y : Record) : Prop where
  definite : (y.verdict = .yes ∨ y.verdict = .no) ↔ fit
  yes : y.verdict = .yes ↔ fit ∧ member
  no : y.verdict = .no ↔ fit ∧ ¬ member
  unknown : y.verdict = .unknown ↔ ¬ fit

variable {rs : Resources} {cfg : NativeConfig} {t : Time} {pattern subject : String}
  {tree : Parsed} {g : Nfa} {profile : Profile} {r : RustNfaMatch.Report}

theorem Ideal.fit (h : Ideal rs cfg pattern subject tree g profile) :
    Fit rs t cfg pattern subject ↔ Fits profile t.worker cfg.cap.toNat cfg.deadline.toNat := by
  constructor
  · rintro ⟨b,k,p,⟨parsed,built,ideal⟩,ok⟩
    rw [h.1] at parsed
    obtain rfl := Except.ok.inj parsed
    rw [h.2.1] at built
    obtain rfl := Option.some.inj built
    rw [h.2.2] at ideal
    obtain rfl := Option.some.inj ideal
    exact ok
  · exact fun ok => ⟨_,_,_,h,ok⟩

theorem answer_of_stop {y : Record} {fit member : Prop}
    (yes : y.verdict = .yes ↔ r.stop = .decided true)
    (no : y.verdict = .no ↔ r.stop = .decided false)
    (unknown : y.verdict = .unknown ↔ r.stop = .timeout ∨ ∃ key, r.stop = .stateLimit key)
    (complete : (∃ b, r.stop = .decided b) ↔ fit)
    (correct : ∀ b, r.stop = .decided b → (b = true ↔ member)) : Answer fit member y := by
  rw [← complete]
  constructor
  · rw [yes,no]
    cases r.stop with
    | decided b => cases b <;> simp
    | _ => simp
  · rw [yes]
    constructor
    · exact fun h => ⟨⟨true,h⟩,(correct true h).mp rfl⟩
    · rintro ⟨⟨b,h⟩,mem⟩
      exact (correct b h).mpr mem ▸ h
  · rw [no]
    constructor
    · exact fun h => ⟨⟨false,h⟩,fun mem => Bool.noConfusion ((correct false h).mpr mem)⟩
    · rintro ⟨⟨b,h⟩,absent⟩
      cases b with
      | false => exact h
      | true => exact (absent ((correct true h).mp rfl)).elim
  · rw [unknown]
    cases r.stop <;> simp

theorem ideal_answer (parsed : ParserSites.parse cfg.policy pattern = .ok tree)
    (compiled : RustNfaCompile.fromExpr rs (eraseAnchors tree.expr) = some g)
    (wf : NfaWF rs g)
    (language : (interpret g wf).toMathlib.accepts = RegexSourceLanguage.PatternLanguage cfg.policy pattern.toList)
    (ran : NfaProfile.Runs (invocation rs t.worker cfg g subject) r)
    (stop : NfaProfile.Exact (invocation rs t.worker cfg g subject) r) :
    (∃ profile, Ideal rs cfg pattern subject tree g profile) ∧
    (Fit rs t cfg pattern subject ↔ NfaProfile.Fit (invocation rs t.worker cfg g subject)) ∧
    Answer (Fit rs t cfg pattern subject) (Member cfg pattern subject)
      (resultRecord cfg t.measured g t.worker subject r) := by
  obtain ⟨p, worker, ideal, backend, complete, correct, _⟩ :=
    profile_exact wf t.worker cfg.cap.toNat cfg.deadline.toNat subject (eraseAnchors tree.expr)
  rw [MatchPolledLoop.backend_eq] at backend
  have eq : worker = r := Option.some.inj (backend.symm.trans ran)
  subst worker
  have h : Ideal rs cfg pattern subject tree g p := ⟨parsed,compiled,ideal⟩
  have decides := complete.trans (h.fit (t := t)).symm
  obtain ⟨yes,no,unknown⟩ := MatchRelG3RawNfa.report_status cfg t.measured g t.worker subject r
  refine ⟨⟨p,h⟩,decides.symm.trans stop.decides,answer_of_stop yes no unknown decides ?_⟩
  intro b d
  rw [Member, ←language]
  exact correct b d

end RegexRel.SourceMatch.Public
