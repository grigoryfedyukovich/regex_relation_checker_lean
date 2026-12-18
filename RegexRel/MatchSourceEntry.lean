module

public import RegexRel.MatchReportValidation
public import RegexRel.RustParserComplete

@[expose] public section
namespace RegexRel.MatchSourceEntry

open RustNfaArena RustNfaMatch
open RustPublicParsedMatch (sourceWord)
open RustSearchExpand (ObservationSupply)
open RegexSourceLanguage (Policy PatternLanguage TextAdmission)
open RustParserAnchors (checkedWhole)
open RustParserLeaves (Failure)
open RustParserComplete (SyntaxFault UnsupportedFault)
open MatchPolledLoop (backend backend_eq)
open MatchExactAdmission (Charges exact_completion)
open MatchReportValidation

inductive Result where
  | syntaxError (error : Failure)
  | unsupported (error : Failure) (report : PublicReport)
  | returned (report : PublicReport)

def unsupportedReport (cap d : Nat) : PublicReport :=
  ⟨⟨.unsupported, none, "RR_UNSUPPORTED", some "regex"⟩, 0, 0, 0, cap, d⟩

/-- Projection of the default Match entry point. The outer option accounts
for partial model operations, including graph construction outside its envelope. -/
def entry (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (clock : ObservationSupply) : Option Result :=
  match checkedWhole policy pattern with
  | .error err =>
    match err.reason.category with
    | .unsupported => some (.unsupported err (unsupportedReport cap d))
    | .syntax => some (.syntaxError err)
  | .ok out => do
    let g ← RustNfaCompile.fromExpr resources out.expr
    let result ← publish g resources.stateSlots cap d clock s
    return .returned result

theorem rejected {policy pattern err} (failed : checkedWhole policy pattern = .error err)
    (resources : Resources) (s : String) (cap d : Nat) (clock : ObservationSupply) :
    ¬ TextAdmission policy pattern.toList ∧
    ((SyntaxFault err.reason ∧ entry policy resources pattern s cap d clock =
        some (.syntaxError err)) ∨
     (UnsupportedFault err.reason ∧ entry policy resources pattern s cap d clock =
        some (.unsupported err (unsupportedReport cap d)))) := by
  refine ⟨(RustParserComplete.parse_complete_and_rejection_exact policy pattern).2.mpr
    ⟨err, failed, RustParserComplete.rejection_classification _⟩, ?_⟩
  rw [RustParserComplete.syntax_fault_classification,
    RustParserComplete.unsupported_fault_classification, entry, failed]
  cases h : err.reason.category <;> simp [h]

/-- A decision certifies both the polarity and the fields the caller sees.
The default backend has two possible causes of an inconclusive result. -/
def Spec (s : String) (member : Prop) (f : Fields) : Prop :=
  match f.verdict with
  | .yes => member ∧ f.witness = some ⟨s, "in_language", s.length⟩ ∧ f.id = "match.yes"
  | .no => ¬ member ∧ f.witness = none ∧ f.id = "match.no" ∧ f.input = some s
  | .unknown => f.witness = none ∧ (f.id = "match.timeout" ∨ f.id = "match.state_limit")
  | .unsupported => False

theorem output_spec {stop : Stop} {member : Prop} (s : String)
    (correct : ∀ b, stop = .decided b → (b = true ↔ member)) :
    Spec s member (output s stop) := by
  cases stop with
  | decided b =>
    have h := correct b rfl
    cases b <;> simp [output, Spec] at h ⊢ <;> exact h
  | timeout | stateLimit => simp [output, Spec]

def Decisive (f : Fields) : Prop := f.verdict = .yes ∨ f.verdict = .no

theorem decision_iff (s : String) (stop : Stop) :
    Decisive (output s stop) ↔ ∃ b, stop = .decided b := by
  cases stop with
  | decided b => cases b <;> simp [Decisive, output]
  | timeout | stateLimit => simp [Decisive, output]

theorem verdicts_iff {s member f} (spec : Spec s member f) (definite : Decisive f) :
    (f.verdict = .yes ↔ member) ∧ (f.verdict = .no ↔ ¬ member) := by
  rcases definite with yes | no
  · simp [Spec, yes] at spec
    simp [yes, spec.1]
  · simp [Spec, no] at spec
    simp [no, spec.1]

theorem entry_contract (policy : Policy) (resources : Resources) (pattern s : String)
    (cap d : Nat) (clock : ObservationSupply) (out : RustParserRecursive.Parsed)
    (sameWord : resources.wordMax = policy.wordMax) (positiveWord : 1 ≤ policy.wordMax)
    (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : checkedWhole policy pattern = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr) :
    ∃ g start keys r,
      RustNfaCompile.fromExpr resources out.expr = some g ∧
      RustNfaStep.startSubset g resources.stateSlots = some start ∧
      prefixStates g resources.stateSlots (sourceWord s) start = some keys ∧
      backend g resources.stateSlots cap d clock s = some r ∧
      entry policy resources pattern s cap d clock = some (.returned (render g cap d s r)) ∧
      Charges s.length r ∧ r.position.seen.card ≤ s.length + 1 ∧ r.transitions ≤ s.length ∧
      Spec s (sourceWord s ∈ PatternLanguage policy pattern.toList) (output s r.stop) ∧
      (Decisive (output s r.stop) ↔
        keys.toFinset.card ≤ max 1 cap ∧ ∀ i, i < s.length → clock i < d) ∧
      (s.length + 1 ≤ cap → (∀ i, i < s.length → clock i < d) →
        Decisive (output s r.stop)) := by
  obtain ⟨g,built,wf,_,_,meaning⟩ := RustParserSound.parsed_compilation policy pattern out
    resources sameWord positiveWord repeatFits parsed room
  obtain ⟨start,first,sorted,_⟩ := RustNfaStep.start_semantic wf resources.stateSlots wf.stateSlots
  obtain ⟨keys,computed,route,_⟩ :=
    checked_prefix_states (word := sourceWord s) wf wf.stateSlots sorted
  obtain ⟨r,exec⟩ := run_total (cap := cap) (deadline := d) (clock := clock)
    (word := sourceWord s) wf wf.stateSlots
  have ran : backend g resources.stateSlots cap d clock s = some r := by
    rwa [backend_eq]
  obtain ⟨published,charges,visited,generated,sound⟩ := checked_report wf wf.stateSlots ran
  have complete := exact_completion (cap := cap) (clock := clock) (d := d)
    (s := s) wf wf.stateSlots first route
  have criterion : Decisive (output s r.stop) ↔
      keys.toFinset.card ≤ max 1 cap ∧ ∀ i, i < s.length → clock i < d := by
    rw [decision_iff, ← complete, ran]
    simp
  refine ⟨g,start,keys,r,built,first,computed,ran,?_,charges,visited,generated,?_,criterion,?_⟩
  · simp [entry, parsed, built, published]
  · apply output_spec
    intro b decided
    exact (sound b decided).trans (((interpret g wf).accepts_iff_mathlib _).symm.trans (meaning _))
  · intro fits timely
    have count := route_count route
    rw [MatchSubjectIdentity.source_length] at count
    exact criterion.mpr ⟨(List.toFinset_card_le _).trans (by omega), timely⟩

end RegexRel.MatchSourceEntry
