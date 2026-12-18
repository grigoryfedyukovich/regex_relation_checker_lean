module

public import RegexRel.MatchExactAdmission

@[expose] public section
namespace RegexRel.MatchReportValidation

open RustNfaArena RustNfaMatch
open RustPublicParsedMatch (sourceWord)
open RustSearchExpand (ObservationSupply)
open MatchPolledLoop (backend backend_eq)
open MatchExactAdmission (Charges exact_charges)

inductive Verdict where
  | yes | no | unknown | unsupported
  deriving DecidableEq

structure Witness where
  value : String
  relation : String
  codepoints : Nat

structure Fields where
  verdict : Verdict
  witness : Option Witness
  id : String
  input : Option String

structure PublicReport where
  fields : Fields
  leftStates : Nat
  visited : Nat
  generated : Nat
  cap : Nat
  timeout : Nat

/-- Selected report fields on the default automata backend. -/
def output (s : String) : Stop → Fields
  | .decided true => ⟨.yes, some ⟨s, "in_language", s.length⟩, "match.yes", none⟩
  | .decided false => ⟨.no, none, "match.no", some s⟩
  | .timeout => ⟨.unknown, none, "match.timeout", none⟩
  | .stateLimit _ => ⟨.unknown, none, "match.state_limit", none⟩

def render (g : Nfa) (cap d : Nat) (s : String) (r : Report) : PublicReport :=
  ⟨output s r.stop, g.states.length, r.position.seen.card, r.transitions, cap, d⟩

def claim : Verdict → Option Bool
  | .yes => some true
  | .no => some false
  | _ => none

/-- The validator checks the verdict against the input. Witness identity is
guaranteed by the default report producer, not by the Boolean comparison. -/
def validate (g : Nfa) (slots : Nat) (s : String) (fields : Fields) : Option Bool :=
  match claim fields.verdict with
  | none => some true
  | some b => (MatchEarlyExit.replay g slots (sourceWord s)).map (fun res => decide (res.1 = b))

theorem validate_iff {resources g slots s fields b}
    (wf : NfaWF resources g) (room : g.states.length ≤ slots)
    (claimed : claim fields.verdict = some b) :
    validate g slots s fields = some true ↔
      (b = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts) := by
  obtain ⟨actual,k,replayed,meaning,_⟩ := MatchSubjectIdentity.replay_bytes wf slots room s
  rw [← meaning]
  cases b <;> cases actual <;> simp [validate, claimed, replayed]

def publish (g : Nfa) (slots cap d : Nat) (clock : ObservationSupply)
    (s : String) : Option PublicReport := do
  let r ← backend g slots cap d clock s
  let valid ← validate g slots s (output s r.stop)
  if valid then some (render g cap d s r) else none

theorem checked_report {resources g slots cap d clock s r}
    (wf : NfaWF resources g) (room : g.states.length ≤ slots)
    (ran : backend g slots cap d clock s = some r) :
    publish g slots cap d clock s = some (render g cap d s r) ∧
    Charges s.length r ∧ (render g cap d s r).visited ≤ s.length + 1 ∧
    (render g cap d s r).generated ≤ s.length ∧
    (∀ b, r.stop = .decided b →
      (b = true ↔ sourceWord s ∈ (interpret g wf).toMathlib.accepts)) := by
  have exec := ran
  rw [backend_eq] at exec
  have contract := match_input_contract wf room exec
  have sound := fun b h => (contract.2.2.2.2.2 b h).1
  have valid : validate g slots s (output s r.stop) = some true := by
    cases hs : r.stop with
    | timeout | stateLimit => rfl
    | decided b =>
      apply (validate_iff (b := b) wf room (by cases b <;> rfl)).mpr
      exact sound b hs
  refine ⟨by simp [publish, ran, valid], exact_charges ran, ?_, ?_, sound⟩
  · simpa [render, MatchSubjectIdentity.source_length] using contract.2.1
  · simpa [render, MatchSubjectIdentity.source_length] using contract.2.2.2.2.1

theorem refusal_diagnostics (s : String) (stop : Stop) :
    ((output s stop).id = "match.timeout" ↔ stop = .timeout) ∧
    ((output s stop).id = "match.state_limit" ↔ ∃ key, stop = .stateLimit key) ∧
    ((output s stop).verdict = .unknown ↔
      stop = .timeout ∨ ∃ key, stop = .stateLimit key) := by
  cases stop with
  | decided b => cases b <;> simp [output]
  | timeout | stateLimit => simp [output]

end RegexRel.MatchReportValidation
