module

public import RegexRel.MatchRelC3
public import RegexRel.MatchRelC3TimedRefinement
public import RegexRel.AnalysisExecute

/-!
# Independent resource profile for a precompiled input

Build the complete ideal path without consulting a clock or the state
limit. The initial key is always inserted, even at raw cap zero. A poll
exactly on the deadline is late. Terminal elapsed time has no bearing on Fit.
-/

@[expose] public section
namespace RegexRel.SourceMatch.NfaProfile

open RustNfaArena (Resources NfaWF interpret)
open RustNfaMatch (Key Report Route prefixStates run)
open RustPublicParsedMatch (sourceWord)
open MatchRelC3Timed (Invocation BackendResult projectReport)
open MatchSource (nanos clock)

def ideal (x : Invocation) : Option (List Key) := do
  let initial ← RustNfaStep.startSubset x.graph x.slots
  prefixStates x.graph x.slots (sourceWord x.subject) initial

def Fit (x : Invocation) : Prop :=
  (∃ keys, ideal x = some keys ∧ keys.toFinset.card ≤ max 1 x.cap) ∧
  ∀ i < x.subject.length, nanos x.samples i < 1000000 * x.deadlineMs

def Definite (b : BackendResult) : Prop := b.status = .found ∨ b.status = .exhausted

def Unknown (b : BackendResult) : Prop := b.status = .timeout ∨ b.status = .stateLimit

def Runs (x : Invocation) (r : Report) : Prop :=
  run x.graph x.slots x.cap x.deadlineMs (clock x.samples) (sourceWord x.subject) = some r

structure Exact (x : Invocation) (r : Report) : Prop where
  path : ∃ start keys, RustNfaStep.startSubset x.graph x.slots = some start ∧
    ideal x = some keys ∧ Route x.graph x.slots start (sourceWord x.subject) keys ∧
    AnalysisFirstStop.Earliest x.cap x.deadlineMs 0
      (AnalysisFirstStop.tests (clock x.samples) 0 {start} keys.tail)
      r.position.cursor (AnalysisExecute.reason r.stop)
  installed : ∃ start keys, RustNfaStep.startSubset x.graph x.slots = some start ∧
    prefixStates x.graph x.slots ((sourceWord x.subject).take r.position.cursor) start = some keys ∧
    r.position.seen = keys.toFinset
  charges : MatchExactAdmission.Charges x.subject.length r
  decides : (∃ b, r.stop = .decided b) ↔ Fit x

variable {rs : Resources} {x : Invocation} {r : Report}

theorem fit_on_path {keys} (path : ideal x = some keys) :
    Fit x ↔ keys.toFinset.card ≤ max 1 x.cap ∧
      ∀ i < x.subject.length, clock x.samples i < x.deadlineMs := by
  simp only [Fit, path, Option.some.injEq, exists_eq_left', MatchSource.clock,
    MatchSource.poll_timely, Nat.mul_comm x.deadlineMs]

theorem exact_stop (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (ran : Runs x r) : Exact x r := by
  obtain ⟨start, first, canon, _⟩ := RustNfaStep.start_semantic wf x.slots room
  obtain ⟨keys, path, route, _⟩ := RustNfaMatch.checked_prefix_states
    (word := sourceWord x.subject) wf room canon
  have idealEq : ideal x = some keys := by rw [ideal, first]; exact path
  have earliest := AnalysisExecute.earliest (cap := x.cap) (d := x.deadlineMs)
    (clock := clock x.samples) (r := r) first route (by rw [AnalysisExecute.refines]; exact ran)
  have backend : MatchPolledLoop.backend x.graph x.slots x.cap x.deadlineMs
      (clock x.samples) x.subject = some r :=
    (MatchPolledLoop.backend_eq ..).trans ran
  refine ⟨⟨start, keys, first, idealEq, route, earliest⟩, MatchRelC3.terminal_installed_keys ran,
    MatchExactAdmission.exact_charges backend, ?_⟩
  rw [fit_on_path idealEq, ← MatchExactAdmission.exact_completion wf room first route]
  constructor
  · rintro ⟨b, eq⟩
    exact ⟨r, b, backend, eq⟩
  · rintro ⟨other, b, exec, eq⟩
    have same := Option.some.inj (exec.symm.trans backend)
    exact ⟨b, same ▸ eq⟩

def Verdict (x : Invocation) (member : Prop) (b : BackendResult) : Prop :=
  (Definite b ↔ Fit x) ∧
  (b.status = .found ↔ Fit x ∧ member) ∧
  (b.status = .exhausted ↔ Fit x ∧ ¬ member) ∧
  (Unknown b ↔ ¬ Fit x)

theorem verdict (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (ran : Runs x r) (profile : Exact x r) (ms : Nat) :
    Verdict x (sourceWord x.subject ∈ (interpret x.graph wf).toMathlib.accepts)
      (projectReport x.subject ms r) := by
  have fit := profile.decides
  have correct := (RustNfaMatch.match_input_contract wf room ran).2.2.2.2.2
  cases stop : r.stop with
  | timeout | stateLimit =>
    simp [Verdict, Definite, Unknown, ← fit, projectReport, stop]
  | decided answer =>
    have member := (correct answer stop).1
    cases answer <;> simp [Verdict, Definite, Unknown, ← fit, projectReport, stop, ← member]

theorem agrees_on_decision (wf : NfaWF rs x.graph) (room : x.graph.states.length ≤ x.slots)
    (ran : Runs x r) {bit : Bool}
    (replay : bit = true ↔ sourceWord x.subject ∈ (interpret x.graph wf).toMathlib.accepts)
    {answer : Bool} (yes : r.stop = .decided answer) : bit = answer := by
  have h := replay.trans ((RustNfaMatch.match_input_contract wf room ran).2.2.2.2.2 answer yes).1.symm
  exact Bool.eq_iff_iff.mpr h

end RegexRel.SourceMatch.NfaProfile
