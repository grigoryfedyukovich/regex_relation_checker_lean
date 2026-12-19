module

public import RegexRel.MatchSource
public import RegexRel.MatchExactAdmission

@[expose] public section

namespace RegexRel.MatchRelC3

open RustNfaArena RustNfaMatch

private theorem prefix_states_head_mem {graph slots word start keys}
    (ran : prefixStates graph slots word start = some keys) : start ∈ keys := by
  cases word with
  | nil => simp [prefixStates] at ran; simp [← ran]
  | cons head tail =>
    simp only [prefixStates, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at ran
    obtain ⟨_, _, _, _, rfl⟩ := ran
    simp

theorem trace_installed_prefix {graph slots cap deadline clock word position report}
    (trace : Trace graph slots cap deadline clock word position report)
    (registered : position.subset ∈ position.seen) :
    ∃ keys, prefixStates graph slots (word.take (report.position.cursor - position.cursor))
      position.subset = some keys ∧ report.position.seen = position.seen ∪ keys.toFinset := by
  induction trace with
  | @finish current answer accepted =>
    exact ⟨[current.subset], by simp [prefixStates], by simp [finish, registered]⟩
  | @timeout current scalar rest late =>
    exact ⟨[current.subset], by simp [expired, prefixStates], by simp [expired, registered]⟩
  | @limit current scalar rest next timely moved fresh full =>
    exact ⟨[current.subset], by simp [atLimit, prefixStates], by simp [atLimit, registered]⟩
  | @take position scalar rest next report timely moved room tail ih =>
    obtain ⟨keys, computed, installed⟩ := ih (by simp [advance])
    have within := (trace_resource_contract tail).2.1
    have cursor : (advance position next).cursor = position.cursor + 1 := rfl
    have more : report.position.cursor - position.cursor =
        report.position.cursor - (advance position next).cursor + 1 := by omega
    change prefixStates graph slots (rest.take (report.position.cursor - (advance position next).cursor))
      next = some keys at computed
    have contains := prefix_states_head_mem computed
    refine ⟨position.subset :: keys, ?_, ?_⟩
    · rw [more, List.take_succ_cons]
      simp [prefixStates, moved, computed]
    · rw [installed]
      ext key
      simp only [advance, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      grind

theorem terminal_installed_keys {graph slots cap deadline clock word report}
    (ran : run graph slots cap deadline clock word = some report) :
    ∃ start keys, RustNfaStep.startSubset graph slots = some start ∧
      prefixStates graph slots (word.take report.position.cursor) start = some keys ∧
      report.position.seen = keys.toFinset := by
  obtain ⟨start, installed, loopRan⟩ := Option.bind_eq_some_iff.mp ran
  have trace := (loop_trace _ _ _ _ _ _ _ _).mp loopRan
  obtain ⟨keys, prefixRan, same⟩ := trace_installed_prefix trace (by simp [initial])
  change prefixStates graph slots (word.take (report.position.cursor - 0)) start = some keys
    at prefixRan
  have registered := prefix_states_head_mem prefixRan
  refine ⟨start, keys, installed, by simpa using prefixRan, ?_⟩
  simpa [initial, registered] using same

theorem late_poll_precedes_move (graph : Nfa) (slots cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) (scalar : Scalar) (rest : List Scalar)
    (position : Position) (late : deadline ≤ clock position.cursor) :
    loop graph slots cap deadline clock (scalar :: rest) position = some (expired position) := by
  simp [loop, late]

theorem full_cap_revisit (graph : Nfa) (slots cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) (scalar : Scalar) (rest : List Scalar)
    (position : Position) {next : Key} (timely : clock position.cursor < deadline)
    (moved : RustNfaStep.step graph slots position.subset scalar = some next)
    (known : next ∈ position.seen) :
    loop graph slots cap deadline clock (scalar :: rest) position =
      loop graph slots cap deadline clock rest (advance position next) := by
  simp [loop, Nat.not_le_of_gt timely, moved, known]

theorem empty_subset_timely (graph : Nfa) (slots cap deadline : Nat)
    (clock : RustSearchExpand.ObservationSupply) (word : List Scalar) (seen : Finset Key)
    (known : [] ∈ seen) (cursor : Nat)
    (timely : ∀ offset, offset < word.length → clock (cursor + offset) < deadline) :
    loop graph slots cap deadline clock word ⟨[], seen, cursor⟩ =
      some (finish ⟨[], seen, cursor + word.length⟩ false) := by
  induction word generalizing cursor with
  | nil => rfl
  | cons scalar rest ih =>
    have first : clock cursor < deadline := by simpa using timely 0 (by simp)
    rw [full_cap_revisit graph slots cap deadline clock scalar rest _ first
      (RustNfaStep.step_empty graph slots scalar) known]
    have restTimely : ∀ offset, offset < rest.length → clock (cursor + 1 + offset) < deadline := by
      intro offset bound
      have onRoute := timely (offset + 1) (by simpa using bound)
      simpa only [Nat.add_assoc, Nat.add_comm 1 offset] using onRoute
    simpa [advance, Finset.insert_eq_of_mem known, Nat.add_assoc, Nat.add_comm 1] using
      ih (cursor + 1) restTimely

open MatchSource (Samples Timely clock timedNfa)
open RustPublicParsedMatch (sourceWord)

theorem nfa_worker_sim {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph)
    (slots cap deadline : Nat) (room : graph.states.length ≤ slots)
    (samples : Samples) (subject : String) :
    ∃ report elapsed,
      timedNfa graph slots cap deadline samples (sourceWord subject) = some (report, elapsed) ∧
      MatchPolledLoop.backend graph slots cap deadline (clock samples) subject = some report ∧
      elapsed = clock samples report.polls ∧ MatchExactAdmission.Charges subject.length report ∧
      (∃ start keys, RustNfaStep.startSubset graph slots = some start ∧
        prefixStates graph slots ((sourceWord subject).take report.position.cursor) start = some keys ∧
        report.position.seen = keys.toFinset) ∧
      match report.stop with
      | .decided _ => Timely samples deadline subject.length
      | .timeout => Timely samples deadline report.position.cursor ∧
          deadline ≤ clock samples report.position.cursor ∧ deadline ≤ elapsed
      | .stateLimit key => Timely samples deadline report.polls ∧ key ∉ report.position.seen := by
  obtain ⟨report, ran⟩ := run_total (cap := cap) (deadline := deadline) (clock := clock samples)
    (word := sourceWord subject) wf room
  have backend := (MatchPolledLoop.backend_eq graph slots cap deadline (clock samples) subject).trans ran
  refine ⟨report, clock samples report.polls, MatchSource.timed_nfa_exact.mpr ⟨ran, rfl⟩,
    backend, rfl, MatchExactAdmission.exact_charges backend, terminal_installed_keys ran, ?_⟩
  cases stopped : report.stop with
  | decided answer =>
    simpa [MatchSubjectIdentity.source_length] using (MatchSource.run_decided ran stopped).1
  | timeout =>
    obtain ⟨timely, late, _, finalLate⟩ := MatchSource.run_timeout ran stopped
    exact ⟨timely, late, finalLate⟩
  | stateLimit key =>
    obtain ⟨timely, _, excluded⟩ := MatchSource.run_limit ran stopped
    exact ⟨timely, excluded⟩

end RegexRel.MatchRelC3
