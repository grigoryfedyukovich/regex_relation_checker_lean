module

public import RegexRel.RegexScalarCodec

@[expose] public section

namespace RegexRel.RustNfaMatch

open RustNfaArena (Nfa Resources NfaWF interpret)
open RustNfaSubset (Canonical)
open RustSearchExpand (ObservationSupply)

abbrev Key := List Nat

inductive Stop where
  | decided (accepts : Bool)
  | timeout
  | stateLimit (refused : Key)
  deriving DecidableEq

structure Position where
  subset : Key
  seen : Finset Key
  cursor : Nat

structure Report where
  stop : Stop
  position : Position
  polls : Nat
  transitions : Nat

def initial (subset : Key) : Position := ⟨subset, {subset}, 0⟩

def advance (p : Position) (next : Key) : Position :=
  ⟨next, insert next p.seen, p.cursor + 1⟩

def finish (p : Position) (answer : Bool) : Report :=
  ⟨.decided answer, p, p.cursor, p.cursor⟩

def expired (p : Position) : Report :=
  ⟨.timeout, p, p.cursor + 1, p.cursor⟩

def atLimit (p : Position) (refused : Key) : Report :=
  ⟨.stateLimit refused, p, p.cursor + 1, p.cursor + 1⟩

/-- The start subset is installed before any clock poll. Each attempted move
has one poll, and an unaffordable new subset still incurs one transition. -/
def loop (graph : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply) :
    List Scalar → Position → Option Report
  | [], position => (RustNfaSubset.accepting graph position.subset).map (finish position)
  | scalar :: more, position =>
    if deadline ≤ clock position.cursor then some (expired position)
    else do
      let next ← RustNfaStep.step graph slots position.subset scalar
      if next ∉ position.seen ∧ cap ≤ position.seen.card then some (atLimit position next)
      else loop graph slots cap deadline clock more (advance position next)

def run (graph : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply) (word : List Scalar) :
    Option Report := do
  let start ← RustNfaStep.startSubset graph slots
  loop graph slots cap deadline clock word (initial start)

def witness (word : List Scalar) (report : Report) : Option (List Scalar) :=
  match report.stop with
  | .decided true => some word
  | _ => none

inductive Trace (graph : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply) :
    List Scalar → Position → Report → Prop where
  | finish {position : Position} {answer : Bool}
      (accepted : RustNfaSubset.accepting graph position.subset = some answer) :
      Trace graph slots cap deadline clock [] position (RustNfaMatch.finish position answer)
  | timeout {position : Position} {scalar : Scalar} {more : List Scalar}
      (late : deadline ≤ clock position.cursor) :
      Trace graph slots cap deadline clock (scalar :: more) position (expired position)
  | limit {position : Position} {scalar : Scalar} {more : List Scalar} {next : Key}
      (timely : clock position.cursor < deadline)
      (moved : RustNfaStep.step graph slots position.subset scalar = some next)
      (fresh : next ∉ position.seen) (full : cap ≤ position.seen.card) :
      Trace graph slots cap deadline clock (scalar :: more) position (atLimit position next)
  | take {position : Position} {scalar : Scalar} {more : List Scalar} {next : Key} {report : Report}
      (timely : clock position.cursor < deadline)
      (moved : RustNfaStep.step graph slots position.subset scalar = some next)
      (room : next ∈ position.seen ∨ position.seen.card < cap)
      (continued : Trace graph slots cap deadline clock more (advance position next) report) :
      Trace graph slots cap deadline clock (scalar :: more) position report

theorem loop_trace (graph : Nfa) (slots cap deadline : Nat) (clock : ObservationSupply)
    (word : List Scalar) (position : Position) (report : Report) :
    loop graph slots cap deadline clock word position = some report ↔
      Trace graph slots cap deadline clock word position report := by
  constructor
  · intro ran
    induction word generalizing position with
    | nil =>
      unfold loop at ran
      cases accepted : RustNfaSubset.accepting graph position.subset with
      | none => simp [accepted] at ran
      | some answer =>
        obtain rfl : finish position answer = report := by simpa [accepted] using ran
        exact .finish accepted
    | cons scalar more ih =>
      rw [loop] at ran
      by_cases late : deadline ≤ clock position.cursor
      · obtain rfl : expired position = report := by simpa [late] using ran
        exact .timeout late
      · simp only [ite_eq_right late, bind, Option.bind] at ran
        cases moved : RustNfaStep.step graph slots position.subset scalar with
        | none => simp [moved] at ran
        | some next =>
          simp only [moved] at ran
          by_cases denied : next ∉ position.seen ∧ cap ≤ position.seen.card
          · obtain rfl : atLimit position next = report := by simpa [denied] using ran
            exact .limit (Nat.lt_of_not_ge late) moved denied.1 denied.2
          · rw [ite_eq_right denied] at ran
            have room : next ∈ position.seen ∨ position.seen.card < cap := by
              by_cases present : next ∈ position.seen
              · exact .inl present
              · exact .inr (Nat.lt_of_not_ge (fun full => denied ⟨present, full⟩))
            exact .take (Nat.lt_of_not_ge late) moved room (ih _ ran)
  · intro trace
    induction trace with
    | finish accepted => simp [loop, accepted]
    | timeout late => simp [loop, late]
    | limit timely moved fresh full =>
      simp [loop, Nat.not_le_of_gt timely, moved, fresh, full]
    | @take position scalar more next report timely moved room _ exactTail =>
      have allowed : ¬ (next ∉ position.seen ∧ cap ≤ position.seen.card) := by
        rintro ⟨fresh, full⟩
        exact room.elim fresh (Nat.not_lt_of_ge full)
      simp [loop, Nat.not_le_of_gt timely, moved, allowed, exactTail]

theorem advance_card (position : Position) (next : Key) :
    (advance position next).seen.card = if next ∈ position.seen then position.seen.card else position.seen.card + 1 := by
  by_cases present : next ∈ position.seen
  · simp [advance, present, Finset.insert_eq_of_mem present]
  · simp [advance, present, Finset.card_insert_of_notMem present]

theorem trace_resource_contract {graph slots cap deadline clock word position report}
    (trace : Trace graph slots cap deadline clock word position report) :
    report.position.cursor ≤ position.cursor + word.length ∧ position.cursor ≤ report.position.cursor ∧
    report.position.seen.card ≤ position.seen.card + (report.position.cursor - position.cursor) ∧
    (position.seen.card ≤ cap → report.position.seen.card ≤ cap) ∧
    match report.stop with
    | .decided _ => report.position.cursor = position.cursor + word.length ∧
        report.polls = report.position.cursor ∧ report.transitions = report.position.cursor
    | .timeout => report.position.cursor < position.cursor + word.length ∧
        report.polls = report.position.cursor + 1 ∧ report.transitions = report.position.cursor
    | .stateLimit refused => report.position.cursor < position.cursor + word.length ∧
        refused ∉ report.position.seen ∧ cap ≤ report.position.seen.card ∧
        report.polls = report.position.cursor + 1 ∧ report.transitions = report.position.cursor + 1 := by
  induction trace with
  | finish accepted => simp [finish]
  | timeout late => simp [expired]
  | limit timely moved fresh full => simp [atLimit, fresh, full]
  | @take position scalar more next report timely moved room continued ih =>
    obtain ⟨upper, lower, count, limit, flags⟩ := ih
    have exactly := advance_card position next
    have current : (advance position next).cursor = position.cursor + 1 := rfl
    have added : (advance position next).seen.card ≤ position.seen.card + 1 := by
      rw [exactly]
      split <;> omega
    have staysCapped : position.seen.card ≤ cap → (advance position next).seen.card ≤ cap := by
      intro initialBound
      rcases room with present | slack
      · simpa [exactly, present] using initialBound
      · omega
    refine ⟨by simp only [List.length_cons]; omega, by omega, by omega, fun bound => limit (staysCapped bound), ?_⟩
    cases stop : report.stop <;> simpa [stop, current, Nat.add_assoc, Nat.add_comm 1] using flags

theorem trace_applied_prefix {resources graph slots cap deadline clock word position report}
    (valid : NfaWF resources graph) (room : graph.states.length ≤ slots)
    (trace : Trace graph slots cap deadline clock word position report)
    (canonical : Canonical graph.states.length position.subset) :
    Canonical graph.states.length report.position.subset ∧
      RustNfaStep.represented graph report.position.subset =
        (word.take (report.position.cursor - position.cursor)).foldl (interpret graph valid).toMathlib.stepSet
          (RustNfaStep.represented graph position.subset) := by
  induction trace with
  | finish accepted => simp [finish, canonical]
  | timeout late => simp [expired, canonical]
  | limit timely moved fresh full => simp [atLimit, canonical]
  | @take position scalar more next report timely moved available later ih =>
    obtain ⟨stepped, seen, sorted, meaning⟩ := RustNfaStep.step_semantic valid slots room position.subset scalar canonical
    obtain rfl := Option.some.inj (moved.symm.trans seen)
    obtain ⟨finalCanon, finalMeaning⟩ := ih sorted
    have within := (trace_resource_contract later).2.1
    have curr : (advance position next).cursor = position.cursor + 1 := rfl
    have count : report.position.cursor - position.cursor =
      (report.position.cursor - (advance position next).cursor) + 1 := by omega
    refine ⟨finalCanon, ?_⟩
    rw [count, List.take_succ_cons, List.foldl_cons, finalMeaning, ← meaning]
    rfl

theorem trace_decided_from_subset {graph slots cap deadline clock word position report answer}
    (trace : Trace graph slots cap deadline clock word position report) (decision : report.stop = .decided answer) :
    RustNfaSubset.accepting graph report.position.subset = some answer := by
  induction trace with
  | finish actual => exact (Stop.decided.inj decision) ▸ actual
  | timeout => contradiction
  | limit => contradiction
  | take timely moved room later ih => exact ih decision

inductive Route (graph : Nfa) (slots : Nat) : Key → List Scalar → List Key → Prop where
  | done (current : Key) : Route graph slots current [] [current]
  | next {current next : Key} {scalar : Scalar} {tail : List Scalar} {rest : List Key}
      (moved : RustNfaStep.step graph slots current scalar = some next)
      (later : Route graph slots next tail rest) :
      Route graph slots current (scalar :: tail) (current :: rest)

def prefixStates (graph : Nfa) (slots : Nat) : List Scalar → Key → Option (List Key)
  | [], subset => some [subset]
  | scalar :: tail, subset => do
    let next ← RustNfaStep.step graph slots subset scalar
    let states ← prefixStates graph slots tail next
    pure (subset :: states)

theorem route_starts {graph slots start word states} (route : Route graph slots start word states) :
    start ∈ states := by cases route <;> simp

theorem route_count {graph slots start word states} (route : Route graph slots start word states) :
    states.length = word.length + 1 := by
  induction route with
  | done => rfl
  | next moved later ih => simp [ih]

theorem checked_prefix_states {resources graph slots word start} (valid : NfaWF resources graph)
    (room : graph.states.length ≤ slots) (canonical : Canonical graph.states.length start) :
    ∃ states, prefixStates graph slots word start = some states ∧
      Route graph slots start word states ∧ ∀ key ∈ states, Canonical graph.states.length key := by
  induction word generalizing start with
  | nil => exact ⟨[start], rfl, .done start, by simpa using canonical⟩
  | cons scalar tail ih =>
    obtain ⟨next, moved, sorted, _⟩ := RustNfaStep.step_semantic valid slots room start scalar canonical
    obtain ⟨states, recognized, route, all⟩ := ih sorted
    exact ⟨start :: states, by simp [prefixStates, moved, recognized], .next moved route,
      fun key positive => (List.mem_cons.mp positive).elim (fun equal => equal.symm ▸ canonical) (all key)⟩

private theorem route_finishes {resources graph slots cap deadline clock word states position}
    (valid : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (route : Route graph slots position.subset word states)
    (canonical : Canonical graph.states.length position.subset) (registered : position.subset ∈ position.seen)
    (affordable : (position.seen ∪ states.toFinset).card ≤ cap)
    (timely : ∀ i, i < word.length → clock (position.cursor + i) < deadline) :
    ∃ report answer, Trace graph slots cap deadline clock word position report ∧
      report.stop = .decided answer ∧ report.position.seen = position.seen ∪ states.toFinset := by
  generalize atSubset : position.subset = current at route
  induction route generalizing position with
  | done current =>
    have checked := RustNfaSubset.isAccepting_correct graph position.subset canonical
    refine ⟨finish position _, _, .finish checked, rfl, ?_⟩
    have inside : current ∈ position.seen := atSubset ▸ registered
    ext key
    simp only [finish, Finset.mem_union, List.mem_toFinset, List.mem_singleton]
    exact ⟨Or.inl, fun caseOf => caseOf.elim id (fun equal => equal.symm ▸ inside)⟩
  | @next current next scalar tail states moved following ih =>
    have movedHere : RustNfaStep.step graph slots position.subset scalar = some next := atSubset.symm ▸ moved
    obtain ⟨actual, read, nextCanonical, _⟩ :=
      RustNfaStep.step_semantic valid slots slotsFit position.subset scalar canonical
    have exactNext : actual = next := Option.some.inj (read.symm.trans movedHere)
    subst actual
    have hasNext : next ∈ states := route_starts following
    have sameUnion : (advance position next).seen ∪ states.toFinset =
        position.seen ∪ (current :: states).toFinset := by
      have inside : current ∈ position.seen := atSubset ▸ registered
      ext key
      simp only [advance, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ((rfl | old) | later)
        · exact .inr (.inr hasNext)
        · exact .inl old
        · exact .inr (.inr later)
      · rintro (old | (rfl | later))
        · exact .inl (.inr old)
        · exact .inl (.inr inside)
        · exact .inr later
    have afterAffordable : ((advance position next).seen ∪ states.toFinset).card ≤ cap := by
      rw [sameUnion]
      exact affordable
    have fitsAfter : (advance position next).seen.card ≤ cap :=
      (Finset.card_le_card Finset.subset_union_left).trans afterAffordable
    have allowed : next ∈ position.seen ∨ position.seen.card < cap := by
      by_cases seen : next ∈ position.seen
      · exact .inl seen
      · rw [advance_card, ite_eq_right seen] at fitsAfter
        exact .inr (by omega)
    have now : clock position.cursor < deadline := by simpa using timely 0 (by simp)
    have later : ∀ i, i < tail.length → clock ((advance position next).cursor + i) < deadline := by
      intro i guard
      simpa [advance, Nat.add_assoc, Nat.add_comm 1] using timely (i + 1) (by simp [guard])
    obtain ⟨report, answer, ran, decided, seen⟩ := ih (position := advance position next) nextCanonical
      (by simp [advance]) afterAffordable later rfl
    exact ⟨report, answer, .take now movedHere allowed ran, decided, seen.trans sameUnion⟩

theorem loop_total {resources graph slots cap deadline clock word position}
    (valid : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (canonical : Canonical graph.states.length position.subset) :
    ∃ report, loop graph slots cap deadline clock word position = some report := by
  induction word generalizing position with
  | nil =>
    exact ⟨finish position (decide (graph.accept ∈ position.subset)),
      by simp [loop, RustNfaSubset.isAccepting_correct graph position.subset canonical]⟩
  | cons scalar rest ih =>
    by_cases late : deadline ≤ clock position.cursor
    · exact ⟨expired position, by simp [loop, late]⟩
    · obtain ⟨next, moved, sorted, _⟩ := RustNfaStep.step_semantic valid slots slotsFit position.subset scalar canonical
      by_cases newFull : next ∉ position.seen ∧ cap ≤ position.seen.card
      · exact ⟨atLimit position next, by simp [loop, late, moved, newFull]⟩
      · obtain ⟨report, result⟩ := ih (position := advance position next) sorted
        exact ⟨report, by simp [loop, late, moved, newFull, result]⟩

theorem run_total {resources graph slots cap deadline clock word} (valid : NfaWF resources graph)
    (slotsFit : graph.states.length ≤ slots) : ∃ report, run graph slots cap deadline clock word = some report := by
  obtain ⟨start, started, initialCanonical, _⟩ := RustNfaStep.start_semantic valid slots slotsFit
  obtain ⟨report, finished⟩ := loop_total (cap := cap) (deadline := deadline) (clock := clock)
    (word := word) (position := initial start) valid slotsFit initialCanonical
  exact ⟨report, by simp [run, started, finished]⟩

theorem match_input_contract {resources graph slots cap deadline clock word report}
    (valid : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (ran : run graph slots cap deadline clock word = some report) :
    (RustNfaStep.represented graph report.position.subset =
      (interpret graph valid).toMathlib.eval (word.take report.position.cursor)) ∧
    report.position.seen.card ≤ word.length + 1 ∧ (0 < cap → report.position.seen.card ≤ cap) ∧
    report.polls ≤ word.length ∧ report.transitions ≤ word.length ∧
    (∀ answer, report.stop = .decided answer →
      (answer = true ↔ word ∈ (interpret graph valid).toMathlib.accepts) ∧
      witness word report = if answer then some word else none) := by
  obtain ⟨start, started, initialCanonical, initialMeaning⟩ := RustNfaStep.start_semantic valid slots slotsFit
  have execution : loop graph slots cap deadline clock word (initial start) = some report := by
    simpa [run, started] using ran
  have trace := (loop_trace graph slots cap deadline clock word (initial start) report).mp execution
  obtain ⟨upper, _, work, budget, flags⟩ := trace_resource_contract trace
  obtain ⟨endCanonical, endMeaning⟩ := trace_applied_prefix valid slotsFit trace initialCanonical
  have meaning : RustNfaStep.represented graph report.position.subset =
      (interpret graph valid).toMathlib.eval (word.take report.position.cursor) := by
    simpa [initial, initialMeaning, εNFA.eval, εNFA.evalFrom] using endMeaning
  simp only [initial, Nat.zero_add, Finset.card_singleton, Nat.sub_zero] at upper work budget flags
  have polls : report.polls ≤ word.length := by
    cases ended : report.stop <;> rw [ended] at flags <;> omega
  have moves : report.transitions ≤ word.length := by
    cases ended : report.stop <;> rw [ended] at flags <;> omega
  refine ⟨meaning, by omega, fun positive => budget positive, polls, moves, ?_⟩
  intro answer decision
  have membership := trace_decided_from_subset trace decision
  rw [RustNfaSubset.isAccepting_correct graph report.position.subset endCanonical] at membership
  have answerEq := (Option.some.inj membership).symm
  rw [decision] at flags
  have fullInput : RustNfaStep.represented graph report.position.subset = (interpret graph valid).toMathlib.eval word := by
    rw [meaning, flags.1, List.take_length]
  refine ⟨?_, by cases answer <;> simp [witness, decision]⟩
  rw [answerEq, decide_eq_true_eq]
  let accept : Fin graph.states.length := ⟨graph.accept, valid.acceptValid⟩
  constructor
  · intro present
    exact ⟨accept, by simp [accept, interpret, FinENFA.toMathlib], fullInput ▸ present⟩
  · rintro ⟨id, accepts, reachable⟩
    have same : id = accept := Fin.ext (by simpa [interpret, FinENFA.toMathlib] using accepts)
    subst id
    change accept ∈ RustNfaStep.represented graph report.position.subset
    rw [fullInput]
    exact reachable

theorem checked_distinct_prefix_bound {resources graph slots cap deadline clock word start states}
    (valid : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (started : RustNfaStep.startSubset graph slots = some start)
    (route : Route graph slots start word states)
    (affordable : states.toFinset.card ≤ cap)
    (timely : ∀ i, i < word.length → clock i < deadline) :
    ∃ report answer, run graph slots cap deadline clock word = some report ∧
      report.stop = .decided answer ∧ report.position.seen = states.toFinset := by
  obtain ⟨actual, exactStart, canonical, _⟩ := RustNfaStep.start_semantic valid slots slotsFit
  have actualStart : actual = start := Option.some.inj (exactStart.symm.trans started)
  subst actual
  have same : (initial start).seen ∪ states.toFinset = states.toFinset := by
    apply Finset.union_eq_right.mpr
    simp [initial, route_starts route]
  obtain ⟨report, answer, trace, final, seen⟩ :=
    route_finishes (position := initial start) valid slotsFit route canonical (by simp [initial])
      (same.symm ▸ affordable) (by simpa [initial] using timely)
  have executed := (loop_trace graph slots cap deadline clock word (initial start) report).mpr trace
  exact ⟨report, answer, by simp [run, started, executed], final, seen.trans same⟩

theorem scalar_length_bound {resources graph slots cap deadline clock word}
    (valid : NfaWF resources graph) (slotsFit : graph.states.length ≤ slots)
    (affordable : word.length + 1 ≤ cap)
    (timely : ∀ i, i < word.length → clock i < deadline) :
    ∃ report answer, run graph slots cap deadline clock word = some report ∧ report.stop = .decided answer := by
  obtain ⟨start, computed, canonical, _⟩ := RustNfaStep.start_semantic valid slots slotsFit
  obtain ⟨states, _, route, _⟩ := checked_prefix_states (word := word) valid slotsFit canonical
  have count := route_count route
  have cost : states.toFinset.card ≤ cap := (List.toFinset_card_le _).trans (count.symm ▸ affordable)
  obtain ⟨report, answer, ran, final, _⟩ := checked_distinct_prefix_bound valid slotsFit computed route cost timely
  exact ⟨report, answer, ran, final⟩

namespace Controls

def snow := RustNfaStep.Controls.snow

def one : Nfa := ⟨[⟨[], [⟨RustNfaStep.Controls.label, 0⟩]⟩], 0, 0⟩

def result (cap deadline : Nat) (word : List Scalar) : Option (Stop × Nat × Nat × Nat) :=
  (run one 1 cap deadline (fun _ => 0) word).map
    (fun report => (report.stop, report.position.seen.card, report.polls, report.transitions))

theorem raw_zero_cap_controls :
    result 0 0 [] = some (.decided true, 1, 0, 0) ∧
    result 0 1 [snow, snow] = some (.decided true, 1, 2, 2) ∧
    result 0 1 [RustNfaStep.Controls.ascii] = some (.stateLimit [], 1, 1, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem deadline_precedes_charge :
    result 0 0 [RustNfaStep.Controls.ascii] = some (.timeout, 1, 1, 0) := by
  decide +kernel

end Controls

end RegexRel.RustNfaMatch
