module

public import RegexRel.MatchArena
public import RegexRel.MatchOrient
public import RegexRel.MatchRelC1
public import RegexRel.MatchOrient
public import RegexRel.MatchRelA4Replay
public import RegexRel.MatchRelE1Threshold
public import RegexRel.MatchRelC3

@[expose] public section

namespace RegexRel.MatchRelC4

open RustNfaArena RustNfaMatch
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples clock asNanos reverseArray)
open MatchOrient (Mode send receive nfaRaw)

def orientedGraph (mode : Mode) (nfa : Nfa) : Option Nfa :=
  if MatchOrient.backwards mode then reverseArray nfa else some nfa

def orientedRun (mode : Mode) (nfa : Nfa) (slots cap deadline : Nat)
    (samples : Samples) (subject : String) : Option Report :=
  (orientedGraph mode nfa).bind fun graph =>
    MatchPolledLoop.backend graph slots cap deadline (clock samples) (send mode subject)

def orientedRaw (mode : Mode) (nfa : Nfa) (slots cap deadline : Nat)
    (samples : Samples) (subject : String) : Option MatchReport.RawResult :=
  (orientedRun mode nfa slots cap deadline samples subject).map fun report =>
    receive mode (nfaRaw (send mode subject) (clock samples report.polls) report)

def Fits (cap deadline : Nat) (samples : Samples) (subject : String) (keys : List Key) : Prop :=
  keys.toFinset.card ≤ cap ∧ ∀ i < subject.length, samples.stamps i < samples.start + asNanos deadline

def Definite (report : Report) : Prop := ∃ answer, report.stop = .decided answer

theorem oriented_graph_semantics {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (mode : Mode) :
    ∃ graph, ∃ graphWf : NfaWF resources graph, orientedGraph mode nfa = some graph ∧
      graph.states.length = nfa.states.length ∧
      ∀ subject, sourceWord (send mode subject) ∈ (interpret graph graphWf).toMathlib.accepts ↔
        sourceWord subject ∈ (interpret nfa wf).toMathlib.accepts := by
  cases mode with
  | forward => exact ⟨nfa, wf, rfl, rfl, fun _ => Iff.rfl⟩
  | auto => exact ⟨nfa, wf, rfl, rfl, fun _ => Iff.rfl⟩
  | reversed =>
    obtain ⟨graph, reversed, size, _, _⟩ := MatchSource.array_success wf
    refine ⟨graph, MatchSource.reverse_valid wf reversed, reversed, size, ?_⟩
    intro subject
    simpa [send, MatchOrient.backwards, MatchOrient.flip_word] using
      MatchSource.array_reverse_language wf reversed (sourceWord subject).reverse

theorem mode_preserves_scalar_length (mode : Mode) (subject : String) :
    (send mode subject).length = subject.length := by
  cases mode <;> simp [send, MatchOrient.backwards, MatchOrient.flip_length]

theorem oriented_nfa_exact {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (mode : Mode) (slots cap deadline : Nat) (room : nfa.states.length ≤ slots)
    (positive : 0 < cap) (samples : Samples) (subject : String) :
    ∃ graph start keys report, orientedGraph mode nfa = some graph ∧
      RustNfaStep.startSubset graph slots = some start ∧
      Route graph slots start (sourceWord (send mode subject)) keys ∧
      orientedRun mode nfa slots cap deadline samples subject = some report ∧
      let fit := Fits cap deadline samples subject keys
      let member := sourceWord subject ∈ (interpret nfa wf).toMathlib.accepts
      (Definite report ↔ fit) ∧ (report.stop = .decided true ↔ fit ∧ member) ∧
        (report.stop = .decided false ↔ fit ∧ ¬member) ∧
        ((report.stop = .timeout ∨ ∃ refused, report.stop = .stateLimit refused) ↔ ¬fit) := by
  obtain ⟨graph, graphWf, prepared, size, sameLanguage⟩ := oriented_graph_semantics wf mode
  have graphRoom : graph.states.length ≤ slots := size.symm ▸ room
  obtain ⟨start, started, ordered, _⟩ := RustNfaStep.start_semantic graphWf slots graphRoom
  obtain ⟨keys, _, route, _⟩ := checked_prefix_states
    (word := sourceWord (send mode subject)) graphWf graphRoom ordered
  obtain ⟨report, ran⟩ := run_total (cap := cap) (deadline := deadline) (clock := clock samples)
    (word := sourceWord (send mode subject)) graphWf graphRoom
  have backend := (MatchPolledLoop.backend_eq graph slots cap deadline (clock samples)
    (send mode subject)).trans ran
  have exactAccept : (∃ r answer, MatchPolledLoop.backend graph slots cap deadline (clock samples)
      (send mode subject) = some r ∧ r.stop = .decided answer) ↔
      Fits cap deadline samples subject keys := by
    simpa [Fits, mode_preserves_scalar_length] using
      MatchRelE1.positive_cap_exact samples graphWf graphRoom positive started route
  have exactReport : Definite report ↔ Fits cap deadline samples subject keys := by
    constructor
    · rintro ⟨answer, decided⟩
      exact exactAccept.mp ⟨report, answer, backend, decided⟩
    · intro fits
      obtain ⟨other, answer, worker, decided⟩ := exactAccept.mpr fits
      exact ⟨answer, Option.some.inj (worker.symm.trans backend) ▸ decided⟩
  have semantic : ∀ answer, report.stop = .decided answer →
      (answer = true ↔ sourceWord subject ∈ (interpret nfa wf).toMathlib.accepts) := by
    intro answer stop
    exact (((match_input_contract graphWf graphRoom ran).2.2.2.2.2 answer stop).1).trans
      (sameLanguage subject)
  refine ⟨graph, start, keys, report, prepared, started, route, ?_, exactReport, ?_, ?_, ?_⟩
  · simp [orientedRun, prepared, backend]
  · constructor
    · intro stop
      exact ⟨exactReport.mp ⟨true, stop⟩, (semantic true stop).mp rfl⟩
    · rintro ⟨fits, member⟩
      obtain ⟨answer, stop⟩ := exactReport.mpr fits
      rw [(semantic answer stop).mpr member] at stop
      exact stop
  · constructor
    · intro stop
      exact ⟨exactReport.mp ⟨false, stop⟩, fun member => Bool.noConfusion ((semantic false stop).mpr member)⟩
    · rintro ⟨fits, absent⟩
      obtain ⟨answer, stop⟩ := exactReport.mpr fits
      cases answer with
      | false => exact stop
      | true => exact False.elim (absent ((semantic true stop).mp rfl))
  · rw [← exactReport]
    cases stop : report.stop <;> simp [Definite, stop]

theorem oriented_decision_replay {resources : Resources} {nfa : Nfa}
    (wf : NfaWF resources nfa) (mode : Mode) (slots cap deadline : Nat)
    (room : nfa.states.length ≤ slots) (samples : Samples) (subject : String)
    {report : Report} {answer : Bool}
    (ran : orientedRun mode nfa slots cap deadline samples subject = some report)
    (decided : report.stop = .decided answer) :
    ∃ replay, MatchRelA4.validate nfa slots (sourceWord subject) = some replay ∧
      replay.exit.bit = answer ∧ replay.visits ≤ report.transitions ∧
      (answer = true ↔ sourceWord subject ∈ (interpret nfa wf).toMathlib.accepts) := by
  obtain ⟨graph, graphWf, prepared, size, sameLanguage⟩ := oriented_graph_semantics wf mode
  have modelRun : run graph slots cap deadline (clock samples) (sourceWord (send mode subject)) =
      some report := by
    simpa [orientedRun, prepared, MatchPolledLoop.backend_eq] using ran
  have roomGraph : graph.states.length ≤ slots := size.symm ▸ room
  have correct := (((match_input_contract graphWf roomGraph modelRun).2.2.2.2.2 answer decided).1).trans
    (sameLanguage subject)
  obtain ⟨replay, ⟨valid, semantic, _, _, replayBound, _, _⟩, _⟩ :=
    MatchRelA4.validator_refines_model wf room (sourceWord subject)
  have answerEq : replay.exit.bit = answer := by
    have agree := semantic.trans correct.symm
    cases fromReplay : replay.exit.bit <;> cases answer <;> simp [fromReplay] at agree ⊢
  have full := (MatchSource.run_decided modelRun decided).2.2
  rw [MatchSubjectIdentity.source_length, mode_preserves_scalar_length] at full
  rw [MatchSubjectIdentity.source_length] at replayBound
  exact ⟨replay, valid, answerEq, full.symm ▸ replayBound, correct⟩

theorem raw_witness_restored (mode : Mode) (subject : String) (elapsed : Nat) (report : Report) :
    receive mode (nfaRaw (send mode subject) elapsed report) = nfaRaw subject elapsed report := by
  cases stopped : report.stop with
  | decided answer =>
    cases answer <;> simp [MatchOrient.receive_payload, nfaRaw, MatchOrient.emit, MatchOrient.nfaCode,
      MatchOrient.decision, MatchOrient.send_back, stopped]
  | timeout | stateLimit =>
    simp [MatchOrient.receive_payload, nfaRaw, MatchOrient.emit, MatchOrient.nfaCode, stopped]

theorem oriented_raw_exact {mode nfa slots cap deadline samples subject report}
    (ran : orientedRun mode nfa slots cap deadline samples subject = some report) :
    orientedRaw mode nfa slots cap deadline samples subject =
      some (nfaRaw subject (clock samples report.polls) report) := by
  simp [orientedRaw, ran, raw_witness_restored]

theorem oriented_run_eq_list {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (mode : Mode) (cap deadline : Nat) (samples : Samples) (subject : String) :
    orientedRun mode nfa resources.stateSlots cap deadline samples subject =
      MatchArena.nfaScan resources nfa mode ⟨cap, deadline, clock samples⟩ subject := by
  cases mode with
  | forward | auto =>
    simp [orientedRun, orientedGraph, MatchOrient.backwards, MatchPolledLoop.backend_eq,
      MatchArena.nfaScan, MatchArena.routedGraph]
  | reversed =>
    simp [orientedRun, orientedGraph, MatchOrient.backwards, (MatchRelC1.array_eq_mirror wf).1,
      MatchPolledLoop.backend_eq, MatchArena.nfaScan, MatchArena.routedGraph]

theorem oriented_timed_sim {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (mode : Mode) (slots cap deadline : Nat) (room : nfa.states.length ≤ slots)
    (samples : Samples) (subject : String) :
    ∃ graph report elapsed, orientedGraph mode nfa = some graph ∧
      MatchSource.timedNfa graph slots cap deadline samples (sourceWord (send mode subject)) =
        some (report, elapsed) ∧
      orientedRun mode nfa slots cap deadline samples subject = some report ∧
      elapsed = clock samples report.polls ∧ MatchExactAdmission.Charges subject.length report := by
  obtain ⟨graph, graphWf, prepared, size, _⟩ := oriented_graph_semantics wf mode
  obtain ⟨report, elapsed, timed, backend, measured, charged, _, _⟩ :=
    MatchRelC3.nfa_worker_sim graphWf slots cap deadline (size.symm ▸ room) samples (send mode subject)
  exact ⟨graph, report, elapsed, prepared, timed, by simp [orientedRun, prepared, backend], measured,
    mode_preserves_scalar_length mode subject ▸ charged⟩

theorem automatic_unary_route {Selection : Type} (prior : Option Selection)
    (nfa : Nfa) (slots cap deadline : Nat) (samples : Samples) (subject : String) :
    MatchOrient.nextSelection .auto true prior = none ∧
      MatchOrient.reportedSelection .auto true prior = none ∧
      orientedGraph .auto nfa = some nfa ∧
      orientedRaw .auto nfa slots cap deadline samples subject =
        orientedRaw .forward nfa slots cap deadline samples subject := by
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace Controls

def asymmetricGraph : Nfa :=
  let ascii : RustAstAdapter.CheckedSet := ⟨[⟨0x61, 0x61⟩], by
    simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩
  ⟨[⟨[], [⟨ascii, 1⟩]⟩, ⟨[], [⟨RustNfaStep.Controls.label, 2⟩]⟩, ⟨[], []⟩], 0, 2⟩

def samples : Samples := ⟨0, fun _ => 0, fun {_ _} _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩

def foundOriginal : MatchReport.RawResult :=
  ⟨.found, some "a雪", some "in_language", 3, 2, 0, 0⟩

theorem t10_reversed :
    send .reversed "a雪" = "雪a" ∧
      orientedRaw .reversed asymmetricGraph 3 3 1 samples "a雪" = some foundOriginal ∧
      (orientedRaw .reversed asymmetricGraph 3 3 1 samples "雪a").map
        (fun result => result.code) = some .exhausted := by decide +kernel

theorem t10_automatic :
    MatchOrient.nextSelection .auto true (some (.reversed : Mode)) = none ∧
      MatchOrient.reportedSelection .auto true (some (.reversed : Mode)) = none ∧
      MatchOrient.worker .automata = .nfa ∧
      MatchOrient.metadata .automata .auto =
        ("in_process_automata", "auto", "shortest_codepoint_length_then_lowest_scalar_value") ∧
      orientedRaw .auto asymmetricGraph 3 3 1 samples "a雪" = some foundOriginal := by decide +kernel

end Controls

end RegexRel.MatchRelC4
