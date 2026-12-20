module

public import RegexRel.SourceMatch.NfaResult

/-!
# Service-independent result and a concrete instance

Rust's collection may select another hash or growth policy. Any service
satisfying the operations below gives the same logical execution and
report, including the independent validation bit. The in-package bucket
implementation additionally has a proved reservation envelope.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustNfaArena (Resources interpret)
open RustPublicParsedMatch (sourceWord)
open MatchRelC3Timed (Invocation)
open MatchRelC3Seen (Calls Laws)
open MatchSource (clock nanos)
open NfaPin (Files)
open NfaProfile (Fit Verdict Runs)

variable {files : Files} {p : MatchRelA1MirDecode.Lookup} {f : Service} {mem : Edges.Memory}
  {rs : Resources} {x : Invocation} {stride : Nat}

def NfaPin.executeWith {T} (files : Files) (f : Service) (mem : Edges.Memory)
    (seen : Calls T) (x : Invocation) :=
  (NfaPin.link files f mem).map fun m => Timed.run seen m x

/-- An arbitrary service needs only primitive call laws, including full
key equality after collisions. Execution determines the report and clock
prefix. The input graph need only satisfy the independent entry bounds. -/
theorem timed_nfa_services {T} (pin : NfaPin.load files = some p) (seen : Calls T)
    (laws : Laws seen) (valid : Service.Valid f) (rep : Edges.Represents mem x.graph)
    (platform : Platform rs x stride) :
    ∃ r out o, Runs x r ∧ NfaProfile.Exact x r ∧
      NfaPin.executeWith files f mem seen x = some (.ok out) ∧
      Timed.Correct laws x 0 r out ∧
      NfaPin.validate files f mem x.graph x.slots x.subject =
        some (Validator.record x.subject 0 (sourceWord x.subject) o) ∧
      (∀ answer, r.stop = .decided answer → o.exit.bit = answer) ∧
      Verdict x (sourceWord x.subject ∈ (interpret x.graph platform.wf).toMathlib.accepts)
        out.live.report := by
  obtain ⟨linked, agree⟩ := NfaPin.methods_linked pin valid rep x.slots
  have width := (MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject).trans_lt
    (platform.bytes.trans (by decide : 2^63 < 2^64))
  obtain ⟨r, out, model, ran, h⟩ :=
    Timed.run_total seen laws _ x platform.wf platform.slots agree width
  have profile := NfaProfile.exact_stop (r := r) platform.wf platform.slots model
  obtain ⟨o, ⟨validated, _, meaning, _⟩, _⟩ :=
    matches_source_trace pin valid rep platform.wf platform.slots x.subject
  refine ⟨r, out, o, model, profile, ?_, h, validated,
    fun _ d => NfaProfile.agrees_on_decision platform.wf platform.slots model meaning d, ?_⟩
  · rw [NfaPin.executeWith, linked, Option.map_some, ran]
  · rw [h.observations.1]
    exact NfaProfile.verdict platform.wf platform.slots model profile _

/-- Poll values up to the first stop determine the outcome, even when
the two terminal measurements differ. The entire report is invariant if
the final millisecond value also agrees. -/
theorem timed_nfa_extension {hash : Seen.Hash} {r out o}
    (pin : NfaPin.load files = some p) (valid : Service.Valid f) (rep : Edges.Represents mem x.graph)
    (platform : Platform rs x stride) (e : NfaEvidence files f mem hash x stride r out o)
    {s : MatchSource.Samples} (polls : ∀ i < r.polls, nanos x.samples i = nanos s i) :
    ∃ later, NfaPin.sourceWorker files f mem hash {x with samples := s} = some (.ok later) ∧
      later.live.project (Seen.laws hash) = MatchRelC3Timed.expected x r (clock s r.polls) ∧
      (clock s r.polls = clock x.samples r.polls → later.live.report = out.live.report) := by
  obtain ⟨linked, agree⟩ := NfaPin.methods_linked pin valid rep x.slots
  have width := (MatchRelA3Counters.scalar_count_le_utf8_bytes x.subject).trans_lt
    (platform.bytes.trans (by decide : 2^63 < 2^64))
  have model := Clock.run_extension e.model polls
  obtain ⟨later, ran, h⟩ := Timed.run_exact (Seen.calls hash) (Seen.laws hash) (Edges.methods f mem)
    {x with samples := s} platform.wf platform.slots agree width model
  refine ⟨later, ?_, h.project, fun last => ?_⟩
  · rw [NfaPin.sourceWorker, linked, Option.map_some, ran]
  · rw [h.observations.1, e.timed.observations.1]
    exact congrArg (fun ms => MatchRelC3Timed.projectReport x.subject ms r) last

namespace ServiceExample

theorem platform : Platform ⟨1,1,1⟩ input 32 where
  wf := (RustNfaArena.checkNfa_iff ..).mp (by decide +kernel)
  slots := by decide +kernel
  plan := by constructor <;> unfold MatchRelC1NfaResource.FitsLayout <;> decide +kernel
  bytes := by decide +kernel
  table := by unfold Seen.Fits; decide +kernel
  cap := by decide +kernel
  deadline := by decide +kernel
  duration := by
    intro i hi
    change i ≤ 2 at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

theorem source_timeout (pin : NfaPin.load files = some p) :
    ∃ r out o, NfaEvidence files binary (Edges.packed true) hash input 32 r out o ∧
      r.stop = .timeout ∧ r.polls = 2 ∧ r.transitions = 1 ∧
      out.live.report.visitedStates = 2 ∧ out.live.report.analysisMs = 3 ∧
      out.trace.flatMap Timed.Action.reads = [.poll 999999, .poll 1000000, .terminal 3000000] := by
  obtain ⟨r, out, o, e, _⟩ := timed_nfa_concrete pin platform hash true
  obtain ⟨_, other, exec, _, _, _, _, _, ms, events⟩ := witness _
    (NfaPin.methods_linked pin binary_valid (Edges.packed_valid platform.wf true) input.slots).2
  have physical := e.executed
  rw [NfaPin.sourceWorker, NfaPin.link, pin, Option.map_some, Option.map_some, exec] at physical
  cases Except.ok.inj (Option.some.inj physical)
  have obs : (RustNfaMatch.run input.graph input.slots input.cap input.deadlineMs
      (clock input.samples) (sourceWord input.subject)).map
      (fun z => (z.stop, z.polls, z.transitions, z.position.seen.card)) =
      some (.timeout, 2, 1, 2) := by decide +kernel
  have model := e.model
  unfold Runs at model
  rw [model, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at obs
  obtain ⟨stop, count, moves, card⟩ := obs
  refine ⟨r, _, o, e, stop, count, moves, ?_, ms, events⟩
  rw [e.timed.observations.1, MatchRelC3Timed.projectReport, stop]
  exact card

end ServiceExample
end RegexRel.SourceMatch
