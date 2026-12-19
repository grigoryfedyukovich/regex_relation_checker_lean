module

public import RegexRel.MatchRelC3TimedRefinement

@[expose] public section

namespace RegexRel.MatchRelC3Timed

open RustPublicParsedMatch (sourceWord)
open RustNfaArena (Resources NfaWF)
open MatchSource (Samples clock nanos millis asNanos)

/-- Bounds on inputs to the modeled x86_64 calls. The clock samples are
elapsed durations on the supplied monotone, after-start observation stream. -/
structure NativeWidth (inputs : Invocation) : Prop where
  input : inputs.subject.utf8ByteSize < 2^64
  positiveCap : 0 < inputs.cap
  cap : inputs.cap < 2^64
  configDeadline : inputs.deadlineMs < 2^64
  elapsed : ∀ i, i ≤ (sourceWord inputs.subject).length →
    nanos inputs.samples i < (2^64) * 1000000000

theorem expected_worker_fields (inputs : Invocation) (r : RustNfaMatch.Report) (ms : Nat) :
    (expected inputs r ms).report.visitedStates = r.position.seen.card ∧
    (expected inputs r ms).report.generatedTransitions = r.transitions ∧
    (expected inputs r ms).report.analysisMs = ms ∧
    (expected inputs r ms).report.witnessExtractionMs = 0 := by
  cases reason : r.stop with
  | decided answer => cases answer <;> simp [expected, projectReport, reason]
  | timeout | stateLimit => simp [expected, projectReport, reason]

/-- The reported Rust words preserve the exact modeled counters. Totality
uses the admitted graph and the consumed subject's UTF-8 address bound. -/
theorem default_width_exact (inputs : Invocation) {resources : Resources}
    (wf : NfaWF resources inputs.graph) (room : inputs.graph.states.length ≤ inputs.slots)
    (width : NativeWidth inputs) :
    ∃ out, executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs = .ok out ∧
      (BitVec.ofNat 64 out.report.visitedStates).toNat = out.report.visitedStates ∧
      (BitVec.ofNat 64 out.report.generatedTransitions).toNat = out.report.generatedTransitions ∧
      (BitVec.ofNat 128 out.report.analysisMs).toNat = out.report.analysisMs ∧
      out.report.witnessExtractionMs = 0 ∧
      asNanos inputs.deadlineMs < 2^64 * 1000000000 := by
  have scalars : (sourceWord inputs.subject).length ≤ inputs.subject.utf8ByteSize :=
    MatchRelA3Counters.scalar_count_le_utf8_bytes inputs.subject
  have wordFits := scalars.trans_lt width.input
  obtain ⟨r, ran⟩ := RustNfaMatch.run_total (cap := inputs.cap) (deadline := inputs.deadlineMs)
    (clock := clock inputs.samples) (word := sourceWord inputs.subject) wf room
  obtain ⟨_, _, count, polls, charges, _⟩ := RustNfaMatch.match_input_contract wf room ran
  have visitedFits := (count width.positiveCap).trans_lt width.cap
  have generatedFits := charges.trans_lt wordFits
  have elapsedFits : clock inputs.samples r.polls < 2^128 :=
    (Nat.div_le_self (nanos inputs.samples r.polls) 1000000).trans_lt
      ((width.elapsed r.polls polls).trans (by decide))
  have deadlineFits : asNanos inputs.deadlineMs < 2^64 * 1000000000 :=
    (MatchSource.duration_bound _ width.configDeadline).trans (by decide)
  let out := expected inputs r (clock inputs.samples r.polls)
  have execution : executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods inputs = .ok out := by
    rw [execute_default_exact inputs wf room wordFits, ran]
    rfl
  obtain ⟨vis, gen, ms, extract⟩ := expected_worker_fields inputs r (clock inputs.samples r.polls)
  refine ⟨out, execution, ?_, ?_, ?_, extract, deadlineFits⟩
  · rw [vis, BitVec.toNat_ofNat, Nat.mod_eq_of_lt visitedFits]
  · rw [gen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt generatedFits]
  · rw [ms, BitVec.toNat_ofNat, Nat.mod_eq_of_lt elapsedFits]

namespace Controls

def zeroSamples : Samples where
  start := 0
  stamps _ := 0
  ordered := by simp
  afterStart := by simp

def lateSamples : Samples where
  start := 1000000
  stamps index := 1000000 + index * 4000000
  ordered := by intro a b order; omega
  afterStart := by intro index; omega

def observed (raw : Except Fault Execution) : Option (BackendResult × Nat × Nat) :=
  raw.toOption.map (fun result => (result.report, result.worker.polls, result.elapsedReads))

/-- A fresh Rust strict comparison changes the result at exact equality.
The default body polls before charging either execution. -/
theorem strict_rust_clock_control :
    let args : Invocation := ⟨RustNfaMatch.Controls.one, 1, 1, 0, "雪", zeroSamples⟩
    observed (executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods args) =
      some (⟨.timeout, none, none, 1, 0, 0, 0⟩, 1, 2) ∧
    observed (executeDefault pinnedDefault strictClockWorker MatchRelA4Linked.methods args) =
      some (⟨.found, some "雪", some "in_language", 1, 1, 0, 0⟩, 1, 2) := by
  decide +kernel

/-- The late sample publishes elapsed time for a complete match and for
a charged state refusal. It cannot add a poll or change either stop. -/
theorem terminal_and_limit_controls :
    let hit : Invocation := ⟨RustNfaMatch.Controls.one, 1, 1, 1, "雪", lateSamples⟩
    let fresh : Invocation := ⟨RustNfaStep.Controls.graph, 3, 1, 1, "雪", lateSamples⟩
    let empty : Invocation := ⟨RustNfaStep.Controls.graph, 3, 1, 0, "", lateSamples⟩
    observed (executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods hit) =
      some (⟨.found, some "雪", some "in_language", 1, 1, 4, 0⟩, 1, 2) ∧
    observed (executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods fresh) =
      some (⟨.stateLimit, none, none, 1, 1, 4, 0⟩, 1, 2) ∧
    observed (executeDefault pinnedDefault pinnedWorker MatchRelA4Linked.methods empty) =
      some (⟨.exhausted, none, none, 1, 0, 0, 0⟩, 0, 1) := by
  decide +kernel

end Controls


end RegexRel.MatchRelC3Timed
