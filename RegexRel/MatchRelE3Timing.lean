module

public import RegexRel.MatchRelE3Clocks

@[expose] public section
namespace RegexRel.MatchRelE3

open MatchSource (Samples SetupClock clock millis elapsed nanos)

/-- Ordered boundaries in an invocation accounting model. The terminal read
may be later than every worker poll without adding another poll. -/
structure TimingBoundaries where
  setup : SetupClock
  terminal : Nat
  validated : Nat
  rendered : Nat
  terminalBeforeValidation : setup.worker.stamps terminal ≤ validated
  validationBeforeRendering : validated ≤ rendered

def TimingBoundaries.setupNanos (t : TimingBoundaries) : Nat := t.setup.ready - t.setup.called
def TimingBoundaries.workerNanos (t : TimingBoundaries) : Nat := nanos t.setup.worker t.terminal
def TimingBoundaries.validationNanos (t : TimingBoundaries) : Nat :=
  t.validated - t.setup.worker.stamps t.terminal
def TimingBoundaries.renderingNanos (t : TimingBoundaries) : Nat := t.rendered - t.validated

theorem TimingBoundaries.worker_domain (t : TimingBoundaries) :
    elapsed t.setup.called (t.setup.worker.stamps t.terminal) = t.setupNanos + t.workerNanos :=
  MatchSource.wrapper_elapsed t.setup t.terminal

theorem TimingBoundaries.total_nanos (t : TimingBoundaries) :
    elapsed t.setup.called t.rendered =
      t.setupNanos + t.workerNanos + t.validationNanos + t.renderingNanos := by
  have worker := t.worker_domain
  have start := t.setup.setupOrdered
  have stamp := t.setup.worker.afterStart t.terminal
  have align := t.setup.workerStarts
  have validation := t.terminalBeforeValidation
  have rendering := t.validationBeforeRendering
  unfold elapsed TimingBoundaries.validationNanos TimingBoundaries.renderingNanos at *
  omega

theorem TimingBoundaries.phase_millis (t : TimingBoundaries) :
    let phases := millis t.setupNanos + millis t.workerNanos +
      millis t.validationNanos + millis t.renderingNanos
    phases ≤ millis (elapsed t.setup.called t.rendered) ∧
      millis (elapsed t.setup.called t.rendered) ≤ phases + 3 := by
  have a := MatchSource.elapsed_floor t.setupNanos
  have b := MatchSource.elapsed_floor t.workerNanos
  have c := MatchSource.elapsed_floor t.validationNanos
  have d := MatchSource.elapsed_floor t.renderingNanos
  rw [t.total_nanos]
  unfold millis at *
  omega

def lateTerminalSamples : Samples where
  start := 9000000
  stamps i := 9000000 + i * 1000000
  ordered := by intro i j order; omega
  afterStart := by intro i; omega

def setupBeforeLateTerminal : SetupClock where
  called := 0
  ready := 9000000
  worker := lateTerminalSamples
  setupOrdered := Nat.zero_le _
  workerStarts := rfl

/-- The worker finishes after a timely scalar poll, reads one millisecond
at publication, and reports a separate ten-millisecond wrapper elapsed
time that includes nine milliseconds of setup. -/
theorem late_terminal_control :
    let t := setupBeforeLateTerminal
    (MatchSource.timedNfa RustNfaMatch.Controls.one 1 1 1 t.worker [RustNfaMatch.Controls.snow]).map
      (fun (r, ms) => (r.stop,r.polls,r.transitions,ms)) = some (.decided true,1,1,1) ∧
      millis (elapsed t.called (t.worker.stamps 1)) = 10 ∧
      millis (t.ready-t.called) = 9 ∧ clock t.worker 1 = 1 := by
  decide +kernel

end RegexRel.MatchRelE3
