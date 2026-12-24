module

public import RegexRel.SourceRelation.Checked.CommandFields

/-! Retain the render readings from the worker's own trace. In particular,
a rejected size check has no construction reading and the publication
clock starts immediately after the parsing duration. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open BuilderDispatch (Memory)
open RegexAbsenceCertificate (Prepared)
open Relation42 (Time Outcome)

set_option maxRecDepth 17000
set_option maxHeartbeats 3200000

def spanAt (t : Time) (i : Nat) : Clock.Span :=
  ⟨t.read i,t.read (i+1)⟩

def earlySpan (t : Time) : Guarded.Issue → Clock.Span
  | .parse _ e => if e.kind = .unsupported then spanAt t 2 else ⟨t.read 0,t.read 0⟩
  | .build r => match r.reason with
    | .size _ => spanAt t 2
    | .timeout => spanAt t 4

variable {pin : Canonical.Capture} {m : Memory} {cfg : NativeConfig}
  {x : RelationModel.Request} {t : Time}

/-- The executable takes the very same values from selection through
handoff as the typed command. Projecting the result drops only the clock. -/
def timedRelation (c : Relation42.Certificate pin) (m : Memory) (cfg : NativeConfig)
    (x : RelationModel.Request) (t : Time) : Option (Outcome × Clock.Span) := do
  let s ← TextEntry.select c.command.preparation.selection canonical cfg true x
  match ← Relation42.prepare c m cfg s.request t.buildMillis with
  | .error issue =>
    let reply ← Relation42.reject c .command s issue
    return (reply, earlySpan t issue)
  | .ok work =>
    let seen ← t.schedule work.built work.worker.cap.toNat work.worker.deadline.toNat
    let reply ← Relation42.handoff c .command s cfg work.worker work.built seen
    return (reply, seen.timed.trace.terminal.render)

theorem timedRelation_projects (c : Relation42.Certificate pin) (m : Memory)
    (cfg : NativeConfig) (x : RelationModel.Request) (t : Time) :
    (timedRelation c m cfg x t).map Prod.fst = Relation42.run c m .command cfg x t := by
  unfold timedRelation Relation42.run
  simp only [Relation42.Caller.viaCLI]
  cases sel : TextEntry.select c.command.preparation.selection canonical cfg true x with
  | none => rfl
  | some s =>
    simp only [Bind.bind,Option.bind_some]
    cases h : Relation42.prepare c m cfg s.request t.buildMillis with
    | none => rfl
    | some r =>
      cases r with
      | error e =>
        simp only [Option.bind_some]
        cases Relation42.reject c .command s e <;> rfl
      | ok w =>
        simp only [Option.bind_some]
        cases t.schedule w.built w.worker.cap.toNat w.worker.deadline.toNat with
        | none => rfl
        | some seen =>
          simp only [Option.bind_some]
          cases Relation42.handoff c .command s cfg w.worker w.built seen <;> rfl

theorem render_readings {b : Prepared} {cap deadline : Nat} {seen : Observed.Run b}
    (ran : t.schedule b cap deadline = some seen) :
    let trace := seen.timed.trace
    trace.terminal.render =
      spanAt t (5 + trace.polls.length + if trace.terminal.witness.isSome then 5 else 1) ∧
    trace.frontend = t.frontend ∧ trace.valid = true := by
  unfold Relation42.Time.schedule at ran
  obtain ⟨_,valid,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨worker,rows⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  have positive : t.valid = true := by simpa [guard] using valid
  cases Option.some.inj ran
  dsimp only
  refine ⟨?_,rfl,t.trace_valid positive _ _⟩
  simp only [Relation42.Time.trace,Relation42.Time.polls_length,Relation42.Time.terminal_branch]
  rfl

/-- On a search, one and the same trace supplies the report phases, the
render span and the checked worker decision. The early cases identify
which preceding clocks were reached. -/
def MeasuredRelation (c : Relation42.Certificate pin) (cfg : NativeConfig)
    (x : RelationModel.Request) (t : Time) (answer : Outcome) (span : Clock.Span) : Prop :=
  (∃ issue, Guarded.FirstOf (Guarded.order cfg x t.buildMillis) issue ∧
      answer = Relation42.first issue ∧ span = earlySpan t issue) ∨
  ∃ ready, ∃ b : Prepared, ∃ seen : Observed.Run b, ∃ reply,
    Relation42.Decision c cfg x t ready b seen reply ∧
    answer = .report reply (ReportReturn.measuredFields x cfg.settings b reply seen.timed.trace.phases) ∧
    span = seen.timed.trace.terminal.render ∧
    span = spanAt t (5 + seen.timed.trace.polls.length +
      if seen.timed.trace.terminal.witness.isSome then 5 else 1) ∧
    seen.timed.trace.valid = true

theorem timedRelation_complete (c : Relation42.Certificate pin)
    (scope : Scope.Canonical cfg (Guarded.texts x)) (ascii : cfg.alphabet = .ascii)
    (mem : m.Valid) (clock : t.valid = true) :
    ∃ out span, timedRelation c m cfg x t = some (out,span) ∧
      Relation42.run c m .command cfg x t = some out ∧
      Relation42.run c m .library cfg x t = some out ∧
      Relation42.Correct c cfg x t out ∧ MeasuredRelation c cfg x t out span := by
  obtain ⟨original,both,correct⟩ := Relation42.common c scope ascii mem clock
  suffices ∃ out span, timedRelation c m cfg x t = some (out,span) ∧
      MeasuredRelation c cfg x t out span by
    obtain ⟨out,span,ran,measured⟩ := this
    have projected := timedRelation_projects c m cfg x t
    rw [ran,both .command,Option.map_some,Option.some.injEq] at projected
    change out = original at projected
    subst out
    exact ⟨_,_,ran,both .command,both .library,correct,measured⟩
  have stage := Relation42.prepare_exact c t.buildMillis scope mem
  have selected : TextEntry.select c.command.preparation.selection canonical cfg true x =
      some (TextEntry.expected true x) := Relation42.select c .command scope ascii
  have same : (TextEntry.expected true x).request = x := rfl
  cases admitted : Guarded.prepare cfg x t.buildMillis with
  | error issue =>
    rw [admitted] at stage
    refine ⟨_,_,?_,Or.inl ⟨issue,(Guarded.refusal_first ..).mp admitted,rfl,rfl⟩⟩
    simp only [timedRelation,selected,Bind.bind,Option.bind_some,same,stage,Relation42.reject_exact]
    rfl
  | ok ready =>
    rw [admitted] at stage
    obtain ⟨b,built,safe,prepared⟩ := stage
    obtain ⟨seen,reply,result,returned⟩ :=
      Relation42.decision c t admitted built safe scope.cap.1 clock
    obtain ⟨reads,_,valid⟩ := render_readings result.scheduled
    refine ⟨_,_,?_,Or.inr ⟨ready,b,seen,reply,result,rfl,rfl,reads,valid⟩⟩
    have body := returned .command
    simp only [Relation42.Caller.viaCLI] at body
    simp only [timedRelation,selected,Bind.bind,Option.bind_some,same,prepared,
      result.scheduled,body]
    rfl

end RegexRel.SourceRelation.Checked.Command42
