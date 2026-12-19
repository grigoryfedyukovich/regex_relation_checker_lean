module

public import RegexRel.MatchRelD2MirRefine
public import RegexRel.MatchRelD4Metered

@[expose] public section
namespace RegexRel.MatchRelD2MirBackend

open MatchRelD2MirWorker MatchRelD2MirCaptured
open MatchRelD2MirRefine (limits standard_walk_exact)
open RustResidualMatch MatchRelD2MemoWalk
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open RustAstAdapter (Expr)
open RustNfaArena (Nfa Resources)

/-- Run the captured interner at the worker's miss call site. The transition
    table is interpreted by its successful full-key HashMap projection. -/
def derivativeStorage : StorageCalls Reg :=
  ⟨lookup, MatchRelD1MirIntern.runInterner MatchRelD1MirInternCaptured.derivative, fun es e => e :: es⟩

theorem derivative_storage_exact : StorageExact derivativeStorage :=
  ⟨fun _ _ _ => rfl,
    MatchRelD1MirIntern.runInterner_exact _ MatchRelD1MirInternCaptured.derivative_control,
    fun _ _ => rfl⟩

def worker (ops : PrivateMemo brzozowski Memo) (emptyMemo : Memo) (cap deadline : Nat)
    (nanos : Nat → Nat) (expr : Expr) (subject : String) : Option MatchReport.RawResult :=
  (captured.execute ops derivativeStorage cap deadline nanos subject (Reg.fromExpr expr) emptyMemo).map
    (captured.raw subject nanos)

def backend (ops : PrivateMemo brzozowski Memo) (emptyMemo : Memo) (g : Nfa)
    (expr : Expr) (subject : String) (cap deadline : Nat) (nanos : Nat → Nat) : Option MatchReport.RawResult :=
  facade (fun e s cfg => worker ops emptyMemo cfg.1 cfg.2 nanos e s) g expr subject (cap, deadline)

theorem raw_exact (subject : String) (nanos : Nat → Nat) (t : Trace K Memo)
    (valid : t.report.stop ≠ .invalidStorage) :
    captured.raw subject nanos t = MatchOrient.residualRaw subject (nanos t.polls / 1000000) t.report := by
  unfold Plan.raw MatchOrient.residualRaw MatchOrient.emit
  cases stopped : t.report.stop with
  | decided b => cases b <;> rfl
  | timeout | stateLimit => rfl
  | invalidStorage => exact False.elim (valid stopped)

/-- Exact abstract report, terminal observation, memo validity, and every
    output field of the worker, on every admitted run. -/
theorem worker_trace_exact (ops : PrivateMemo brzozowski Memo) (emptyMemo : Memo) (cap deadline : Nat)
    (nanos : Nat → Nat) (expr : Expr) (subject : String) (validMemo : ops.Valid emptyMemo)
    (width : (sourceWord subject).length < 2^64) :
    let out := run brzozowski (limits cap deadline nanos) (Reg.fromExpr expr) (sourceWord subject)
    ∃ trace, captured.execute ops derivativeStorage cap deadline nanos subject (Reg.fromExpr expr) emptyMemo =
        some trace ∧ trace.report = out ∧ trace.polls = MatchSource.residualPolls out ∧ ops.Valid trace.memo ∧
        captured.raw subject nanos trace = MatchOrient.residualRaw subject
          (nanos (MatchSource.residualPolls out) / 1000000) out ∧
        (∃ used, MatchRelD2Worker.PrefixResult expr (sourceWord subject) out used) ∧
        (∀ answer, out.stop = .decided answer → (answer = true ↔ sourceWord subject ∈ expr.denote)) := by
  dsimp only
  let start := Reg.fromExpr expr
  let out := run brzozowski (limits cap deadline nanos) start (sourceWord subject)
  obtain ⟨trace, exec, same, polls, valid⟩ := standard_walk_exact ops derivativeStorage derivative_storage_exact
    cap deadline nanos (sourceWord subject) (seed start) emptyMemo start validMemo (start_good _ _) rfl
    (by simpa [seed] using width)
  change trace.report = out at same
  have sem := MatchRelD2Worker.brzozowski_worker_sim expr (limits cap deadline nanos) (sourceWord subject)
  have safe : trace.report.stop ≠ .invalidStorage := by rw [same]; exact sem.1
  refine ⟨trace, ?_, same, by simpa only [same] using polls, valid, ?_, sem.2⟩
  · rw [captured_exact_operands, Plan.execute]
    exact exec
  · rw [raw_exact subject nanos trace safe, polls, same]

theorem backend_exact (ops : PrivateMemo brzozowski Memo) (emptyMemo : Memo) (g : Nfa)
    (expr : Expr) (subject : String) (cap deadline : Nat) (nanos : Nat → Nat) (validMemo : ops.Valid emptyMemo)
    (width : (sourceWord subject).length < 2^64) :
    let out := run brzozowski (limits cap deadline nanos) (Reg.fromExpr expr) (sourceWord subject)
    backend ops emptyMemo g expr subject cap deadline nanos =
      some (MatchOrient.residualRaw subject (nanos (MatchSource.residualPolls out) / 1000000) out) := by
  obtain ⟨trace, exec, _, _, _, raw, _⟩ := worker_trace_exact ops emptyMemo cap deadline nanos expr subject validMemo width
  simp only [backend, facade, worker, exec, Option.map_some, raw]

/-- The prepared orientation chooses the exact AST and input reaching the
    trait method. Receiving the raw result yields the public modeled invocation. -/
theorem backend_invoke (ops : PrivateMemo brzozowski Memo) (emptyMemo : Memo) (rs : Resources) (g : Nfa)
    (expr : Expr) (mode : MatchOrient.Mode) (subject : String) (cap deadline : Nat) (samples : MatchSource.Samples)
    (validMemo : ops.Valid emptyMemo) (width : (sourceWord (MatchOrient.send mode subject)).length < 2^64) :
    let lim := MatchSource.limits cap deadline samples
    let out := run brzozowski lim (Reg.fromExpr (MatchOrient.orient mode expr)) (sourceWord (MatchOrient.send mode subject))
    (backend ops emptyMemo g (MatchOrient.orient mode expr) (MatchOrient.send mode subject)
      cap deadline (MatchSource.nanos samples)).map (MatchOrient.receive mode) =
      MatchArena.invoke rs g expr .derivative mode lim subject (MatchSource.clock samples (MatchSource.residualPolls out)) := by
  rw [backend_exact ops emptyMemo g _ _ cap deadline _ validMemo width]
  rfl


end RegexRel.MatchRelD2MirBackend
