module

public import RegexRel.SourceMatch.AntiDag
public import RegexRel.SourceMatch.ResidualMemo
public import RegexRel.MatchRelG3NativeModel
public import RegexRel.MatchRelD4Metered
public import RegexRel.MatchSource

/-!
# Correspondence to the two live maps and measured output

The independent state table uses a single bucket, so all collisions take
the structural equality path. Its history, exact vector, polling cursor
and cache keys are tied to the same run and the same subject.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open MatchRelG3Measured (Hashes)
open MatchRelG3NativeModel (Address)
open MatchRelG3Converted (word_reservations)
open MatchRelD2MirFromExpr (capturedFromExpr captured_success_normal captured_from_expr_exact)
open MatchRelD1MirInit (antimirovInitial antimirov_initial_exact)
open MatchRelD1MirCallKeyBudget (partialRouteCharge)
open MatchRelD3MirRawConstruct (inspected_model_eq)
open MatchRelD4Exact (routeProfile Exact)
open MatchRelD4FirstStop (rawCursor codeOutcome routeTests raw_earliest_stop terminalIndex)
open MatchRelD4Metered (Metered routePrefixNeed timed_residual_receipt)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (sourceForm)
open RustPublicParsedMatch (sourceWord)
open MatchSource (Samples nanos residualPolls limits clock)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchOrient (Mode orient send receive)
open Residual (Certificate form edge formRule anti_unique)
open ResidualWrites (Unique)

/-- Invoke the converter and both collision-safe maps. A returned key
carries the normality proof discharged by its successful conversion. -/
def stored (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) : Option RawResult :=
  let reserve := fun n => decide (n ≤ 2^64-1)
  match cvt : capturedFromExpr a.value reserve (2^64-1) e with
  | none => none
  | some r =>
    let normal := captured_success_normal a.value reserve (2^64-1) e r cvt
    (Residual.antiRaw h.partials r normal s (config q) samples).toOption

theorem stored_exact (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) (width : (sourceWord s).length ≤ (config q).wordMax) :
    stored a h samples e s q = run h samples e s q := by
  have converted := captured_from_expr_exact a.value a.aligned a.live _ (2^64-1) e
    (word_reservations _ e)
  unfold stored
  dsimp only
  split
  next failed => rw [converted] at failed; cases failed
  next r cvt =>
    have eq := Option.some.inj (cvt.symm.trans converted)
    subst r
    exact map_implementation h samples e s q width

def Storage (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) : Prop :=
  let start := sourceForm e
  let r := report samples e s q
  ∃ out, Certificate .antimirov form edge (formRule h.partials) start s (config q) samples
      (partialRouteCharge start s) out ∧
    Unique h.partials out.memo ∧ out.live.store.states = r.after.states ∧
      out.live.generated = r.after.generated ∧ out.polls = residualPolls r

theorem map_history (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length ≤ (config q).wordMax) : Storage h samples e s q := by
  have witness := anti_unique h.partials (Reg.fromExpr e) (Reg.fromExpr_normal e) s
    (config q) samples width
  dsimp only at witness
  rw [antimirov_initial_exact] at witness
  obtain ⟨out,cert,unique⟩ := witness
  obtain ⟨edges,_,eq⟩ := cert.report
  have polls := cert.polls
  rw [inspected_model_eq] at eq polls
  exact ⟨out,cert,unique,congrArg (fun r => r.after.states) eq,
    congrArg (fun r => r.after.generated) eq,polls⟩

abbrev profile (mode : Mode) (e : Expr) (s : String) :=
  routeProfile .antimirov (by decide) mode e s

abbrev checks (mode : Mode) (e : Expr) (s : String) (lim : MatchOrient.Limits) :=
  routeTests .antimirov (by decide) mode e s lim

abbrev visits (mode : Mode) (e : Expr) (s : String) :=
  routePrefixNeed .antimirov (by decide) mode e s

structure Receipt (mode : Mode) (samples : Samples) (e : Expr) (s : String)
    (q : Request) (out : RawResult) : Prop where
  timed : out.analysis = clock samples (terminalIndex out)
  exact : Exact e s out (profile mode e s) (limits q.cap q.deadline samples)
  metered : Metered out (limits q.cap q.deadline samples)
    (checks mode e s (limits q.cap q.deadline samples)) (visits mode e s)
  earliest : AnalysisFirstStop.Earliest q.cap q.deadline 0
    (checks mode e s (limits q.cap q.deadline samples)) (rawCursor out) (codeOutcome out.code)

theorem receipt (mode : Mode) (samples : Samples) (e : Expr) (s : String) (q : Request) :
    Receipt mode samples e s q (receive mode (raw samples (orient mode e) (send mode s) q)) := by
  obtain ⟨out,ran,timed,exactResult,metered⟩ :=
    timed_residual_receipt ⟨0,0,0⟩ ⟨[],0,0⟩ e .antimirov (by decide) mode s samples q.cap q.deadline
  have same : receive mode (raw samples (orient mode e) (send mode s) q) = out := Option.some.inj ran
  rw [same]
  exact ⟨timed,exactResult,metered,raw_earliest_stop (by decide) ran⟩

theorem terminal_bound (samples : Samples) (e : Expr) (s : String) (q : Request) :
    residualPolls (report samples e s q) ≤ (sourceWord s).length := by
  simpa only [report,RustResidualMatch.run,RustResidualMatch.seed,Nat.zero_add] using
    MatchSource.residual_poll_bound RustResidualMatch.antimirov q.cap q.deadline samples
      (sourceWord s) (RustResidualMatch.seed (sourceForm e))

end RegexRel.SourceMatch.Anti
