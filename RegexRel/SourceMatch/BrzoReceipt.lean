module
public import RegexRel.SourceMatch.BrzoRun
public import RegexRel.SourceMatch.ResidualMap
public import RegexRel.MatchRelD4Metered
public import RegexRel.MatchSource

/-!
# Conversion, maps and admission of a derivative invocation

Map addresses are logical representatives of live aligned allocations.
The exactness result holds for every representative. The two map tables
resolve all hash collisions by structural equality.
-/
@[expose] public section
namespace RegexRel.SourceMatch.Brzo
open MatchRelG3Measured (Hashes)
open MatchRelG3NativeModel (Address)
open MatchRelG3Converted (word_reservations)
open MatchRelD2MirFromExpr (capturedFromExpr captured_from_expr_exact)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (brzozowski seed)
open MatchSource (Samples nanos residualPolls limits clock)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchRelD4Exact (routeProfile Exact)
open MatchRelD4FirstStop (rawCursor codeOutcome routeTests raw_earliest_stop)
open MatchRelD4Metered (Metered routePrefixNeed timed_residual_receipt)

def convert (a : Address) (e : Expr) : Option Reg :=
  capturedFromExpr a.value (fun n => decide (n ≤ 2^64-1)) (2^64-1) e

theorem convert_exact (a : Address) (e : Expr) : convert a e = some (Reg.fromExpr e) :=
  captured_from_expr_exact a.value a.aligned a.live _ _ e (word_reservations _ e)

def stored (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) : Option RawResult := do
  let key ← convert a e
  (Residual.brzoRaw h.derivative key s ⟨q.cap,q.deadline,2^64-1⟩ samples).toOption

theorem stored_exact (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) (width : (sourceWord s).length < 2^64) :
    stored a h samples e s q = run h samples e s q := by
  have ok : (sourceWord s).length ≤ 2^64-1 := by omega
  rw [stored, convert_exact, Option.bind_eq_bind, Option.bind_some,
    Residual.brzo_exact _ _ _ _ _ ok, result h samples e s q width]
  rfl

abbrev profile (e : Expr) (s : String) :=
  routeProfile .derivative (by decide) .forward e s

abbrev checks (e : Expr) (s : String) (lim : MatchOrient.Limits) :=
  routeTests .derivative (by decide) .forward e s lim

abbrev visits (e : Expr) (s : String) :=
  routePrefixNeed .derivative (by decide) .forward e s

theorem receipt (samples : Samples) (e : Expr) (s : String) (q : Request) :
    let lim := limits q.cap q.deadline samples
    let raw := answer samples e s q
    Exact e s raw (profile e s) lim ∧
    Metered raw lim (checks e s lim) (visits e s) ∧
    AnalysisFirstStop.Earliest q.cap q.deadline 0 (checks e s lim)
      (rawCursor raw) (codeOutcome raw.code) := by
  obtain ⟨raw,ran,_,exactResult,metered⟩ :=
    timed_residual_receipt ⟨0,0,0⟩ ⟨[],0,0⟩ e .derivative (by decide) .forward
      s samples q.cap q.deadline
  have same : answer samples e s q = raw := Option.some.inj ran
  dsimp only
  rw [same]
  exact ⟨exactResult,metered,raw_earliest_stop (by decide) ran⟩

theorem terminal_bound (samples : Samples) (e : Expr) (s : String) (q : Request) :
    residualPolls (report samples e s q) ≤ (sourceWord s).length := by
  simpa only [report,RustResidualMatch.run,seed,Nat.zero_add] using MatchSource.residual_poll_bound brzozowski q.cap
    q.deadline samples (sourceWord s) (seed (Reg.fromExpr e))

end RegexRel.SourceMatch.Brzo
