module

public import RegexRel.MatchRelG3Execution
public import RegexRel.MatchRelD4CapturedAdmission
public import RegexRel.MatchRelD2MirRegLeavesRefinement
public import RegexRel.MatchRelD2MirFromExprBounds
public import RegexRel.SourceMatch.Subject
public import RegexRel.SourceMatch.Clock

/-!
# The derivative backend entry

The first projection uses the captured worker with the recursive memoized
derivative. Its witness is formed from the caller's entire oriented input.
The byte-level machine and the separate two-map realization refine this
projection under their respective representation bounds.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Brzo

open MatchRelG3Measured (Hashes)
open RustNfaArena (Resources)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (brzozowski seed)
open MatchSource (Samples nanos residualPolls)
open MatchReport (RawResult)
open MatchCLI (Request)
open MatchRelD2Steps (Memo)
open MatchRelD2MirWorker (Trace)
open MatchRelD2MirCaptured (captured)
open MatchRelD2MirBackend (derivativeStorage)
open MatchRelD2MirDerivative (recursiveMemo)

abbrev Record := Trace Reg Memo

def execute (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) :
    Option Record :=
  captured.execute (recursiveMemo h.derivative) derivativeStorage q.cap q.deadline
    (nanos samples) s (Reg.fromExpr e) []

def run (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) :
    Option RawResult :=
  (execute h samples e s q).map (captured.raw s (nanos samples))

theorem run_eq (h : Hashes) (rs : Resources) (samples : Samples) (e : Expr)
    (s : String) (q : Request) :
    run h samples e s q = (MatchRelG3Execution.methods h rs samples).brzozowski e s q := rfl

def report (samples : Samples) (e : Expr) (s : String) (q : Request) :=
  RustResidualMatch.run brzozowski (MatchSource.limits q.cap q.deadline samples)
    (Reg.fromExpr e) (sourceWord s)

def answer (samples : Samples) (e : Expr) (s : String) (q : Request) :=
  let result := report samples e s q
  MatchOrient.residualRaw s (MatchSource.clock samples (residualPolls result)) result

theorem trace (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length < 2^64) :
    ∃ t, execute h samples e s q = some t ∧
      t.report = report samples e s q ∧
      t.polls = residualPolls (report samples e s q) ∧
      (recursiveMemo h.derivative).Valid t.memo ∧
      captured.raw s (nanos samples) t = answer samples e s q ∧
      (∃ used, MatchRelD2Worker.PrefixResult e (sourceWord s) t.report used) ∧
      (∀ b, t.report.stop = .decided b → (b = true ↔ sourceWord s ∈ e.denote)) := by
  obtain ⟨t, ran, same, polls, valid, exactRaw, pre, sem⟩ :=
    MatchRelD2MirBackend.worker_trace_exact (recursiveMemo h.derivative) [] q.cap q.deadline
      (nanos samples) e s (by intro x hx; cases hx) width
  exact ⟨t,ran,same,polls,valid,exactRaw,by rw [same]; exact pre,by rw [same]; exact sem⟩

theorem result (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length < 2^64) :
    run h samples e s q = some (answer samples e s q) := by
  obtain ⟨_,ran,_,_,_,raw,_⟩ := trace h samples e s q width
  rw [run,ran,Option.map_some,raw]

end RegexRel.SourceMatch.Brzo
