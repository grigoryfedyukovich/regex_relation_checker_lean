module
public import RegexRel.SourceMatch.BrzoBinding
public import RegexRel.SourceMatch.BrzoDrive
public import RegexRel.SourceMatch.BrzoControls

/-!
# Entry refinement for the derivative Match method

The worker, the byte interpreter and the two-map storage implementation
agree for the same subject, memory representative and actual poll schedule.
The tests for admissibility and earliest stopping come from unbounded keys.
No successful execution or expected verdict is an input hypothesis.
-/
@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3Measured (Hashes)
open MatchRelG3NativeModel (Address)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (brzozowski seed)
open MatchSource (Samples nanos residualPolls limits clock)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchRelD4Exact (Exact)
open MatchRelD4FirstStop (rawCursor codeOutcome)
open MatchRelD4Metered (Metered)
open MatchRelD2MirCaptured (captured captured_exact_operands)
open MatchRelD2MirBackend (derivativeStorage)
open MatchRelD2MirDerivative (recursiveMemo)
open RustParserStream (currentOffset)

namespace Brzo
def bytes (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) : Option Record := do
  let key ← convert a e
  drive (advance h) samples s.toByteArray q ((sourceWord s).length + 1) 0 (seed key) [] 0

theorem bytes_exact (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) (env : Platform samples s q) :
    bytes a h samples e s q = execute h samples e s q := by
  have start : currentOffset s 0 = 0 := by rw [RustParserStream.current_offset_exact]; rfl
  have eq := drive_exact h samples s q env e (sourceWord s) (i := 0)
    (List.drop_zero ..) .start rfl
  rw [start] at eq
  rw [bytes,convert_exact,Option.bind_eq_bind,Option.bind_some,eq,execute,captured_exact_operands]
  rfl

def render (samples : Samples) (s : String) (t : Record) : RawResult :=
  { captured.raw s (nanos samples) t with
    analysis := Clock.reportMs (Clock.splitNs (nanos samples t.polls)) }

theorem render_exact (samples : Samples) (s : String) (t : Record)
    (fit : nanos samples t.polls < 2^64 * 1000000000) :
    render samples s t = captured.raw s (nanos samples) t := by
  rw [render,(Clock.split_exact fit).2.2.1]
  rfl

structure Verified (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) (t : Record) (raw : RawResult) : Prop where
  worker : run h samples e s q = some raw
  pinned : ∀ {f p}, BuiltinPin.load f = some p → admitted f h samples e s q = some raw
  machine : bytes a h samples e s q = some t
  storage : stored a h samples e s q = some raw
  entry : execute h samples e s q = some t
  publication : render samples s t = raw
  states : t.report = report samples e s q
  polls : t.polls = residualPolls t.report
  bounded : t.polls ≤ (sourceWord s).length
  memo : (recursiveMemo h.derivative).Valid t.memo
  charged : ∃ used, MatchRelD2Worker.PrefixResult e (sourceWord s) t.report used
  member : ∀ b, t.report.stop = .decided b → (b = true ↔ sourceWord s ∈ e.denote)
  admission : Exact e s raw (profile e s) (limits q.cap q.deadline samples)
  counters : Metered raw (limits q.cap q.deadline samples)
    (checks e s (limits q.cap q.deadline samples)) (visits e s)
  earliest : AnalysisFirstStop.Earliest q.cap q.deadline 0
    (checks e s (limits q.cap q.deadline samples)) (rawCursor raw) (codeOutcome raw.code)
end Brzo

theorem brzozowski_source_complete (a : Address) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) (env : Brzo.Platform samples s q) :
    ∃ t raw, Brzo.Verified a h samples e s q t raw := by
  obtain ⟨t,ran,same,polls,valid,raw,pre,semantic⟩ := Brzo.trace h samples e s q env.width
  obtain ⟨exactResult,metered,first⟩ := Brzo.receipt samples e s q
  have bounded : t.polls ≤ (sourceWord s).length := by
    rw [polls]
    exact Brzo.terminal_bound samples e s q
  have worker := Brzo.result h samples e s q env.width
  refine ⟨t,Brzo.answer samples e s q,worker,?_,?_,?_,ran,?_,same,?_,bounded,
    valid,pre,semantic,exactResult,metered,first⟩
  · intro f p admission
    exact (Brzo.admitted_exact admission h samples e s q).trans worker
  · exact (Brzo.bytes_exact a h samples e s q env).trans ran
  · exact (Brzo.stored_exact a h samples e s q env.width).trans worker
  · exact (Brzo.render_exact samples s t (env.reads _ bounded)).trans raw
  · rw [same,polls]

end RegexRel.SourceMatch
