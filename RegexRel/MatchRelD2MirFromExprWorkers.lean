module

public import RegexRel.MatchRelD2MirFromExprRefinement
public import RegexRel.MatchRelD2MirBackend
public import RegexRel.MatchRelD2MirDerivativeConstruct
public import RegexRel.MatchRelD3MirAntimirovRefine
public import RegexRel.MatchRelD3MirDagConstruct

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalReg initialForm sourceForm)
open MatchRelA3Charset (intervalBox)
open RustPublicParsedMatch (sourceWord)
open MatchReport (RawResult)
open MatchSource (Samples clock residualPolls)
open RustResidualMatch (run seed brzozowski antimirov)

structure Setup where
  address : UInt64
  reserve : Nat → Bool
  wordMax : Nat
  aligned : address &&& (intervalBox.alignment - 1) = 0
  live : address ≠ 0

/-- Pass the actual returned key to the worker. Successful conversion
    supplies the erased proof needed for the normal-key worker interface. -/
def Setup.start (setup : Setup) (expression : Expr)
    (reserved : Reserved setup.reserve setup.wordMax expression) : Option NormalReg :=
  match converted : capturedFromExpr setup.address setup.reserve setup.wordMax expression with
  | none => none
  | some key =>
    let expected := captured_from_expr_exact setup.address setup.aligned setup.live
      setup.reserve setup.wordMax expression reserved
    let same := Option.some.inj (converted.symm.trans expected)
    some ⟨key, same.symm ▸ Reg.fromExpr_normal expression⟩

theorem start_exact (setup : Setup) (expression : Expr)
    (reserved : Reserved setup.reserve setup.wordMax expression) :
    setup.start expression reserved = some ⟨Reg.fromExpr expression, Reg.fromExpr_normal expression⟩ := by
  have expected := captured_from_expr_exact setup.address setup.aligned setup.live
    setup.reserve setup.wordMax expression reserved
  unfold Setup.start
  split
  next failed => rw [expected] at failed; cases failed
  next key converted => exact congrArg some (Subtype.ext (Option.some.inj (converted.symm.trans expected)))

def derivativeFromSource (setup : Setup) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (cap deadline : Nat) (nanos : Nat → Nat) (expression : Expr) (subject : String)
    (reserved : Reserved setup.reserve setup.wordMax expression) : Option RawResult := do
  let key ← setup.start expression reserved
  let plan := MatchRelD2MirCaptured.captured
  let memo := MatchRelD2MirDerivative.recursiveMemoWithConstructs hash
  (plan.execute memo MatchRelD2MirBackend.derivativeStorage cap deadline nanos subject key.val []).map
    (plan.raw subject nanos)

theorem derivative_source_exact (setup : Setup) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (cap deadline : Nat) (nanos : Nat → Nat) (expression : Expr) (subject : String)
    (reserved : Reserved setup.reserve setup.wordMax expression) (width : (sourceWord subject).length < 2^64) :
    let result := run brzozowski (MatchRelD2MirRefine.limits cap deadline nanos)
      (Reg.fromExpr expression) (sourceWord subject)
    derivativeFromSource setup hash cap deadline nanos expression subject reserved =
      some (MatchOrient.residualRaw subject (nanos (residualPolls result) / 1000000) result) := by
  let memo := MatchRelD2MirDerivative.recursiveMemoWithConstructs hash
  have valid : memo.Valid [] := by intro entry present; cases present
  obtain ⟨trace, ran, _, _, _, record, _⟩ := MatchRelD2MirBackend.worker_trace_exact
    memo [] cap deadline nanos expression subject valid width
  simp only [derivativeFromSource, start_exact setup expression reserved, bind, Option.bind]
  change (MatchRelD2MirCaptured.captured.execute memo MatchRelD2MirBackend.derivativeStorage
    cap deadline nanos subject (Reg.fromExpr expression) []).map _ = _
  rw [ran]
  exact congrArg some record

def antimirovFromSource (setup : Setup) (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples) (expression : Expr) (subject : String)
    (reserved : Reserved setup.reserve setup.wordMax expression) : Option RawResult := do
  let key ← setup.start expression reserved
  let form := initialForm key.val key.property
  let memo := MatchRelD3MirDag.composedMemo hash
  let image := MatchRelD3MirAntimirov.captured
  let walked := MatchRelD3MirAntimirov.walkImage antimirov memo image cfg samples
    (sourceWord subject) (seed form) [] 0
  walked.toOption.map (fun out => MatchRelD3MirAntimirov.packRaw image subject (clock samples out.polls) out.report)

theorem antimirov_source_exact (setup : Setup) (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples) (expression : Expr) (subject : String)
    (reserved : Reserved setup.reserve setup.wordMax expression)
    (width : (sourceWord subject).length ≤ cfg.wordMax) :
    let result := run antimirov (MatchSource.limits cfg.cap cfg.deadline samples)
      (sourceForm expression) (sourceWord subject)
    antimirovFromSource setup hash cfg samples expression subject reserved =
      some (MatchOrient.residualRaw subject (clock samples (residualPolls result)) result) := by
  let memo := MatchRelD3MirDag.composedMemo hash
  let root := sourceForm expression
  have valid : memo.Valid [] := by intro entry present; cases present
  have room : (seed root).generated + (sourceWord subject).length ≤ cfg.wordMax := by
    simpa [seed] using width
  obtain ⟨memoOut, ran, _⟩ := MatchRelD3MirAntimirov.captured_walk_exact antimirov memo cfg samples
    (sourceWord subject) (seed root) [] root (RustResidualMatch.start_good _ _) rfl valid room
  simp only [antimirovFromSource, start_exact setup expression reserved, bind, Option.bind]
  change (MatchRelD3MirAntimirov.walkImage antimirov memo MatchRelD3MirAntimirov.captured cfg samples
    (sourceWord subject) (seed root) [] (seed root).generated).toOption.map _ = _
  rw [ran]
  exact congrArg some (MatchRelD3MirAntimirov.captured_raw_exact _ _ _)

end RegexRel.MatchRelD2MirFromExpr
