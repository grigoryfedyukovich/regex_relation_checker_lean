module

public import RegexRel.SourceMatch.ResidualPeak

/-!
M9 P16. Specialize the two-map execution to finite collision-safe arrays
and the recursive derivative and raw-form call trees. Each certificate
identifies one returned store, its charged history, its mathematical report
and an entry ceiling independent of the chosen hashes.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelD1MirInit
open MatchRelD1MirIntern (Rep)
open RustResidualMatch (Model run brzozowski Edge)
open RustPublicParsedMatch (sourceWord)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open MatchRelD2Steps (MemoKey)
open MatchRelD3MemoWalk (TermKey)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MirAntimirov (Config)
open MatchRelD2MirDerivative (recursiveMemoWithConstructs)
open MatchRelD3MirRawConstruct (inspectedModel inspectedMemo)
open MatchRelD1MirCallKeyBudget
open MatchSource (Samples limits residualPolls clock)

namespace Residual

variable {K J V : Type} [DecidableEq K] [DecidableEq J] {m : Model K}
  {ops : PrivateMemo m (Memo J V)}

structure Certificate (worker : Worker) (inner : Key K) (outer : Key EdgeKey)
    (rule : Rule ops) (start : K) (input : String) (cfg : Config) (samples : Samples)
    (bound : Nat) (out : Result K (Memo J V)) : Prop where
  ran : executeTwoMaps m worker inner.operations #[] outer.operations #[] (fun a => [a]) ops
    cfg samples input start [] = .ok out
  tables : Rep inner.operations out.live.store
  report : ∃ edges : List Edge, EdgeRep outer.operations out.live.outer edges ∧
    (out.project edges).model.report = run m (limits cfg.cap cfg.deadline samples) start (sourceWord input)
  polls : out.polls = residualPolls (run m (limits cfg.cap cfg.deadline samples) start (sourceWord input))
  initial : Safe inner outer rule cfg.cap (seed worker inner start) []
  last : Safe inner outer rule cfg.cap out.live out.memo
  steps : out.live.generated ≤ (sourceWord input).length
  history : History inner outer ops cfg.cap (seed worker inner start) []
    ((sourceWord input).take out.live.generated) out.live out.memo
  memo : out.memo.length ≤ bound

variable {worker : Worker} {inner : Key K} {outer : Key EdgeKey} {rule : Rule ops}
  {start : K} {input : String} {cfg : Config} {samples : Samples}
  {bound : Nat} {out : Result K (Memo J V)}

theorem Certificate.peak (cert : Certificate worker inner outer rule start input cfg samples bound out) :
    occupancy out.live out.memo ≤
      2 * min (max 1 cfg.cap) (out.live.generated + 1) + out.live.generated + bound :=
  cert.last.ceiling bound cert.memo

theorem Certificate.at_prefix (cert : Certificate worker inner outer rule start input cfg samples bound out)
    (n : Nat) (charged : n ≤ out.live.generated) :
    ∃ s a, History inner outer ops cfg.cap (seed worker inner start) []
        ((sourceWord input).take n) s a ∧
      History inner outer ops cfg.cap s a
        (((sourceWord input).take out.live.generated).drop n) out.live out.memo ∧
      s.generated = n ∧ Safe inner outer rule cfg.cap s a ∧ Growth rule.hash s a out.live out.memo ∧
      occupancy s a ≤ occupancy out.live out.memo := by
  have within : n ≤ ((sourceWord input).take out.live.generated).length := by
    rw [List.length_take,Nat.min_eq_left cert.steps]
    exact charged
  simpa only [List.take_take,Nat.min_eq_left charged,seed_eq,Nat.zero_add] using
    cert.history.peaks cert.initial n within

theorem certify (worker : Worker) (inner : Key K) (outer : Key EdgeKey) (rule : Rule ops)
    (start : K) (input : String) (cfg : Config) (samples : Samples) (bound : Nat)
    (normal : rule.good start) (valid : ops.Valid []) (width : (sourceWord input).length ≤ cfg.wordMax)
    (limit : ∀ result : Result K (Memo J V),
      executeTwoMaps m worker inner.operations #[] outer.operations #[] (fun a => [a]) ops
        cfg samples input start [] = .ok result → result.memo.length ≤ bound) :
    ∃ result, Certificate worker inner outer rule start input cfg samples bound result := by
  obtain ⟨result,edges,ran,agree,polls,ids,transitions,_⟩ :=
    execute_two_maps_exact m worker inner.operations inner.laws #[] inner.empty
      outer.operations outer.laws #[] outer.empty (fun a => [a]) (fun _ => rfl) ops cfg samples
      input start [] valid width
  have initial := safe_seed worker inner outer rule cfg.cap start normal valid
  obtain ⟨used,rest,split,trace⟩ := history_of_walk worker inner outer ops cfg samples (sourceWord input)
    (seed worker inner start) [] 0 result ran
  have count : result.live.generated = used.length := by
    simpa only [seed_eq,Nat.zero_add] using trace.count
  refine ⟨result,ran,ids,⟨edges,transitions,agree⟩,polls,initial,(trace.preserves initial).1,
    ?_,?_,limit result ran⟩
  · rw [count,split,List.length_append]
    exact Nat.le_add_right ..
  · rw [count,split,List.take_left]
    exact trace

def derivativeRule (hash : MemoKey → UInt64) : Rule (recursiveMemoWithConstructs hash) :=
  ⟨Reg.Normal,hash,fun key _ h => RustResidualFrontier.derive_normal _ key h,
    fun memo key c h => checked_derivative_retains hash key h c memo⟩

def formRule (hash : TermKey → UInt64) : Rule (inspectedMemo hash) :=
  ⟨fun _ => True,hash,fun _ _ _ => trivial,
    fun memo key c _ => checked_partial_retains hash key c memo⟩

theorem brzo_store (hash : MemoKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    ∃ out, Certificate .brzozowski reg edge (derivativeRule hash) start input cfg samples
      (derivativeRouteCharge start input) out := by
  apply certify _ _ _ _ _ _ _ _ _ normal _ width
  · exact actual_derivative_memo_budget hash reg.operations reg.laws #[] reg.empty
      edge.operations edge.laws #[] edge.empty cfg samples input start normal
  · intro row mem
    cases mem

theorem anti_store (hash : TermKey → UInt64) (start : Reg) (normal : start.Normal)
    (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    let initial := antimirovInitial start normal
    ∃ out, Certificate .antimirov form edge (formRule hash) initial input cfg samples
      (partialRouteCharge initial input) out := by
  dsimp only
  apply certify _ _ _ _ _ _ _ _ _ trivial _ width
  · exact actual_partial_memo_budget hash form.operations form.laws #[] form.empty
      edge.operations edge.laws #[] edge.empty cfg samples input (antimirovInitial start normal)
  · intro row mem
    cases mem

end Residual

open Residual (Certificate reg edge form derivativeRule formRule)

/-- Both checked recursive workers, arbitrary private hash functions, and
the concrete single-bucket state and transition maps. No successful-run
or map-correctness hypothesis is required. -/
theorem residual_store_simulation (derHash : MemoKey → UInt64) (termHash : TermKey → UInt64)
    (start : Reg) (normal : start.Normal) (input : String) (cfg : Config) (samples : Samples)
    (width : (sourceWord input).length ≤ cfg.wordMax) :
    (∃ out, Certificate .brzozowski reg edge (derivativeRule derHash) start input cfg samples
      (derivativeRouteCharge start input) out) ∧
    (∃ out, Certificate .antimirov form edge (formRule termHash) (antimirovInitial start normal)
      input cfg samples (partialRouteCharge (antimirovInitial start normal) input) out) :=
  ⟨Residual.brzo_store derHash start normal input cfg samples width,
    Residual.anti_store termHash start normal input cfg samples width⟩

end RegexRel.SourceMatch
