module

public import RegexRel.MatchRelG3Measured
public import RegexRel.MatchRelD2MirDerivativeRecursiveMemo
public import RegexRel.MatchRelD3MirPartialRecursiveMemo

@[expose] public section
namespace RegexRel.MatchRelG3Recursive

open RustNfaArena (Resources)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustResidualMatch
open RustPublicParsedMatch (sourceWord)
open RustAntimirovSearch (sourceForm)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (TermKey FormMemo)
open MatchRelD2MirDerivative (recursiveMemo recursive_frame_normal)
open MatchRelD3MirPartial (recursiveRawMemo)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Measured (Hashes)
open MatchRelG3Wrapped (Exact)
open MatchRelD2MirBackend (derivativeStorage derivative_storage_exact)
open MatchRelD2MirWorker (executeAdvance move_exact)
open MatchRelD2MemoWalk (advance_with_exact)
open MatchRelD3MirAntimirov (walkImage captured captured_walk_exact packRaw captured_raw_exact)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchReport (RawResult)

/-- Reachability indexed by an ordered list of *installed* transitions.
Both cache hits and newly interned keys occur here. A refused key never
appears in this index. -/
inductive Installed (hash : MemoKey → UInt64) (e : Expr) : List Scalar → State Reg → Memo → Prop where
  | start : Installed hash e [] (seed (Reg.fromExpr e)) []
  | step {word s next before after} (cap : Nat) (c : Scalar)
      (prior : Installed hash e word s before)
      (moved : executeAdvance (recursiveMemo hash) derivativeStorage cap
        {s with generated := s.generated + 1} c before = some (some next,after)) :
      Installed hash e (word ++ [c]) next after

variable {hash : MemoKey → UInt64} {e : Expr} {word : List Scalar} {s : State Reg} {memo : Memo}

theorem installed_key (reach : Installed hash e word s memo) :
    let active := word.foldl brzozowski.step (Reg.fromExpr e)
    Good brzozowski s ∧ (recursiveMemo hash).Valid memo ∧ s.generated = word.length ∧
      keyAt s s.current = some active ∧ active.Normal := by
  induction reach with
  | start =>
    refine ⟨start_good _ _, ?_, rfl, rfl, Reg.fromExpr_normal e⟩
    intro row member
    cases member
  | @step prefixWord st next before after cap c prior moved ih =>
    obtain ⟨good,valid,count,known,normal⟩ := ih
    let charged := {st with generated := st.generated + 1}
    have step := move_exact (recursiveMemo hash) derivativeStorage derivative_storage_exact
      cap charged c before known
    have projected := advance_with_exact (recursiveMemo hash) cap charged c before valid
    rw [Option.some.inj (step.symm.trans moved)] at projected
    have applied : advance brzozowski cap charged c = some next := projected.1.symm
    obtain ⟨goodNext,knownNext,_,charge⟩ := (advances brzozowski cap charged _ c good known).2 next applied
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add]
    exact ⟨goodNext, projected.2, charge.trans (congrArg Nat.succ count), knownNext,
      RustResidualFrontier.derive_normal _ _ normal⟩

theorem recursive_frame_reached (reach : Installed hash e word s memo) (c : Scalar) :
    let key := RustResidualFrontier.deriveWord (Reg.fromExpr e) word
    keyAt s s.current = some key ∧
      (recursiveMemo hash).resolve memo key c =
      MatchRelD2MirDerivativeCaptured.captured.run hash (recursiveMemo hash) memo key c := by
  have inv := installed_key reach
  rw [← MatchRelD2Worker.fold_brzozowski]
  exact ⟨inv.2.2.2.1, recursive_frame_normal _ _ _ _ inv.2.2.2.2⟩

def partials (hash : TermKey → UInt64) (samples : Samples) (expr : Expr) (input : String)
    (q : Request) : Option RawResult :=
  let cfg : MatchRelD3MirAntimirov.Config := ⟨q.cap,q.deadline,2^64-1⟩
  (walkImage antimirov (recursiveRawMemo hash) captured cfg samples (sourceWord input)
    (seed (sourceForm expr)) [] 0).toOption.map fun out =>
      packRaw captured input (MatchSource.clock samples out.polls) out.report

theorem partials_exact (hash : TermKey → UInt64) (samples : Samples) (expr : Expr)
    (input : String) (q : Request) (width : (sourceWord input).length < 2^64) :
    let report := run antimirov (MatchSource.limits q.cap q.deadline samples)
      (sourceForm expr) (sourceWord input)
    partials hash samples expr input q =
      some (MatchOrient.residualRaw input (MatchSource.clock samples (MatchSource.residualPolls report)) report) := by
  let cfg : MatchRelD3MirAntimirov.Config := ⟨q.cap,q.deadline,2^64-1⟩
  have valid : (recursiveRawMemo hash).Valid [] := by intro row member; cases member
  have room : (seed (sourceForm expr)).generated + (sourceWord input).length ≤ cfg.wordMax := by
    change 0 + (sourceWord input).length ≤ 2^64-1
    omega
  obtain ⟨memo,ran,_⟩ := captured_walk_exact antimirov (recursiveRawMemo hash) cfg samples
    (sourceWord input) (seed (sourceForm expr)) [] _ (start_good _ _) rfl valid room
  dsimp only [partials]
  change walkImage _ _ _ _ _ _ _ _ 0 = _ at ran
  dsimp only [cfg] at ran
  rewrite [ran]
  exact congrArg some (captured_raw_exact _ _ _)

def methods (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  {MatchRelG3Workers.workers rs samples (recursiveMemo h.derivative) [] h.partials with
    antimirov := partials h.partials samples}

theorem replace_partials (hash : TermKey → UInt64) (rs : Resources) (samples : Samples)
    (w : WorkerCalls Request) (base : Exact rs samples w.invoke) :
    Exact rs samples ({w with antimirov := partials hash samples} : WorkerCalls Request).invoke := by
  intro impl expr g input q wf len cap duration
  cases impl with
  | nfa => exact base .nfa expr g input q wf len cap duration
  | derivative => exact base .derivative expr g input q wf len cap duration
  | antimirov =>
    have size : (sourceWord input).length = input.length := MatchOrient.send_length .forward input
    exact partials_exact hash samples expr input q (size ▸ len)

theorem methods_exact (h : Hashes) (rs : Resources) (samples : Samples) :
    Exact rs samples (methods h rs samples).invoke := by
  have valid : (recursiveMemo h.derivative).Valid [] := by intro row member; cases member
  have base := MatchRelG3Workers.workers_exact rs samples _ _ valid h.partials
  exact replace_partials h.partials rs samples _ base

end RegexRel.MatchRelG3Recursive
