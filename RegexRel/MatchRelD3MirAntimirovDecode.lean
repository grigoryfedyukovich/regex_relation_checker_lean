module

public import RegexRel.MatchRelD3MemoWalk
public import RegexRel.MatchRelD4Terminal
public import RegexRel.MatchRelD1MirInternRefinement

@[expose] public section
namespace RegexRel.MatchRelD3MirAntimirov

open MatchReport (Code RawResult)
open MatchSource (Samples clock nanos asNanos)
open RustResidualMatch
open MatchRelD2MemoWalk (PrivateMemo)
open RustPublicParsedMatch (sourceWord)

structure Image where
  initialId : Nat
  initialGenerated : Nat
  increment : Nat
  inclusive : Bool
  timeoutWhen : Bool
  deadWhen : Bool
  nullableWhen : Bool
  timeoutCode : Code
  refusalCode : Code
  foundCode : Code
  exhaustedCode : Code
  timeoutExtract : Nat
  refusalExtract : Nat
  foundExtract : Nat
  exhaustedExtract : Nat
  relation : String

structure Config where
  cap : Nat
  deadline : Nat
  wordMax : Nat

inductive Fault where
  | arithmeticOverflow
  | absentState
  deriving DecidableEq, Repr

structure Result (K Memo : Type) where
  report : Report K
  memo : Memo
  polls : Nat

def pollExpired (image : Image) (samples : Samples) (deadline cursor : Nat) : Bool :=
  let read := nanos samples cursor
  let cutoff := asNanos deadline
  let compared := if image.inclusive then decide (cutoff ≤ read) else decide (cutoff < read)
  compared == image.timeoutWhen

/-- The integer transition table is read first. On a miss, read the
current form, compute the candidate with the private cache, then intern.
Only successful interning writes the transition table. -/
def attempt {K Memo : Type} [DecidableEq K] {m : Model K} (ops : PrivateMemo m Memo)
    (cap : Nat) (state : State K) (c : Scalar) (memo : Memo) :
    Except Fault (Option (State K) × Memo) :=
  match lookup state.current c state.cache with
  | some id => .ok (some {state with current := id},memo)
  | none =>
    match keyAt state state.current with
    | none => .error .absentState
    | some current =>
      let (candidate,memo') := ops.resolve memo current c
      match MatchRelD1MirIntern.runInterner MatchRelD1MirInternCaptured.antimirov
          state.states candidate cap with
      | none => .ok (none,memo')
      | some (id,states) =>
        .ok (some {state with states, current := id, cache := ⟨state.current,c,id⟩ :: state.cache},memo')

theorem attempt_hit_skips_private_cache {K Memo : Type} [DecidableEq K] {m : Model K}
    (ops : PrivateMemo m Memo) (cap : Nat) (state : State K) (memo : Memo) (c : Scalar) (id : Nat)
    (hit : lookup state.current c state.cache = some id) :
    attempt ops cap state c memo = .ok (some {state with current := id},memo) := by
  simp only [attempt,hit]

def done {K Memo : Type} (m : Model K) (image : Image) (state : State K)
    (memo : Memo) (polls : Nat) : Except Fault (Result K Memo) :=
  match keyAt state state.current with
  | none => .error .absentState
  | some key => .ok ⟨⟨.decided (m.accept key == image.nullableWhen),state⟩,memo,polls⟩

/-- Interpret the checked loop on Unicode scalars. Poll reads and the
machine counter are independent, and the checked increment can abort. -/
def walkImage {K Memo : Type} [DecidableEq K] (m : Model K) (ops : PrivateMemo m Memo)
    (image : Image) (cfg : Config) (samples : Samples) :
    List Scalar → State K → Memo → Nat → Except Fault (Result K Memo)
  | [], state, memo, polls => done m image state memo polls
  | c :: cs, state, memo, polls =>
    if pollExpired image samples cfg.deadline polls then
      .ok ⟨⟨.timeout,state⟩,memo,polls + 1⟩
    else
      let nextCount := state.generated + image.increment
      if nextCount ≤ cfg.wordMax then do
        let charged := {state with generated := nextCount}
        let (stepped,memo') ← attempt ops cfg.cap charged c memo
        match stepped with
        | none => return ⟨⟨.stateLimit,charged⟩,memo',polls + 1⟩
        | some next =>
          match keyAt next next.current with
          | none => .error .absentState
          | some key =>
            if m.dead key == image.deadWhen then done m image next memo' (polls + 1)
            else walkImage m ops image cfg samples cs next memo' (polls + 1)
      else .error .arithmeticOverflow

def packRaw {K : Type} (image : Image) (input : String) (ms : Nat) (r : Report K) : RawResult :=
  let visited := r.after.states.length
  let generated := r.after.generated
  match r.stop with
  | .timeout => ⟨image.timeoutCode,none,none,visited,generated,ms,image.timeoutExtract⟩
  | .stateLimit => ⟨image.refusalCode,none,none,visited,generated,ms,image.refusalExtract⟩
  | .decided true =>
    ⟨image.foundCode,some input,some image.relation,visited,generated,ms,image.foundExtract⟩
  | .decided false => ⟨image.exhaustedCode,none,none,visited,generated,ms,image.exhaustedExtract⟩
  | .invalidStorage => ⟨.unsupported,none,none,visited,generated,ms,0⟩

open RustAntimirovSearch (NormalForm sourceForm)
open MatchRelD3MemoWalk (TermKey FormMemo antimirovMemo)

def runWorker (image : Image) (hash : TermKey → UInt64) (expr : RustAstAdapter.Expr)
    (input : String) (cfg : Config) (samples : Samples) :
    Except Fault (Result NormalForm FormMemo) :=
  let state := seed (sourceForm expr)
  walkImage antimirov (antimirovMemo hash) image cfg samples (sourceWord input)
    {state with current := image.initialId, generated := image.initialGenerated} [] 0

def worker (image : Image) (hash : TermKey → UInt64) (expr : RustAstAdapter.Expr)
    (input : String) (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  (runWorker image hash expr input cfg samples).map fun out =>
    packRaw image input (clock samples out.polls) out.report

/-- The checked two-block facade forwards only the AST, original input
and configuration. It never projects the supplied NFA. -/
def matchInput (image : Image) (hash : TermKey → UInt64) (_backend : Unit)
    (expr : RustAstAdapter.Expr) (_g : RustNfaArena.Nfa) (input : String)
    (cfg : Config) (samples : Samples) : Except Fault RawResult :=
  worker image hash expr input cfg samples

theorem facade_argument_frame (image : Image) (hash : TermKey → UInt64) (expr : RustAstAdapter.Expr)
    (left right : RustNfaArena.Nfa) (input : String) (cfg : Config) (samples : Samples) :
    matchInput image hash () expr left input cfg samples =
      matchInput image hash () expr right input cfg samples := rfl

end RegexRel.MatchRelD3MirAntimirov
