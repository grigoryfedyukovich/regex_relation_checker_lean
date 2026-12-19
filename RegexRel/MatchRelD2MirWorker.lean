module
public import RegexRel.MatchRelD2MemoWalk
public import RegexRel.MatchSource
public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelD2MirWorker
open RustResidualMatch MatchRelD2MemoWalk

structure Site where
  code : MatchReport.Code
  extraction : Nat

structure Plan where
  initialId : Nat
  initialGenerated : Nat
  increment : Nat
  strictTimeout : Bool
  timeoutOnComparison : Bool
  breakOnDead : Bool
  foundOnNullable : Bool
  timeoutSite : Site
  limitSite : Site
  foundSite : Site
  exhaustedSite : Site
  relation : String

def standard : Plan :=
  ⟨0, 0, 1, false, true, true, true, ⟨.timeout, 0⟩, ⟨.limit, 0⟩,
    ⟨.found, 0⟩, ⟨.exhausted, 0⟩, "in_language"⟩

structure StorageCalls (K : Type) where
  get : Nat → Scalar → List Edge → Option Nat
  intern : List K → K → Nat → Option (Nat × List K)
  insert : List Edge → Edge → List Edge

structure StorageExact [DecidableEq K] (ops : StorageCalls K) : Prop where
  get_eq : ∀ i c es, ops.get i c es = lookup i c es
  intern_eq : ∀ states k cap, ops.intern states k cap = intern states k cap
  insert_eq : ∀ es edge, ops.insert es edge = edge :: es

def projectedStorage [DecidableEq K] : StorageCalls K := ⟨lookup, intern, fun es edge => edge :: es⟩

theorem projected_storage_exact [DecidableEq K] : StorageExact (projectedStorage : StorageCalls K) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- A storage fault is distinct from a successfully reported capacity refusal. -/
def executeAdvance {m : Model K} (ops : PrivateMemo m Memo) (store : StorageCalls K)
    (cap : Nat) (s : State K) (c : Scalar) (memo : Memo) : Option (Option (State K) × Memo) :=
  match store.get s.current c s.cache with
  | some id => some (some { s with current := id }, memo)
  | none => do
    let current ← keyAt s s.current
    let (next, memoNext) := ops.resolve memo current c
    let moved := (store.intern s.states next cap).map fun (id, states) =>
      { s with states := states, current := id, cache := store.insert s.cache ⟨s.current, c, id⟩ }
    return (moved, memoNext)

def Plan.timedOut (p : Plan) (deadline elapsedNanos : Nat) : Bool :=
  let reached := if p.strictTimeout then decide (deadline * 1000000 < elapsedNanos)
    else decide (deadline * 1000000 ≤ elapsedNanos)
  reached == p.timeoutOnComparison

structure Trace (K Memo : Type) where
  report : Report K
  memo : Memo
  polls : Nat

def Plan.finish (p : Plan) (m : Model K) (s : State K) (memo : Memo) (polls : Nat) : Option (Trace K Memo) := do
  let current ← keyAt s s.current
  return ⟨⟨.decided (m.accept current == p.foundOnNullable), s⟩, memo, polls⟩

/-- Each live scalar polls, charges, moves, and only then tests the installed ID. -/
def Plan.walk {m : Model K} (p : Plan) (ops : PrivateMemo m Memo) (store : StorageCalls K)
    (cap deadline : Nat) (nanos : Nat → Nat) :
    List Scalar → State K → Memo → Nat → Option (Trace K Memo)
  | [], s, memo, polls => p.finish m s memo polls
  | c :: cs, s, memo, polls =>
    if p.timedOut deadline (nanos polls) then some ⟨⟨.timeout, s⟩, memo, polls + 1⟩
    else if s.generated + p.increment < 2^64 then do
      let charged := { s with generated := s.generated + p.increment }
      let (moved, memoNext) ← executeAdvance ops store cap charged c memo
      match moved with
      | none => return ⟨⟨.stateLimit, charged⟩, memoNext, polls + 1⟩
      | some next =>
        let current ← keyAt next next.current
        if m.dead current == p.breakOnDead then p.finish m next memoNext (polls + 1)
        else p.walk ops store cap deadline nanos cs next memoNext (polls + 1)
    else none

def Plan.site (p : Plan) : Stop → Site
  | .timeout => p.timeoutSite
  | .stateLimit => p.limitSite
  | .decided true => p.foundSite
  | .decided false | .invalidStorage => p.exhaustedSite

def Plan.raw (p : Plan) (subject : String) (nanos : Nat → Nat) (t : Trace K Memo) : MatchReport.RawResult :=
  let site := p.site t.report.stop
  let found := t.report.stop = .decided true
  ⟨site.code, if found then some subject else none, if found then some p.relation else none,
    t.report.after.states.length, t.report.after.generated, nanos t.polls / 1000000, site.extraction⟩

def Plan.execute {m : Model K} (p : Plan) (ops : PrivateMemo m Memo) (store : StorageCalls K)
    (cap deadline : Nat) (nanos : Nat → Nat) (subject : String) (start : K) (emptyMemo : Memo) :
    Option (Trace K Memo) :=
  p.walk ops store cap deadline nanos (RustPublicParsedMatch.sourceWord subject)
    ⟨[start], p.initialId, [], p.initialGenerated⟩ emptyMemo 0

/-- Exact data routing in the decoded two-block trait method. -/
def facade (worker : RustAstAdapter.Expr → String → Cfg → Option MatchReport.RawResult)
    (_nfa : RustNfaArena.Nfa) (expr : RustAstAdapter.Expr) (subject : String) (config : Cfg) :
    Option MatchReport.RawResult := worker expr subject config

theorem facade_exact (worker : RustAstAdapter.Expr → String → Cfg → Option MatchReport.RawResult)
    (nfa : RustNfaArena.Nfa) (expr : RustAstAdapter.Expr) (subject : String) (config : Cfg) :
    facade worker nfa expr subject config = worker expr subject config := rfl

theorem move_exact [DecidableEq K] {m : Model K} (ops : PrivateMemo m Memo)
    (store : StorageCalls K) (exactStore : StorageExact store) (cap : Nat)
    (s : State K) (c : Scalar) (memo : Memo) {key : K} (valid : keyAt s s.current = some key) :
    executeAdvance ops store cap s c memo = some (advanceWith ops cap s c memo) := by
  rw [executeAdvance, advanceWith, exactStore.get_eq]
  cases lookup s.current c s.cache
  · simp [valid, exactStore.intern_eq, exactStore.insert_eq]
  · rfl

theorem standard_poll (deadline elapsedNanos : Nat) :
    standard.timedOut deadline elapsedNanos = true ↔ deadline ≤ elapsedNanos / 1000000 := by
  simp [Plan.timedOut, standard]
  omega

theorem standard_finish {m : Model K} (s : State K) (memo : Memo) {key : K}
    (known : keyAt s s.current = some key) :
    standard.finish m s memo s.generated = some ⟨finish m s, memo, s.generated⟩ := by
  simp [Plan.finish, finish, known, standard]


end RegexRel.MatchRelD2MirWorker
