module
public import RegexRel.SourceMatch.BrzoRun
public import RegexRel.MatchRelD2MirDerivativeBudget

/-!
# A byte-cursor machine for derivative.rs

This machine fetches the next scalar before consulting the clock, uses the
captured recursive derivative frame on misses and charges even a refused
transition. Fuel measures calls to the iterator, including its final None.
The simulation uses only installed prefixes. A failed intern or a dead state
leaves no obligation to decode the suffix.
-/
@[expose] public section
namespace RegexRel.SourceMatch.Brzo
open MatchRelG3Measured (Hashes)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (brzozowski seed State keyAt)
open MatchSource (Samples nanos)
open MatchCLI (Request)
open MatchRelD2Steps (Memo)
open MatchRelD2MirWorker (executeAdvance standard)
open MatchRelD2MirCaptured (captured captured_exact_operands)
open MatchRelD2MirBackend (derivativeStorage)
open MatchRelD2MirDerivative (recursiveMemo recursive_frame_normal)
open MatchRelD2MirRegLeaves (capturedNullable captured_nullable_exact)
open MatchRelG3Recursive (Installed installed_key)
open RustParserStream (currentOffset)

structure Platform (samples : Samples) (s : String) (q : Request) : Prop where
  width : (sourceWord s).length < 2^64
  deadline : q.deadline < 2^64
  reads : ∀ i ≤ (sourceWord s).length, nanos samples i < 2^64 * 1000000000

def increment (n : Nat) : Option Nat :=
  if n+1 < 2^64 then some ((UInt64.ofNat n) + 1).toNat else none

theorem increment_exact {n : Nat} (small : n+1 < 2^64) :
    increment n = some (n+1) := by
  have ok : n < 2^64 := by omega
  rw [increment, ite_eq_left small, UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' ok]
  exact congrArg some (Nat.mod_eq_of_lt small)

def advance (h : Hashes) (cap : Nat) (st : State Reg) (ch : Scalar) (memo : Memo) :
    Option (Option (State Reg) × Memo) :=
  match derivativeStorage.get st.current ch st.cache with
  | some id => some (some { st with current := id }, memo)
  | none => do
    let current ← keyAt st st.current
    let (next, memoNext) :=
      MatchRelD2MirDerivativeCaptured.captured.run h.derivative
        (recursiveMemo h.derivative) memo current ch
    let moved := (derivativeStorage.intern st.states next cap).map fun (id, states) =>
      { st with states, current := id, cache := derivativeStorage.insert st.cache ⟨st.current,ch,id⟩ }
    return (moved, memoNext)

theorem advance_exact {h : Hashes} {e : Expr} {pre : List Scalar} {st : State Reg}
    {memo : Memo} (reach : Installed h.derivative e pre st memo) (cap : Nat) (ch : Scalar) :
    let charged := { st with generated := st.generated + 1 }
    advance h cap charged ch memo =
      executeAdvance (recursiveMemo h.derivative) derivativeStorage cap charged ch memo := by
  obtain ⟨_,_,_,key,normal⟩ := installed_key reach
  let charged := { st with generated := st.generated + 1 }
  unfold keyAt at key
  dsimp only
  rw [advance, executeAdvance]
  cases derivativeStorage.get charged.current ch charged.cache with
  | some id => rfl
  | none =>
    simp only [keyAt, key, Option.bind_eq_bind, Option.bind_some, recursive_frame_normal h.derivative memo _ ch normal]

/-- An actual miss starting at any installed state uses normalized recursive
children. The bound includes entries created by the final refused transition. -/
theorem frame_budget {h : Hashes} {e : Expr} {pre : List Scalar} {st : State Reg}
    {memo : Memo} (reach : Installed h.derivative e pre st memo) (ch : Scalar) :
    let key := pre.foldl brzozowski.step (Reg.fromExpr e)
    let frame := MatchRelD2MirDerivativeCaptured.captured.run h.derivative
      (recursiveMemo h.derivative) memo key ch
    keyAt st st.current = some key ∧
    frame = (MatchRelD2MirDerivative.recursiveMemoWithConstructs h.derivative).resolve memo key ch ∧
    frame.2.length ≤ memo.length + sizeOf key := by
  obtain ⟨_,_,_,atId,normal⟩ := installed_key reach
  dsimp only
  rw [← recursive_frame_normal _ _ _ _ normal,
    MatchRelD2MirDerivative.recursive_resolution_with_constructs_exact]
  exact ⟨atId,rfl,MatchRelD1MirCallKeyBudget.recursive_derivative_budget _ _ normal _ _⟩

def finish (st : State Reg) (memo : Memo) (polls : Nat) : Option Record := do
  let key ← keyAt st st.current
  return ⟨⟨.decided (capturedNullable key), st⟩, memo, polls⟩

theorem finish_exact (st : State Reg) (memo : Memo) (polls : Nat) :
    finish st memo polls = standard.finish brzozowski st memo polls := by
  simp only [finish, MatchRelD2MirWorker.Plan.finish, captured_nullable_exact,
    MatchRelD2MirWorker.standard, beq_true]
  rfl

abbrev Step := Nat → State Reg → Scalar → Memo → Option (Option (State Reg) × Memo)

def drive (step : Step) (samples : Samples) (bytes : ByteArray) (q : Request) :
    Nat → Nat → State Reg → Memo → Nat → Option Record
  | 0, _, _, _, _ => none
  | fuel+1, offset, st, memo, i => do
    let some (ch, offset') ← Subject.read bytes offset | finish st memo i
    if Clock.late (nanos samples i) q.deadline then
      return ⟨⟨.timeout, st⟩, memo, i+1⟩
    let count ← increment st.generated
    let charged := { st with generated := count }
    let (moved, memo') ← step q.cap charged ch memo
    match moved with
    | none => return ⟨⟨.stateLimit, charged⟩, memo', i+1⟩
    | some next =>
      let key ← keyAt next next.current
      if key = .null then finish next memo' (i+1)
      else drive step samples bytes q fuel offset' next memo' (i+1)

theorem late_exact {ns d : Nat} (bound : ns < 2^64 * 1000000000) (width : d < 2^64) :
    Clock.late ns d = standard.timedOut d ns := by
  have same := (Clock.late_exact bound width).2
  change Clock.late ns d = false ↔ ns < d * 1000000 at same
  simp only [MatchRelD2MirWorker.Plan.timedOut, standard, Bool.false_eq_true,
    ite_false, beq_true]
  cases t : Clock.late ns d <;> simp [t] at same ⊢ <;> omega

theorem next_empty (step : Step) (h : Hashes) (samples : Samples) (s : String) (q : Request)
    {st : State Reg} {memo : Memo} {i : Nat}
    (rest : (sourceWord s).drop i = []) :
    drive step samples s.toByteArray q 1 (currentOffset s i) st memo i =
      standard.walk (recursiveMemo h.derivative) derivativeStorage
        q.cap q.deadline (nanos samples) [] st memo i := by
  rw [drive, Subject.read_nil rest, MatchRelD2MirWorker.Plan.walk]
  exact finish_exact st memo i

private theorem move_congr {α β : Type} {x : Option α} {f g : α → Option β}
    (eq : ∀ a, x = some a → f a = g a) : x.bind f = x.bind g := by
  cases x with
  | none => rfl
  | some a => exact eq a rfl

theorem next_scalar (step : Step) (ops : MatchRelD2MemoWalk.PrivateMemo brzozowski Memo)
    (samples : Samples) (s : String) (q : Request)
    (ch : Scalar) (tail : List Scalar)
    {st : State Reg} {memo : Memo} {i : Nat}
    (rest : (sourceWord s).drop i = ch :: tail)
    (late : Clock.late (nanos samples i) q.deadline = standard.timedOut q.deadline (nanos samples i))
    (small : st.generated + 1 < 2^64)
    (move_ok : step q.cap {st with generated := st.generated + 1} ch memo =
        executeAdvance ops derivativeStorage q.cap {st with generated := st.generated + 1} ch memo)
    (cont : ∀ {next after}, executeAdvance ops derivativeStorage q.cap
        {st with generated := st.generated + 1} ch memo = some (some next,after) →
      drive step samples s.toByteArray q (tail.length+1) (currentOffset s (i+1)) next after (i+1) =
      standard.walk ops derivativeStorage q.cap q.deadline (nanos samples) tail next after (i+1)) :
    drive step samples s.toByteArray q ((ch :: tail).length+1) (currentOffset s i) st memo i =
      standard.walk ops derivativeStorage q.cap q.deadline (nanos samples) (ch :: tail) st memo i := by
  rw [drive, Subject.read_cons rest, MatchRelD2MirWorker.Plan.walk]
  have checked : st.generated + standard.increment < 2^64 := small
  rw [ite_eq_left checked, Option.bind_eq_bind, Option.bind_some]
  dsimp only
  rw [late]
  split
  · rfl
  rw [increment_exact small, Option.bind_eq_bind, Option.bind_some, move_ok]
  simp only [Option.bind_eq_bind]
  rw [show standard.increment = 1 from rfl]
  apply move_congr
  rintro ⟨_|next,after⟩ move
  · rfl
  · have recur := cont move
    simp only [finish_exact, List.length_cons, recur,
      show standard.breakOnDead = true from rfl,
      show brzozowski.dead = fun r => decide (r = .null) from rfl, beq_true, decide_eq_true_eq]

theorem drive_exact (h : Hashes) (samples : Samples) (s : String) (q : Request)
    (env : Platform samples s q) (e : Expr) (tail : List Scalar)
    {pre : List Scalar} {st : State Reg} {memo : Memo} {i : Nat}
    (rest : (sourceWord s).drop i = tail)
    (reach : Installed h.derivative e pre st memo) (index : i = pre.length) :
    drive (advance h) samples s.toByteArray q (tail.length+1) (currentOffset s i) st memo i =
      standard.walk (recursiveMemo h.derivative) derivativeStorage
        q.cap q.deadline (nanos samples) tail st memo i := by
  induction tail generalizing i pre st memo with
  | nil => exact next_empty _ _ _ _ _ rest
  | cons ch tail ih =>
    have len := congrArg List.length rest
    simp only [List.length_drop,List.length_cons] at len
    have room : i < (sourceWord s).length := by omega
    have small : st.generated + 1 < 2^64 := by
      rw [(installed_key reach).2.2.1, ← index]
      exact Nat.lt_of_le_of_lt room env.width
    refine next_scalar (advance h) (recursiveMemo h.derivative) samples s q ch tail rest
      (late_exact (env.reads i room.le) env.deadline) small (advance_exact reach q.cap ch) ?_
    intro next after move
    have live := Installed.step q.cap ch reach move
    have suffix : (sourceWord s).drop (i+1) = tail := by
      rw [← List.drop_drop,rest]; rfl
    exact ih suffix live (by simp [index])

end RegexRel.SourceMatch.Brzo
