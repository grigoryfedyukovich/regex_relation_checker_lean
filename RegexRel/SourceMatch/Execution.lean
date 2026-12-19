module

public import RegexRel.MatchRelA1MirRefine

@[expose] public section
namespace RegexRel.SourceMatch.Execution

open MatchRelA1Image MatchRelA1Execute MatchRelA1MirDecode MatchRelA1MirCaptured

/-!
Basic-block machine for the selected method and its single predicate. References
carry the immutable contents of their designated place. Pointer validity and
machine representability are separate obligations of the storage relation.
The trace describes the caller. The slice service may query its pure predicate
in any order permitted by its contract.
-/

inductive Origin where
  | receiver | vector | slice | castLocal | element | environment

/-- Distinguish vector and slice references even when their contents coincide.
The copy of the closure's reference points back to caller local 3. -/
structure Ref (origin : Origin) (α : Type) where
  read : α

abbrev Receiver := Ref .receiver (List Interval)
abbrev VectorBorrow := Ref .vector (List Interval)
abbrev SliceBorrow := Ref .slice (List Interval)
abbrev ValueBorrow := Ref .castLocal Nat
abbrev ElementBorrow := Ref .element Interval

structure Predicate where
  value : ValueBorrow

abbrev EnvBorrow := Ref .environment Predicate

def projectVector (l1 : Receiver) : VectorBorrow := ⟨l1.read⟩

def derefVector (l6 : VectorBorrow) : SliceBorrow := ⟨l6.read⟩

def indexVector (l12 : VectorBorrow) (l13 : Nat) : Option ElementBorrow :=
  l12.read[l13]?.map fun edge => ⟨edge⟩

/-- The closure's only block. Its local numbers are disjoint from the caller's.
The no-retag copy preserves the reference stored in environment field zero. -/
def invoke (p : Lookup) (l1 : EnvBorrow) (l2 : ElementBorrow) : Bool :=
  let l3 := Field.read p.predicateField l2.read
  let l5 := l1.read.value
  let l4 := l5.read
  let l0 := p.predicateCompare.test l3 l4
  l0

def bindPredicate (l3 : Nat) : Predicate :=
  let l8 : ValueBorrow := ⟨l3⟩
  let l7 : Predicate := ⟨l8⟩
  l7

theorem no_retag_preserves (v : Nat) : (bindPredicate v).value.read = v := rfl

theorem closure_reads_original (p : Lookup) (v : Nat) (edge : Interval) :
    invoke p ⟨bindPredicate v⟩ ⟨edge⟩ =
      p.predicateCompare.test (Field.read p.predicateField edge) v := rfl

theorem closure_captured (ch : Scalar) (edge : Interval) :
    invoke captured ⟨bindPredicate ch.val.toUInt32.toNat⟩ ⟨edge⟩ =
      decide (edge.lo ≤ ch.val) := by
  rw [MatchRelA2Lookup.scalar_cast_exact]
  rfl

/-- Mathematical result of partition_point on a partitioned slice. -/
def partition (p : Lookup) (l5 : SliceBorrow) (l7 : Predicate) : Nat :=
  (l5.read.takeWhile fun edge => invoke p ⟨l7⟩ ⟨edge⟩).length

theorem partition_cast (p : Lookup) (xs : List Interval) (ch : Scalar) :
    partition p (derefVector (projectVector ⟨xs⟩)) (bindPredicate ch.val.toUInt32.toNat) =
      p.cut xs ch := by
  rw [MatchRelA2Lookup.scalar_cast_exact]
  rfl

theorem partition_precondition (xs : RustAstAdapter.CheckedSet) (ch : Scalar)
    (i : Nat) (hi : i < xs.val.length) :
    invoke captured ⟨bindPredicate ch.val.toUInt32.toNat⟩ ⟨xs.val[i]⟩ =
      decide (i < partition captured ⟨xs.val⟩ (bindPredicate ch.val.toUInt32.toNat)) := by
  have h := MatchRelA1MirRefine.captured_predicate_partitioned xs ch i hi
  rw [closure_captured, MatchRelA2Lookup.scalar_cast_exact]
  change decide (xs.val[i].lo ≤ ch.val) = decide (i < captured.cut xs.val ch)
  simpa [List.getD, List.getElem?_eq_getElem hi] using h

/-- On word operands this computes both components of SubWithOverflow. On the
failing branch the assertion consumes the flag and the difference is dead. -/
def subWithOverflow (n k : Nat) : Nat × Bool :=
  (if k ≤ n then n - k else 2^64 + n - k, decide (n < k))

theorem word_subtraction (n k : Nat) (hn : n < 2^64) (hk : k < 2^64) :
    subWithOverflow n k = ((n.toUInt64 - k.toUInt64).toNat, decide (n < k)) := by
  have n' : n.toUInt64.toNat = n := Nat.mod_eq_of_lt hn
  have k' : k.toUInt64.toNat = k := Nat.mod_eq_of_lt hk
  rw [UInt64.toNat_sub, n', k', subWithOverflow]
  apply congrArg (fun d : Nat => (d, decide (n < k)))
  by_cases h : k ≤ n
  · rw [ite_eq_left h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
    omega

theorem subtraction_ok {n k : Nat} (h : k ≤ n) :
    subWithOverflow n k = (n - k, false) := by
  simp [subWithOverflow, h, Nat.not_lt.mpr h]

theorem subtraction_traps {n k : Nat} (h : n < k) :
    subWithOverflow n k = (2^64 + n - k, true) := by
  simp [subWithOverflow, h, Nat.not_le.mpr h]

/-- Live-in locals for each original block. Values consumed by moves are absent
at the successor, including the overflow flag consumed before bb5. -/
inductive State where
  | bb0 (l1 : Receiver) (l2 : Scalar)
  | bb1 (l1 : Receiver) (l3 : Nat) (l5 : SliceBorrow)
  | bb2 (l1 : Receiver) (l3 l4 : Nat)
  | bb3 (l1 : Receiver) (l3 l4 : Nat)
  | bb4
  | bb5 (l3 : Nat) (l12 : VectorBorrow) (l14_0 : Nat)
  | bb6 (l3 : Nat) (l11 : ElementBorrow)
  | bb7 (l0 : Bool)

/-- One event per executed basic block. Overflow and bounds failures are
observable separately even though both lower to a trap. -/
inductive Event where
  | deref (castValue : Nat)
  | partitionPoint (capture insertion : Nat)
  | switchInt (test subtracts : Bool)
  | assertion (difference : Nat) (overflow : Bool)
  | constant (result : Bool)
  | index (slot : Nat) (success : Bool)
  | endpoint (field : Nat) (result : Bool)
  | ret (result : Bool)
  deriving DecidableEq, Repr

inductive Transfer where
  | next (s : State)
  | finish (result : Outcome)

def step (p : Lookup) : State → Event × Transfer
  | .bb0 l1 l2 =>
    let l3 := l2.val.toUInt32.toNat
    let l6 := projectVector l1
    let l5 := derefVector l6
    (.deref l3, .next (.bb1 l1 l3 l5))
  | .bb1 l1 l3 l5 =>
    let l7 := bindPredicate l3
    let l4 := partition p l5 l7
    (.partitionPoint l7.value.read l4, .next (.bb2 l1 l3 l4))
  | .bb2 l1 l3 l4 =>
    let l9 := p.guardCompare.test l4 p.threshold
    let branch := if l9 then p.onTrueSubtracts else !p.onTrueSubtracts
    (.switchInt l9 branch, .next (if branch then .bb3 l1 l3 l4 else .bb4))
  | .bb3 l1 l3 l4 =>
    let l12 := projectVector l1
    let l14 := subWithOverflow l4 p.offset
    (.assertion l14.1 l14.2,
      if l14.2 then .finish (.error .trap) else .next (.bb5 l3 l12 l14.1))
  | .bb4 =>
    let l0 := p.shortResult
    (.constant l0, .next (.bb7 l0))
  | .bb5 l3 l12 l14_0 =>
    let l13 := l14_0
    match indexVector l12 l13 with
    | none => (.index l13 false, .finish (.error .trap))
    | some l11 => (.index l13 true, .next (.bb6 l3 l11))
  | .bb6 l3 l11 =>
    let l10 := Field.read p.endpointField l11.read
    let l0 := p.endpointCompare.test l10 l3
    (.endpoint l10 l0, .next (.bb7 l0))
  | .bb7 l0 => (.ret l0, .finish (.ok l0))

abbrev Result := List Event × Outcome

def emit (e : Event) (r : Result) : Result := (e :: r.1, r.2)

def executeBody (p : Lookup) : Nat → State → Result
  | 0, _ => ([], .error .fuel)
  | fuel + 1, s =>
    let (e, t) := step p s
    match t with
    | .next next => emit e (executeBody p fuel next)
    | .finish out => ([e], out)

def result (fuel : Nat) (p : Lookup) (xs : List Interval) (ch : Scalar) : Result :=
  executeBody p fuel (.bb0 ⟨xs⟩ ch)

def runBody (p : Lookup) (xs : List Interval) (ch : Scalar) : Outcome :=
  (result 7 p xs ch).2

def runTrace (p : Lookup) (xs : List Interval) (ch : Scalar) : List Event :=
  (result 7 p xs ch).1

theorem borrow_after_cast (p : Lookup) (xs : List Interval) (ch : Scalar) :
    step p (.bb0 ⟨xs⟩ ch) = (.deref ch.val, .next (.bb1 ⟨xs⟩ ch.val ⟨xs⟩)) := by
  simp only [step, MatchRelA2Lookup.scalar_cast_exact]
  rfl

theorem bb1_reads_cast (p : Lookup) (xs : List Interval) (ch : Scalar) :
    step p (.bb1 ⟨xs⟩ ch.val ⟨xs⟩) =
      (.partitionPoint ch.val (p.cut xs ch), .next (.bb2 ⟨xs⟩ ch.val (p.cut xs ch))) := rfl

theorem bb2_dispatch (p : Lookup) (xs : List Interval) (v n : Nat) :
    step p (.bb2 ⟨xs⟩ v n) =
      (.switchInt (p.guardCompare.test n p.threshold) (p.subtracts n),
       .next (if p.subtracts n then .bb3 ⟨xs⟩ v n else .bb4)) := rfl

theorem bb3_abort (p : Lookup) (xs : List Interval) (v n : Nat) (h : n < p.offset) :
    step p (.bb3 ⟨xs⟩ v n) =
      (.assertion (2^64 + n - p.offset) true, .finish (.error .trap)) := by
  simp [step, subtraction_traps h]

theorem bb3_success (p : Lookup) (xs : List Interval) (v n : Nat) (h : p.offset ≤ n) :
    step p (.bb3 ⟨xs⟩ v n) =
      (.assertion (n - p.offset) false, .next (.bb5 v ⟨xs⟩ (n - p.offset))) := by
  simp [step, subtraction_ok h, projectVector]

theorem bb5_abort (p : Lookup) (xs : List Interval) (v k : Nat) (h : xs[k]? = none) :
    step p (.bb5 v ⟨xs⟩ k) = (.index k false, .finish (.error .trap)) := by
  simp [step, indexVector, h]

theorem bb5_success (p : Lookup) (xs : List Interval) (v k : Nat)
    (edge : Interval) (h : xs[k]? = some edge) :
    step p (.bb5 v ⟨xs⟩ k) = (.index k true, .next (.bb6 v ⟨edge⟩)) := by
  simp [step, indexVector, h]

/-- The two successful paths converge at the same return block. -/
theorem return_join (p : Lookup) (fuel : Nat) (b : Bool) :
    executeBody p (fuel + 1) (.bb7 b) = ([.ret b], .ok b) := rfl

theorem short_join (p : Lookup) (fuel : Nat) :
    executeBody p (fuel + 2) .bb4 =
      ([.constant p.shortResult, .ret p.shortResult], .ok p.shortResult) := rfl

def comparison (p : Lookup) (v : Nat) (edge : Interval) : Bool :=
  p.endpointCompare.test (Field.read p.endpointField edge) v

theorem endpoint_join (p : Lookup) (fuel : Nat) (v : Nat) (edge : Interval) :
    executeBody p (fuel + 2) (.bb6 v ⟨edge⟩) =
      ([.endpoint (Field.read p.endpointField edge) (comparison p v edge),
        .ret (comparison p v edge)], .ok (comparison p v edge)) := rfl

theorem continue_from {p : Lookup} {s next : State} {e : Event} (fuel : Nat)
    (h : step p s = (e, .next next)) :
    executeBody p (fuel + 1) s = emit e (executeBody p fuel next) := by
  rw [executeBody, h]

theorem finish_from {p : Lookup} {s : State} {e : Event} {out : Outcome} (fuel : Nat)
    (h : step p s = (e, .finish out)) :
    executeBody p (fuel + 1) s = ([e], out) := by
  rw [executeBody, h]

def prologue (p : Lookup) (xs : List Interval) (ch : Scalar) : List Event :=
  let n := p.cut xs ch
  [.deref ch.val, .partitionPoint ch.val n,
   .switchInt (p.guardCompare.test n p.threshold) (p.subtracts n)]

def prepend (events : List Event) (r : Result) : Result := (events ++ r.1, r.2)

theorem to_branch (p : Lookup) (xs : List Interval) (ch : Scalar) (fuel : Nat) :
    result (fuel + 3) p xs ch =
      prepend (prologue p xs ch) (executeBody p fuel
        (if p.subtracts (p.cut xs ch) then .bb3 ⟨xs⟩ ch.val (p.cut xs ch) else .bb4)) := by
  unfold result
  rw [continue_from (fuel + 2) (borrow_after_cast p xs ch),
      continue_from (fuel + 1) (bb1_reads_cast p xs ch),
      continue_from fuel (bb2_dispatch p xs ch.val (p.cut xs ch))]
  rfl

theorem short_path (p : Lookup) (xs : List Interval) (ch : Scalar) (fuel : Nat)
    (route : p.subtracts (p.cut xs ch) = false) :
    result (fuel + 5) p xs ch =
      (prologue p xs ch ++ [.constant p.shortResult, .ret p.shortResult], .ok p.shortResult) := by
  rw [to_branch p xs ch (fuel + 2), route, ite_eq_right (by decide), short_join]
  rfl

theorem overflow_path (p : Lookup) (xs : List Interval) (ch : Scalar) (fuel : Nat)
    (route : p.subtracts (p.cut xs ch) = true) (under : p.cut xs ch < p.offset) :
    result (fuel + 4) p xs ch =
      (prologue p xs ch ++ [.assertion (2^64 + p.cut xs ch - p.offset) true], .error .trap) := by
  rw [to_branch p xs ch (fuel + 1), route, ite_eq_left rfl,
      finish_from fuel (bb3_abort p xs ch.val _ under)]
  rfl

theorem bounds_path (p : Lookup) (xs : List Interval) (ch : Scalar) (fuel : Nat)
    (route : p.subtracts (p.cut xs ch) = true) (safe : p.offset ≤ p.cut xs ch)
    (miss : xs[p.cut xs ch - p.offset]? = none) :
    result (fuel + 5) p xs ch =
      (prologue p xs ch ++ [.assertion (p.cut xs ch - p.offset) false,
        .index (p.cut xs ch - p.offset) false], .error .trap) := by
  rw [to_branch p xs ch (fuel + 2), route, ite_eq_left rfl,
      continue_from (fuel + 1) (bb3_success p xs ch.val _ safe),
      finish_from fuel (bb5_abort p xs ch.val _ miss)]
  rfl

theorem read_path (p : Lookup) (xs : List Interval) (ch : Scalar) (fuel : Nat)
    (route : p.subtracts (p.cut xs ch) = true) (safe : p.offset ≤ p.cut xs ch)
    (edge : Interval) (found : xs[p.cut xs ch - p.offset]? = some edge) :
    result (fuel + 7) p xs ch =
      (prologue p xs ch ++ [.assertion (p.cut xs ch - p.offset) false,
        .index (p.cut xs ch - p.offset) true,
        .endpoint (Field.read p.endpointField edge) (comparison p ch.val edge),
        .ret (comparison p ch.val edge)], .ok (comparison p ch.val edge)) := by
  rw [to_branch p xs ch (fuel + 4), route, ite_eq_left rfl,
      continue_from (fuel + 3) (bb3_success p xs ch.val _ safe),
      continue_from (fuel + 2) (bb5_success p xs ch.val _ edge found),
      endpoint_join]
  rfl

theorem fuel_stable (p : Lookup) (xs : List Interval) (ch : Scalar) (fuel : Nat) :
    result (fuel + 7) p xs ch = result 7 p xs ch := by
  cases route : p.subtracts (p.cut xs ch) with
  | false => exact (short_path p xs ch (fuel + 2) route).trans (short_path p xs ch 2 route).symm
  | true =>
    by_cases safe : p.offset ≤ p.cut xs ch
    · cases item : xs[p.cut xs ch - p.offset]? with
      | none =>
        exact (bounds_path p xs ch (fuel + 2) route safe item).trans
          (bounds_path p xs ch 2 route safe item).symm
      | some edge =>
        exact (read_path p xs ch fuel route safe edge item).trans
          (read_path p xs ch 0 route safe edge item).symm
    · have under := Nat.lt_of_not_ge safe
      exact (overflow_path p xs ch (fuel + 3) route under).trans
        (overflow_path p xs ch 3 route under).symm

theorem runBody_eq (p : Lookup) (xs : List Interval) (ch : Scalar) :
    runBody p xs ch = p.eval xs ch := by
  unfold runBody Lookup.eval
  dsimp only
  cases route : p.subtracts (p.cut xs ch) with
  | false =>
    rw [short_path p xs ch 2 route]
    rfl
  | true =>
    rw [ite_eq_left rfl]
    by_cases safe : p.offset ≤ p.cut xs ch
    · rw [ite_eq_left safe]
      cases item : xs[p.cut xs ch - p.offset]? with
      | none =>
        rw [bounds_path p xs ch 2 route safe item]
      | some edge =>
        rw [read_path p xs ch 0 route safe edge item]
        rfl
    · rw [ite_eq_right safe, overflow_path p xs ch 3 route (Nat.lt_of_not_ge safe)]

theorem captured_zero (xs : List Interval) (ch : Scalar) (h : captured.cut xs ch = 0) :
    runBody captured xs ch = .ok false ∧
    runTrace captured xs ch =
      [.deref ch.val, .partitionPoint ch.val 0, .switchInt false false,
       .constant false, .ret false] := by
  have route : captured.subtracts (captured.cut xs ch) = false := by rw [h]; rfl
  unfold runBody runTrace
  rw [short_path captured xs ch 2 route, prologue]
  simp only [h]
  exact ⟨rfl, rfl⟩

theorem captured_positive (xs : List Interval) (ch : Scalar) (h : 0 < captured.cut xs ch) :
    ∃ edge, xs[captured.cut xs ch - 1]? = some edge ∧
      runBody captured xs ch = .ok (decide (edge.hi ≥ ch.val)) ∧
      runTrace captured xs ch =
        [.deref ch.val, .partitionPoint ch.val (captured.cut xs ch), .switchInt true true,
         .assertion (captured.cut xs ch - 1) false, .index (captured.cut xs ch - 1) true,
         .endpoint edge.hi (decide (edge.hi ≥ ch.val)), .ret (decide (edge.hi ≥ ch.val))] := by
  have guard : captured.guardCompare.test (captured.cut xs ch) captured.threshold = true :=
    decide_eq_true h
  have route : captured.subtracts (captured.cut xs ch) = true := by
    unfold Lookup.subtracts
    rw [guard]
    rfl
  obtain ⟨safe, edge, found⟩ := MatchRelA1MirRefine.captured_safe_predecessor xs ch route
  refine ⟨edge, found, ?_⟩
  unfold runBody runTrace
  rw [read_path captured xs ch 0 route safe edge found, prologue]
  simp only [route, guard]
  exact ⟨rfl, rfl⟩

/-!
Path simulation for the existing instruction interpreter. At bb0 the cast and
vector projection are independent and become two lowered instructions. Both
obligations on the subtraction path have explicit fault targets. The lowered
ret and endpoint instructions already contain the shared return.
-/

def Event.lower : Event → List Nat
  | .deref _ => [0, 1]
  | .partitionPoint .. => [2]
  | .switchInt .. => [3]
  | .assertion _ false => [4]
  | .assertion _ true => [4, 8]
  | .constant _ => [7]
  | .index _ true => [5]
  | .index _ false => [5, 9]
  | .endpoint .. => [6]
  | .ret _ => []

def instruction (p : Lookup) (pc : Nat) (f : Frame) : Except Fault Action := do
  let b ← requireSome .invalidBlock p.typed.blocks[pc]?
  executeBlock f b

inductive Path (p : Lookup) : Nat → Frame → List Nat → Outcome → Prop
  | advance {i j f g tail out}
      (here : instruction p i f = .ok (.advance j g))
      (rest : Path p j g tail out) : Path p i f (i :: tail) out
  | finished {i f b}
      (here : instruction p i f = .ok (.finished b)) : Path p i f [i] (.ok b)
  | failed {i f fault}
      (here : instruction p i f = .error fault) : Path p i f [i] (.error fault)

theorem execute_instruction (p : Lookup) (pc : Nat) (f : Frame) (fuel : Nat) :
    execute p.typed (fuel + 1) pc f = (do
      match ← instruction p pc f with
      | .finished b => return b
      | .advance j g => execute p.typed fuel j g) := by
  rw [execute, instruction]
  cases p.typed.blocks[pc]? <;> rfl

theorem Path.sound {p : Lookup} {pc : Nat} {f : Frame} {pcs : List Nat} {out : Outcome}
    (h : Path p pc f pcs out) {fuel : Nat} (room : pcs.length ≤ fuel) :
    execute p.typed fuel pc f = out := by
  induction h generalizing fuel with
  | advance here _ ih =>
    cases fuel with
    | zero => simp at room
    | succ k =>
      rw [execute_instruction, here]
      exact ih (Nat.le_of_succ_le_succ room)
  | finished here =>
    cases fuel with
    | zero => simp at room
    | succ k =>
      rw [execute_instruction, here]
      rfl
  | failed here =>
    cases fuel with
    | zero => simp at room
    | succ k =>
      rw [execute_instruction, here]
      rfl

def entry (xs : List Interval) (ch : Scalar) : Frame :=
  { receiver := xs, scalar := ch }

def projected (xs : List Interval) (ch : Scalar) : Frame :=
  { entry xs ch with slice := some xs }

def casted (xs : List Interval) (ch : Scalar) : Frame :=
  { projected xs ch with value := some ch.val }

def located (p : Lookup) (xs : List Interval) (ch : Scalar) : Frame :=
  { casted xs ch with insertion := some (p.cut xs ch) }

def previous (p : Lookup) (xs : List Interval) (ch : Scalar) : Frame :=
  { located p xs ch with predecessor := some (p.cut xs ch - p.offset) }

def loaded (p : Lookup) (xs : List Interval) (ch : Scalar) (edge : Interval) : Frame :=
  { previous p xs ch with interval := some edge }

/-- The same receiver and scalar supply both independent lowered accesses. -/
theorem cast_project_commute (p : Lookup) (xs : List Interval) (ch : Scalar) :
    step p (.bb0 ⟨xs⟩ ch) = (.deref ch.val, .next (.bb1 ⟨xs⟩ ch.val ⟨xs⟩)) ∧
    instruction p 0 (entry xs ch) = .ok (.advance 1 (projected xs ch)) ∧
    instruction p 1 (projected xs ch) = .ok (.advance 2 (casted xs ch)) :=
  ⟨borrow_after_cast p xs ch, rfl, rfl⟩

theorem cast_to_cut (p : Lookup) (xs : List Interval) (ch : Scalar) :
    instruction p 2 (casted xs ch) = .ok (.advance 3 (located p xs ch)) := rfl

theorem branch_destination (p : Lookup) (xs : List Interval) (ch : Scalar) :
    instruction p 3 (located p xs ch) =
      .ok (.advance (if p.subtracts (p.cut xs ch) then 4 else 7) (located p xs ch)) := by
  change Except.ok (Action.advance
    (if p.guardCompare.test (p.cut xs ch) p.threshold then p.yes else p.no)
    (located p xs ch)) = _
  unfold Lookup.subtracts Lookup.yes Lookup.no
  cases p.guardCompare.test (p.cut xs ch) p.threshold <;> cases p.onTrueSubtracts <;> rfl

theorem Path.enter {p : Lookup} {xs : List Interval} {ch : Scalar}
    {tail : List Nat} {out : Outcome}
    (h : Path p (if p.subtracts (p.cut xs ch) then 4 else 7) (located p xs ch) tail out) :
    Path p 0 (entry xs ch) (0 :: 1 :: 2 :: 3 :: tail) out := by
  obtain ⟨_, first, second⟩ := cast_project_commute p xs ch
  exact .advance first (.advance second
    (.advance (cast_to_cut p xs ch) (.advance (branch_destination p xs ch) h)))

theorem subtract_pass (p : Lookup) (xs : List Interval) (ch : Scalar)
    (safe : p.offset ≤ p.cut xs ch) :
    instruction p 4 (located p xs ch) = .ok (.advance 5 (previous p xs ch)) := by
  simp [instruction, Lookup.typed, executeBlock, Frame.require, Frame.read, requireSome,
    Except.bind, Bind.bind, Except.pure, Pure.pure, located, previous, safe]

theorem subtract_fail (p : Lookup) (xs : List Interval) (ch : Scalar)
    (under : p.cut xs ch < p.offset) :
    instruction p 4 (located p xs ch) = .ok (.advance 8 (located p xs ch)) := by
  simp [instruction, Lookup.typed, executeBlock, Frame.require, Frame.read, requireSome,
    Except.bind, Bind.bind, Except.pure, Pure.pure, located, Nat.not_le.mpr under]

theorem index_pass (p : Lookup) (xs : List Interval) (ch : Scalar) (edge : Interval)
    (found : xs[p.cut xs ch - p.offset]? = some edge) :
    instruction p 5 (previous p xs ch) = .ok (.advance 6 (loaded p xs ch edge)) := by
  simp [instruction, Lookup.typed, executeBlock, Frame.require, Frame.read, requireSome,
    Except.bind, Bind.bind, Except.pure, Pure.pure, loaded, previous, located, casted, projected,
    found]

theorem index_fail (p : Lookup) (xs : List Interval) (ch : Scalar)
    (miss : xs[p.cut xs ch - p.offset]? = none) :
    instruction p 5 (previous p xs ch) = .ok (.advance 9 (previous p xs ch)) := by
  simp [instruction, Lookup.typed, executeBlock, Frame.require, Frame.read, requireSome,
    Except.bind, Bind.bind, Except.pure, Pure.pure, previous, located, casted, projected, miss]

theorem endpoint_fusion (p : Lookup) (xs : List Interval) (ch : Scalar) (edge : Interval) :
    instruction p 6 (loaded p xs ch edge) = .ok (.finished (comparison p ch.val edge)) := rfl

theorem branch_path (p : Lookup) (xs : List Interval) (ch : Scalar) :
    Path p 0 (entry xs ch) ((runTrace p xs ch).flatMap Event.lower) (runBody p xs ch) ∧
    ((runTrace p xs ch).flatMap Event.lower).length ≤ 7 := by
  unfold runTrace runBody
  cases route : p.subtracts (p.cut xs ch) with
  | false =>
    rw [short_path p xs ch 2 route]
    refine ⟨?_, show 5 ≤ 7 by decide⟩
    change Path p 0 _ [0,1,2,3,7] (.ok p.shortResult)
    apply Path.enter
    rw [route, ite_eq_right (by decide)]
    exact .finished rfl
  | true =>
    by_cases safe : p.offset ≤ p.cut xs ch
    · cases item : xs[p.cut xs ch - p.offset]? with
      | none =>
        rw [bounds_path p xs ch 2 route safe item]
        refine ⟨?_, Nat.le.refl⟩
        change Path p 0 _ [0,1,2,3,4,5,9] (.error .trap)
        apply Path.enter
        rw [route, ite_eq_left rfl]
        exact .advance (subtract_pass p xs ch safe) (.advance (index_fail p xs ch item) (.failed rfl))
      | some edge =>
        rw [read_path p xs ch 0 route safe edge item]
        refine ⟨?_, Nat.le.refl⟩
        change Path p 0 _ [0,1,2,3,4,5,6] (.ok (comparison p ch.val edge))
        apply Path.enter
        rw [route, ite_eq_left rfl]
        exact .advance (subtract_pass p xs ch safe)
          (.advance (index_pass p xs ch edge item) (.finished (endpoint_fusion p xs ch edge)))
    · have under := Nat.lt_of_not_ge safe
      rw [overflow_path p xs ch 3 route under]
      refine ⟨?_, show 6 ≤ 7 by decide⟩
      change Path p 0 _ [0,1,2,3,4,8] (.error .trap)
      apply Path.enter
      rw [route, ite_eq_left rfl]
      exact .advance (subtract_fail p xs ch under) (.failed rfl)

/-- The trace expansion is an actual path through the decoded image, with
enough fuel for either trap target and both fused returns. -/
theorem simulation_with_fuel (p : Lookup) (xs : List Interval) (ch : Scalar)
    {fuel : Nat} (room : 7 ≤ fuel) :
    runBody p xs ch = MatchRelA1Execute.run fuel p.lower xs ch := by
  obtain ⟨path, bound⟩ := branch_path p xs ch
  rw [run, lower_decodes]
  exact (Path.sound path (bound.trans room)).symm

theorem simulation (p : Lookup) (xs : List Interval) (ch : Scalar) :
    runBody p xs ch = MatchRelA1Execute.run 7 p.lower xs ch :=
  simulation_with_fuel p xs ch (Nat.le.refl)

/-- A valid read reaches the join, but has not returned after six blocks. -/
theorem read_needs_seven (p : Lookup) (xs : List Interval) (ch : Scalar)
    (route : p.subtracts (p.cut xs ch) = true) (safe : p.offset ≤ p.cut xs ch)
    (edge : Interval) (found : xs[p.cut xs ch - p.offset]? = some edge) :
    (result 6 p xs ch).2 = .error .fuel ∧
    (result 7 p xs ch).2 = .ok (comparison p ch.val edge) := by
  rw [to_branch p xs ch 3, route, ite_eq_left rfl,
      continue_from 2 (bb3_success p xs ch.val _ safe),
      continue_from 1 (bb5_success p xs ch.val _ edge found),
      read_path p xs ch 0 route safe edge found]
  exact ⟨rfl, rfl⟩

/-- Two changed bodies abort at different instructions. The guard mutation
exposes unsigned underflow, while the offset mutation reads past a singleton. -/
theorem distinct_abort_controls :
    let a : Scalar := ⟨97, by decide⟩
    result 7 guardChanged [] a =
      ([.deref 97, .partitionPoint 97 0, .switchInt true true,
        .assertion (2^64 - 1) true], .error .trap) ∧
    result 7 offsetChanged [⟨97,97⟩] a =
      ([.deref 97, .partitionPoint 97 1, .switchInt true true,
        .assertion 1 false, .index 1 false], .error .trap) := by
  exact ⟨rfl, rfl⟩

/-- A singleton witnesses both the full step bound and the non-strict tests
in the predicate and endpoint. Reversing the branch skips the read. -/
theorem singleton_controls :
    let a : Scalar := ⟨97, by decide⟩
    let xs : List Interval := [⟨97,97⟩]
    (result 6 captured xs a).2 = .error .fuel ∧
    runBody captured xs a = .ok true ∧
    runBody predicateChanged xs a = .ok false ∧
    runBody endpointChanged xs a = .ok false ∧
    result 7 branchChanged xs a =
      ([.deref 97, .partitionPoint 97 1, .switchInt true false,
        .constant false, .ret false], .ok false) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end RegexRel.SourceMatch.Execution
