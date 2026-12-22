module

public import RegexRel.SourceMatch.Trust.ClassCompilation
public import RegexRel.SourceRelation.Checked.NativeTarget

/-!
The bracket union reads both lengths, reserves a separate output, and keeps
both operands live until it returns. The accumulator keeps that reservation
after adjacent rows merge. The next union reads the shorter logical length
and briefly overlaps the previous backing block. These charges end at the
normal-return drop sites. An allocation refusal is a logical budget result.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassUnionStorage

open RustCharsetNormalize (Bounded)
open RustCharsetPrimitives (u32Max)
open RustIntervals (Normalized)
open SourceRelation.Checked.NativeTarget (grow)
open PublicPin (pin29407 pin30035 pin30736 pin57282)

def bodies : List PublicPin.Body := [pin29407,pin30035,pin30736,pin57282]

def selected (image : List String) : Option (List (List String)) := do
  let read := fun (body : PublicPin.Body) => ShorthandRoute.block (Artifact.rows (body.codeAt image))
  return [← read pin29407 0, ← read pin30035 3, ← read pin30035 27, ← read pin30035 28,
    ← read pin30736 6, ← read pin30736 7, ← read pin57282 9, ← read pin57282 66, ← read pin57282 67,
    ← read pin57282 70, ← read pin57282 71, ← read pin57282 75]

def operations : List PublicPin.Block :=
  [⟨[], "_1 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];"⟩,
   ⟨["_4 = move (_9.0: usize);"],
     "_3 = Vec::<Interval>::with_capacity(move _4) -> [return: bb4, unwind unreachable];"⟩,
   ⟨["_62 = &mut _3;", "_63 = copy _49;"],
     "_61 = CharSet::push_merged(copy _62, move _63) -> [return: bb5, unwind unreachable];"⟩,
   ⟨["_64 = move _3;", "_0 = CharSet { intervals: move _64 };"], "return;"⟩,
   ⟨["((*_6).1: u32) = move _11;"], "goto -> bb8;"⟩,
   ⟨[], "_14 = Vec::<Interval>::push(copy _1, copy _2) -> [return: bb8, unwind unreachable];"⟩,
   ⟨[], "_9 = CharSet::empty() -> [return: bb10, unwind unreachable];"⟩,
   ⟨[], "drop(_9) -> [return: bb67, unwind unreachable];"⟩,
   ⟨["_9 = move _88;"], "drop(_91) -> [return: bb68, unwind unreachable];"⟩,
   ⟨[], "drop(_9) -> [return: bb71, unwind unreachable];"⟩,
   ⟨["_9 = move _92;"], "goto -> bb72;"⟩,
   ⟨[], "drop(_9) -> [return: bb76, unwind unreachable];"⟩]

def signature : List (List String) := operations.map fun b => b.statements ++ [b.terminator]

def decode (mir : String) : Bool :=
  let rows := Artifact.rows mir
  (selected rows == some signature) && bodies.all (·.check rows)

theorem decoded_operations {mir : String} (checked : decode mir = true) :
    selected (Artifact.rows mir) = some signature ∧
      ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir) := by
  simp only [decode,Bool.and_eq_true] at checked
  exact ⟨eq_of_beq checked.1, fun b member =>
    PublicPin.Body.check_iff.mp (List.all_eq_true.mp checked.2 b member)⟩

structure Buffer where
  rows : List Interval
  capacity : Nat
  deriving DecidableEq, Repr

def Buffer.valid (buf : Buffer) : Prop := buf.rows.length ≤ buf.capacity

def Buffer.empty : Buffer := ⟨[],0⟩

def merge (left right : Buffer) : Buffer :=
  ⟨RustCharsetUnion.union u32Max left.rows right.rows,left.rows.length + right.rows.length⟩

def Buffer.bytes (buf : Buffer) : Nat := 8 * buf.capacity

private theorem merge_push :
    MatchRelA3Charset.pinnedUnion.merge.push u32Max = RustCharsetNormalize.pushMerged u32Max := by
  funext accumulated next
  cases accumulated <;> simp [MatchRelA3Charset.pinnedUnion,
    MatchRelA3Charset.PushProgram.push, MatchRelA3Charset.BoundField.read,
    RustCharsetNormalize.pushMerged, RustCharsetNormalize.saturatingSuccessor]

private theorem fold_slots (incoming prior : List Interval) :
    (incoming.foldl (MatchRelA3Charset.pinnedUnion.merge.push u32Max) prior).length ≤
      prior.length + incoming.length := by
  induction incoming generalizing prior with
  | nil => simp
  | cons first rest ih =>
    have one := MatchRelA3Charset.push_size_bound MatchRelA3Charset.pinnedUnion.merge u32Max prior first
    have tail := ih (MatchRelA3Charset.pinnedUnion.merge.push u32Max prior first)
    simp only [List.foldl_cons,List.length_cons]
    omega

/-- Each loop iteration has room even if it takes the append arm. The
returned vector owns the original allocation. -/
theorem merge_reservation (left right : Buffer) (i : Nat) :
    (merge left right).valid ∧
      ((MatchRelA3Charset.pinnedUnion.select left.rows right.rows).take i |>.foldl
        (MatchRelA3Charset.pinnedUnion.merge.push u32Max) []).length ≤ (merge left right).capacity ∧
      (i < (merge left right).capacity →
        ((MatchRelA3Charset.pinnedUnion.select left.rows right.rows).take i |>.foldl
          (MatchRelA3Charset.pinnedUnion.merge.push u32Max) []).length < (merge left right).capacity) := by
  have total : (MatchRelA3Charset.pinnedUnion.select left.rows right.rows).length =
      left.rows.length + right.rows.length := by
    rw [MatchRelA3Charset.pinned_select_exact]
    exact (RustCharsetUnion.selected_perm left.rows right.rows).length_eq.trans List.length_append
  have part := fold_slots ((MatchRelA3Charset.pinnedUnion.select left.rows right.rows).take i) []
  simp only [List.length_nil,Nat.zero_add,List.length_take,total] at part
  refine ⟨?_,part.trans (Nat.min_le_right _ _),fun before => ?_⟩
  · have entire := fold_slots (MatchRelA3Charset.pinnedUnion.select left.rows right.rows) []
    change ((RustCharsetUnion.selected left.rows right.rows).foldl
      (RustCharsetNormalize.pushMerged u32Max) []).reverse.length ≤ left.rows.length + right.rows.length
    rw [List.length_reverse, ← MatchRelA3Charset.pinned_select_exact, ← merge_push]
    simpa only [List.length_nil,Nat.zero_add,total] using entire
  · exact (part.trans (Nat.min_le_left _ _)).trans_lt before

def ready (rows : List Interval) : Prop := Bounded u32Max rows ∧ Normalized rows

theorem ready_empty : ready [] := by
  simp [ready, Bounded, Normalized, RustIntervals.WellFormed]

theorem singleton_ready {row : Interval} (ordered : row.lo ≤ row.hi) (fit : row.hi ≤ u32Max) :
    ready [row] := by
  simp [ready, Bounded, Normalized, RustIntervals.WellFormed, ordered, fit]

theorem union_ready {left right : List Interval} (l : ready left) (r : ready right) :
    ready (RustCharsetUnion.union u32Max left right) := by
  obtain ⟨bounds, normalized, _⟩ := RustCharsetUnion.union_contract _ _ _ l.1 r.1 l.2 r.2
  exact ⟨bounds,normalized⟩

/-- A 64-bit length addition and the signed byte-layout guard suffice for
every normalized pair, independent of the number of preceding members. -/
theorem union_width {left right : List Interval} (l : ready left) (r : ready right) :
    left.length + right.length ≤ 2^33 ∧
      left.length + right.length < 2^64 ∧
      8 * (left.length + right.length) < 2^63 := by
  have n := MatchRelA3Charset.normalized_interval_count _ l.1 l.2
  have m := MatchRelA3Charset.normalized_interval_count _ r.1 r.2
  omega

def pushCapacity : Nat → Nat
  | 0 => 0
  | n + 1 => grow (pushCapacity n) (n + 1) 4

theorem push_capacity_covers (n : Nat) : n ≤ pushCapacity n := by
  cases n with
  | zero => simp [pushCapacity]
  | succ n =>
    change n + 1 ≤ grow (pushCapacity n) (n + 1) 4
    unfold grow
    split
    · assumption
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem push_capacity_bound (n : Nat) : pushCapacity n ≤ max 4 (2 * n) := by
  induction n with
  | zero => simp [pushCapacity]
  | succ n ih =>
    change grow (pushCapacity n) (n + 1) 4 ≤ max 4 (2 * (n + 1))
    unfold grow
    split
    · omega
    · omega

theorem growth_iff_full (n : Nat) :
    pushCapacity n < pushCapacity (n + 1) ↔ pushCapacity n = n := by
  have fit := push_capacity_covers n
  change pushCapacity n < grow (pushCapacity n) (n + 1) 4 ↔ _
  unfold grow
  split
  · omega
  · have atLeast : n + 1 ≤ max 4 (max (pushCapacity n * 2) (n + 1)) :=
      (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
    omega

end RegexRel.SourceMatch.Trust.ClassUnionStorage
