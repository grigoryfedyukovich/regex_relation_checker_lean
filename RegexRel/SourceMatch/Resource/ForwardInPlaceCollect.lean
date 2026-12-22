module

public import RegexRel.SourceMatch.Resource.ForwardHintTrace

/-! One backing allocation implements the forward representative collector.
The list of slots is a memory view. A step reads the current source slot,
advances the source cursor, then may overwrite one already read slot. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ForwardInPlaceCollect

open SourceRelation SourceRelation.Checked
open ForwardRepresentativeStorage
open NativeStorage (endpoints)
open ReserveTrace (slots)
open SearchStorage (Sets)
open RustNfaRepresentatives (sortedBoundaries)
open RustSearchExpand (representatives)
open RegexScalarCodec (QueryInput)
open OutputStorage (Fees)
open WalkBudget (bill)

set_option maxHeartbeats 1600000

structure Cursor where
  cells : List Nat
  read : Nat
  written : Nat
  deriving DecidableEq, Repr

def Cursor.start (input : List Nat) : Cursor := ⟨input, 0, 0⟩

def Cursor.advance (keep : Nat → Bool) (s : Cursor) : Cursor :=
  match s.cells[s.read]? with
  | none => s
  | some word =>
    if keep word then ⟨s.cells.set s.written word, s.read + 1, s.written + 1⟩
    else ⟨s.cells, s.read + 1, s.written⟩

def Cursor.run (keep : Nat → Bool) (input : List Nat) : Nat → Cursor
  | 0 => .start input
  | i + 1 => (Cursor.run keep input i).advance keep

structure Cursor.Matches (keep : Nat → Bool) (input : List Nat) (i : Nat) (s : Cursor) : Prop where
  read_eq : s.read = i
  length_eq : s.cells.length = input.length
  written_le : s.written ≤ i
  prefix_eq : s.cells.take s.written = (input.take i).filter keep
  suffix_eq : s.cells.drop i = input.drop i

private theorem take_set_next (cells : List Nat) {i word : Nat} (room : i < cells.length) :
    (cells.set i word).take (i + 1) = cells.take i ++ [word] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl _), List.getElem?_set]
  simp [room]

/-- The source cursor can overwrite its current word only after loading
it. Every future source slot is unchanged by the store. -/
theorem Cursor.advance_matches {keep : Nat → Bool} {input : List Nat} {i : Nat} {s : Cursor}
    (h : s.Matches keep input i) (more : i < input.length) :
    (s.advance keep).Matches keep input (i + 1) := by
  obtain ⟨read, size, lag, pre, post⟩ := h
  have load : s.cells[s.read]? = input[i]? := by
    have get := congrArg (fun l : List Nat => l[0]?) post
    simpa [List.getElem?_drop, read] using get
  have hit := List.getElem?_eq_getElem more
  have prefixStep : (input.take (i + 1)).filter keep =
      (input.take i).filter keep ++ [input[i]].filter keep := by
    rw [List.take_add_one, hit, List.filter_append]
    rfl
  have tail : s.cells.drop (i + 1) = input.drop (i + 1) := by
    have eq := congrArg (List.drop 1) post
    simpa only [List.drop_drop, Nat.add_comm] using eq
  have room : s.written < s.cells.length := by omega
  unfold Cursor.advance
  rw [load, hit]
  by_cases accepted : keep input[i] = true
  · simp only [ite_eq_left accepted]
    constructor
    · simp only [read]
    · simpa only [List.length_set] using size
    · exact Nat.add_le_add_right lag 1
    · simp only [take_set_next _ room, pre, prefixStep, List.filter_cons, accepted, List.filter_nil, ↓reduceIte]
    · simpa only [List.drop_set_of_lt (Nat.lt_succ_of_le lag)] using tail
  · have rejected := Bool.eq_false_of_not_eq_true accepted
    simp only [ite_eq_right accepted]
    constructor
    · simp only [read]
    · exact size
    · exact lag.trans (Nat.le_succ i)
    · simp only [prefixStep, List.filter_cons, rejected, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil]
      exact pre
    · exact tail

theorem Cursor.run_matches (keep : Nat → Bool) (input : List Nat) {i : Nat} (within : i ≤ input.length) :
    (Cursor.run keep input i).Matches keep input i := by
  induction i with
  | zero => exact ⟨rfl, rfl, le_rfl, rfl, rfl⟩
  | succ i ih =>
    exact Cursor.advance_matches (ih (by omega)) (by omega)

/-- Scaling the cursor by the four-byte lane size gives the compiled
pointer comparison, advance and result length on the modeled block. -/
theorem Cursor.offsets {keep : Nat → Bool} {input : List Nat} {i base capacity : Nat} {s : Cursor}
    (h : s.Matches keep input i) (more : i < input.length)
    (room : input.length ≤ capacity) :
    base + 4 * s.written ≤ base + 4 * s.read ∧
    base + 4 * s.read + 4 ≤ base + 4 * capacity ∧
    (base + 4 * s.written - base) / 4 = s.written := by
  obtain ⟨read, _, lag, _, _⟩ := h
  omega

def compact (sets : Sets) (i : Nat) : Cursor :=
  Cursor.run (keep sets) (sortedBoundaries sets) i

def compacted (sets : Sets) : List Nat :=
  let s := compact sets (sortedBoundaries sets).length
  s.cells.take s.written

theorem compacted_exact (sets : Sets) :
    compacted sets = (representatives sets).map Subtype.val := by
  have h := (Cursor.run_matches (keep sets) (sortedBoundaries sets) (le_refl _)).prefix_eq
  unfold compacted compact
  rw [h, List.take_length, RustSearchExpand.representatives, List.map_map]
  exact (List.attach_map_subtype_val _).symm

theorem collector_words (sets : Sets) :
    (sortedBoundaries sets).length ≤ slots 2 (endpoints sets) := by
  cases count : (sortedBoundaries sets).length with
  | zero => exact Nat.zero_le _
  | succ i =>
    have next : i < (sortedBoundaries sets).length := by omega
    exact Nat.succ_le_of_lt (read_before_write sets i next).2.2

theorem written_exact (sets : Sets) {i : Nat} (within : i ≤ (sortedBoundaries sets).length) :
    (compact sets i).written = written sets i := by
  have h := Cursor.run_matches (keep sets) (sortedBoundaries sets) within
  have eq := congrArg List.length h.prefix_eq
  rw [List.length_take, h.length_eq, Nat.min_eq_left (h.written_le.trans within)] at eq
  exact eq

/-- A guard receives the original backing before the consumed source is
dropped. The returned vector then receives the same backing and capacity. -/
inductive Holder where
  | numeric | guard | scalar
  deriving DecidableEq, Repr

structure Backing where
  base : Nat
  capacity : Nat
  holder : Holder
  deriving DecidableEq, Repr

def Backing.guard (b : Backing) : Backing := {b with holder := .guard}

def Backing.publish (b : Backing) : Backing := {b with holder := .scalar}

def Backing.cut (b : Backing) (refs : Nat) : Cut :=
  match b.holder with
  | .numeric | .guard => ⟨.filter, refs, 0, b.capacity, 0, 0, 0⟩
  | .scalar => ⟨.returned, refs, 0, 0, 0, b.capacity, 0⟩

def backing (sets : Sets) (base : Nat) : Backing :=
  ⟨base, slots 2 (endpoints sets), .numeric⟩

theorem backing_transfer (b : Backing) :
    b.guard.base = b.base ∧ b.guard.capacity = b.capacity ∧
    b.guard.publish.base = b.base ∧ b.guard.publish.capacity = b.capacity := ⟨rfl, rfl, rfl, rfl⟩

def refs (rows : List Nat) : Nat := (collect ⟨0, 0⟩ rows).1.capacity

theorem filter_cut (sets : Sets) (rows : List Nat) (base : Nat) {i : Nat}
    (within : i ≤ (sortedBoundaries sets).length) :
    (backing sets base).cut (refs rows) ∈ cuts .reuse sets rows := by
  have mem : i ∈ List.range ((sortedBoundaries sets).length + 1) := List.mem_range.mpr (by omega)
  unfold cuts
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨i, mem, rfl⟩

theorem guard_cut (sets : Sets) (rows : List Nat) (base : Nat) :
    (backing sets base).guard.cut (refs rows) ∈ cuts .reuse sets rows :=
  filter_cut sets rows base (i := (sortedBoundaries sets).length) le_rfl

theorem returned_cut (sets : Sets) (rows : List Nat) (base : Nat) :
    (backing sets base).guard.publish.cut (refs rows) ∈ cuts .reuse sets rows := by
  unfold cuts
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- A representation change produces no new block. Reference capacity
overlaps the backing during reads, ownership transfer and return. -/
theorem live_overlap (sets : Sets) (rows : List Nat) (base : Nat)
    (b : Backing) (stage : b ∈ [backing sets base, (backing sets base).guard,
      (backing sets base).guard.publish]) :
    let c := b.cut (refs rows)
    c.references = refs rows ∧ c.priorReferences = 0 ∧ c.priorBoundaries = 0 ∧
      c.priorLetters = 0 ∧ c.boundaries + c.letters = slots 2 (endpoints sets) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at stage
  rcases stage with rfl | rfl | rfl <;> simp [Backing.cut, backing, Backing.guard, Backing.publish]

open RustSearchMachine (Query)

/-- Numeric and scalar ownership carry the same charge, including the
alignment and the per-block fee. -/
theorem transfer_bill {q : Query} (f : Fees) (input : QueryInput) (s : RustSearchStorage.Store q)
    (sets : Sets) (rows : List Nat) (water base : Nat) :
    bill f (liveCells input s sets water ((backing sets base).cut (refs rows))) =
    bill f (liveCells input s sets water ((backing sets base).guard.publish.cut (refs rows))) := by
  simp only [liveCells, WalkBudget.bill_append, PhaseBudget.fixed, Cut.apply,
    Backing.cut, backing, Backing.guard, Backing.publish]
  congr 2

/-- The receipt's signed-size guard applies to each of the two live
collector blocks regardless of which owner currently holds the words. -/
theorem signed_overlap {q : Query} {f : Fees} {input : QueryInput} {st : Site q}
    {rows : List Nat} {w base heap : Nat} {b : Backing}
    (stage : b ∈ [backing st.labels base, (backing st.labels base).guard,
      (backing st.labels base).guard.publish])
    (aligned : 0 < f.alignment) (width : heap < 2^63)
    (paid : bill f (liveCells input st.active.store st.labels w (b.cut (refs rows))) ≤ heap)
    {n : Nat} (block : n ∈ [8 * refs rows, 4 * slots 2 (endpoints st.labels)])
    (positive : 0 < n) : n ≤ OutputStorage.charged f n ∧ OutputStorage.charged f n < 2^63 := by
  apply WalkBudget.signed aligned paid width
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true positive⟩
  unfold liveCells
  apply List.mem_append_right
  apply List.mem_append_left
  simp only [List.mem_cons, List.not_mem_nil, or_false] at stage
  rcases stage with rfl | rfl | rfl <;>
    simp only [PhaseBudget.fixed, Cut.apply, NativeTarget.word, Backing.cut, backing,
      Backing.guard, Backing.publish, List.mem_cons, List.not_mem_nil, or_false] at block ⊢ <;>
    tauto

theorem receipt_collect {q : Query} {program : Trust.Outgoing.Program} {f : Fees}
    {input : QueryInput} {cap : Nat} {st : Site q} (paid : st.Paid program f input cap) :
    Trust.Outgoing.letters program q st.node.key = some (representatives st.labels) ∧
    compacted st.labels = (representatives st.labels).map Subtype.val ∧
    ∃ rows, groups q st.node.key = some rows ∧ rows.flatten = st.labels ∧
      ∀ w, w ≤ cap → ∀ base b, b ∈ [backing st.labels base, (backing st.labels base).guard,
        (backing st.labels base).guard.publish] →
          bill f (liveCells input st.active.store st.labels w (b.cut (refs (rows.map List.length)))) ≤
            SearchBlocks.reserve f input q cap := by
  obtain ⟨_, letters, _, _, _, rows, selected, labels, each⟩ := paid
  refine ⟨letters, compacted_exact _, rows, selected, labels, fun w water base b stage => ?_⟩
  apply each w water .reuse
  simp only [List.mem_cons, List.not_mem_nil, or_false] at stage
  rcases stage with rfl | rfl | rfl
  · exact filter_cut _ _ _ (i := 0) (Nat.zero_le _)
  · exact guard_cut _ _ _
  · exact returned_cut _ _ _

end RegexRel.SourceMatch.Resource.ForwardInPlaceCollect
