module

public import RegexRel.MatchRelD3Memo

@[expose] public section
namespace RegexRel.MatchRelD3

open RustResidualAlgebra RustDerivativeCarrier RustPartialDag

structure VisitTables where
  epsilon : Finset Nat
  explicit : Finset (Nat × Reg)

def VisitTables.contains (tables : VisitTables) (ptr : Nat) (tail : Reg) : Prop :=
  if tail = .eps then ptr ∈ tables.epsilon else (ptr, tail) ∈ tables.explicit

def VisitTables.add (tables : VisitTables) (ptr : Nat) (tail : Reg) : VisitTables :=
  if tail = .eps then {tables with epsilon := insert ptr tables.epsilon}
  else {tables with explicit := insert (ptr, tail) tables.explicit}

def VisitTables.Refines (tables : VisitTables) (keys : Finset MemoKey) : Prop :=
  ∀ ptr tail, tables.contains ptr tail ↔ (ptr, context tail) ∈ keys

theorem visit_tables_exact {tables : VisitTables} {keys : Finset MemoKey}
    (refines : tables.Refines keys) (ptr : Nat) (tail : Reg) :
    (tables.add ptr tail).Refines (insert (ptr, context tail) keys) := by
  intro query next
  have keySame : (query, context next) = (ptr, context tail) ↔ query = ptr ∧ next = tail :=
    ⟨fun h => ⟨(Prod.mk.inj h).1, context_injective (Prod.mk.inj h).2⟩,
      fun ⟨hp, ht⟩ => by rw [hp, ht]⟩
  have before := refines query next
  rw [Finset.mem_insert, keySame, ← before]
  by_cases tailEps : tail = .eps <;> by_cases nextEps : next = .eps
  · simp [VisitTables.add, VisitTables.contains, tailEps, nextEps]
  · simp [VisitTables.add, VisitTables.contains, tailEps, nextEps]
  · simp [VisitTables.add, VisitTables.contains, tailEps, nextEps, Ne.symm tailEps]
  · simp [VisitTables.add, VisitTables.contains, tailEps, nextEps]

theorem different_tail_remains_unvisited {tables : VisitTables} {keys : Finset MemoKey}
    (refines : tables.Refines keys) {ptr : Nat} {first second : Reg} (distinct : first ≠ second) :
    (tables.add ptr first).contains ptr second ↔ tables.contains ptr second := by
  rw [visit_tables_exact refines, Finset.mem_insert, or_iff_right,
    refines ptr second]
  exact different_tails_different_visits ptr second first distinct.symm

/-- The same allocated leaf is reached by each of two nonempty continuations. -/
def sharedLeaf (left right : Reg) (leftNormal : left.Normal) (rightNormal : right.Normal) : Dag
  | 0 => .leaf .eps .eps
  | 1 => .thenAll ⟨0, by decide⟩ left leftNormal
  | 2 => .thenAll ⟨0, by decide⟩ right rightNormal
  | 3 => .union ⟨1, by decide⟩ ⟨2, by decide⟩
  | _ + 4 => .empty

theorem shared_both_tails (left right : Reg) (hl : left.Normal) (hr : right.Normal)
    (liveLeft : left ≠ .null) (liveRight : right ≠ .null) :
    (walkAtEntry (sharedLeaf left right hl hr) 3 .eps ⟨∅, ∅⟩).collected = {left, right} := by
  let g := sharedLeaf left right hl hr
  have graphAt0 : g 0 = .leaf .eps .eps := rfl
  have graphAt1 : g 1 = .thenAll ⟨0, by decide⟩ left hl := rfl
  have graphAt2 : g 2 = .thenAll ⟨0, by decide⟩ right hr := rfl
  have graphAt3 : g 3 = .union ⟨1, by decide⟩ ⟨2, by decide⟩ := rfl
  have emptyGood : Valid g ⟨∅, ∅⟩ := fun key h => False.elim (Finset.notMem_empty key h)
  have contributions := (entry_memo_contributions g 3 .eps .eps ⟨∅, ∅⟩ emptyGood).2
  rw [Finset.empty_union, attach_eps _ (eager_good g 3).2 (eager_good g 3).1] at contributions
  change (walkAtEntry g 3 .eps ⟨∅, ∅⟩).collected = _
  rw [contributions, eager.eq_def g 3, graphAt3]
  change eager g 1 ∪ eager g 2 = _
  rw [eager.eq_def g 1, graphAt1, eager.eq_def g 2, graphAt2]
  change attachTail (eager g 0) left ∪ attachTail (eager g 0) right = _
  rw [eager.eq_def g 0, graphAt0]
  ext r
  simp [attach_mem, then_eps_left, hl, hr]
  constructor
  · rintro (⟨_, same⟩ | ⟨_, same⟩)
    · exact .inl same.symm
    · exact .inr same.symm
  · rintro (rfl | rfl)
    · exact .inl ⟨liveLeft, rfl⟩
    · exact .inr ⟨liveRight, rfl⟩

end RegexRel.MatchRelD3
