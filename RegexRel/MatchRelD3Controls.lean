module

public import RegexRel.MatchRelD3Contexts

@[expose] public section
namespace RegexRel.MatchRelD3

open RustResidualAlgebra RustDerivativeCarrier RustPartialDag

def pointerOnlySecond (g : Dag) (i : Nat) (tail : Reg) (first : Memo) : Memo :=
  if i ∈ first.entries.image Prod.fst then first
  else walkAtEntry g i tail first

theorem pointer_only_loses_tail :
    let a : Reg := .atom [⟨97, 97⟩]
    let b : Reg := .atom [⟨98, 98⟩]
    let g := sharedLeaf a b (.atom (by simp)) (.atom (by simp))
    let first := walkAtEntry g 0 a ⟨∅, ∅⟩
    (walkAtEntry g 3 .eps ⟨∅, ∅⟩).collected = {a, b} ∧
    (pointerOnlySecond g 0 b first).collected = {a} ∧
    b ∉ (pointerOnlySecond g 0 b first).collected := by
  let a : Reg := .atom [⟨97, 97⟩]
  let b : Reg := .atom [⟨98, 98⟩]
  have ha : a.Normal := .atom (by simp)
  have hb : b.Normal := .atom (by simp)
  let g := sharedLeaf a b ha hb
  have emptyGood : Valid g ⟨∅, ∅⟩ := fun key h => False.elim (Finset.notMem_empty key h)
  have start : g 0 = .leaf .eps .eps := rfl
  have liveA : a ≠ .null := by simp [a]
  have liveB : b ≠ .null := by simp [b]
  have different : b ≠ a := by simp [a, b]
  have visited : (0, context a) ∈ (walkAtEntry g 0 a ⟨∅, ∅⟩).entries := by
    rw [walkAtEntry.eq_def, start]
    simp [mark, then_eps_left a ha, show a ≠ .eps by simp [a], liveA]
  have first : (walkAtEntry g 0 a ⟨∅, ∅⟩).collected = {a} := by
    rw [(entry_memo_contributions g 0 a ha ⟨∅, ∅⟩ emptyGood).2, Finset.empty_union,
      eager.eq_def g 0, start]
    ext r
    simp only [attach_mem, Finset.mem_singleton]
    simp only [show Reg.eps ≠ .null by simp, ↓reduceIte, Finset.mem_singleton,
      exists_eq_left, then_eps_left a ha]
    constructor
    · exact fun h => h.2.symm
    · rintro rfl
      exact ⟨liveA, rfl⟩
  have pointerHit : 0 ∈ (walkAtEntry g 0 a ⟨∅, ∅⟩).entries.image Prod.fst :=
    Finset.mem_image.mpr ⟨(0, context a), visited, rfl⟩
  dsimp only
  change (walkAtEntry g 3 .eps ⟨∅, ∅⟩).collected = {a, b} ∧
    (pointerOnlySecond g 0 b (walkAtEntry g 0 a ⟨∅, ∅⟩)).collected = {a} ∧
    b ∉ (pointerOnlySecond g 0 b (walkAtEntry g 0 a ⟨∅, ∅⟩)).collected
  simp only [pointerOnlySecond, ite_eq_left pointerHit, first, Finset.mem_singleton]
  exact ⟨shared_both_tails a b ha hb liveA liveB, trivial, different⟩

end RegexRel.MatchRelD3
