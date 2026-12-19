module

public import RegexRel.MatchRelD3MirPartialRefinement
public import RegexRel.MatchRelD2MirDerivativeRecursiveMemo

@[expose] public section
namespace RegexRel.MatchRelD3MirPartial

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustAntimirovSearch (NormalReg norm_concat_children)
open MatchRelD2MirDerivative (callKeys)
open MatchRelD3MemoWalk (FormMemo TermKey)

theorem collect_on_keys {Memo : Type} (left right : RecursiveCalls Memo) (scalar : Scalar)
    (keys : List Reg) (normal : ∀ child ∈ keys, child.Normal) (memo : Memo)
    (same : ∀ child : NormalReg, child.val ∈ keys → ∀ table,
      left.call table child scalar = right.call table child scalar) :
    collect left scalar keys normal memo = collect right scalar keys normal memo := by
  induction keys generalizing memo with
  | nil => rfl
  | cons child rest ih =>
    simp only [collect]
    rw [same ⟨child, normal child List.mem_cons_self⟩ List.mem_cons_self,
      ih (fun child present => normal child (List.mem_cons_of_mem _ present)) _
        (fun sub member => same sub (List.mem_cons_of_mem _ member))]

theorem miss_on_keys {Memo : Type} (control : Control) (left right : RecursiveCalls Memo)
    (key : NormalReg) (scalar : Scalar) (memo : Memo)
    (same : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ table,
      left.call table child scalar = right.call table child scalar) :
    control.computeMiss left memo key scalar = control.computeMiss right memo key scalar := by
  obtain ⟨r, normal⟩ := key
  cases r with
  | null | eps | atom => rfl
  | alt parts =>
    simp only [Control.computeMiss]
    rw [collect_on_keys left right scalar parts _ memo same]
  | star inner =>
    simp only [Control.computeMiss]
    rw [same ⟨inner, RustAntimirovSearch.norm_star_body inner normal⟩ (by simp [callKeys])]
  | concat parts =>
    cases parts with
    | nil => rfl
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let tail : NormalReg := ⟨Reg.mkConcat rest,
        Reg.mkConcat_normal rest (fun r present => children r (List.mem_cons_of_mem _ present))⟩
      simp only [Control.computeMiss]
      have first := same ⟨head, children head List.mem_cons_self⟩ (by simp [callKeys]) memo
      rw [first]
      by_cases advance : nullable head
      · rw [ite_eq_left advance, ite_eq_left advance]
        rw [same tail (by simp [callKeys, advance, tail])]
      · simp [advance]

/-- Replacing the recursive implementation by a pointwise-equal one on
    actual callees keeps both the raw plan tree and the complete memo. -/
theorem run_on_keys (control : Control) (hash : TermKey → UInt64) (left right : RecursiveCalls FormMemo)
    (key : NormalReg) (scalar : Scalar) (memo : FormMemo)
    (same : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ table,
      left.call table child scalar = right.call table child scalar) :
    control.run hash left memo key scalar = control.run hash right memo key scalar := by
  unfold Control.run
  rw [miss_on_keys control left right key scalar memo same]

end RegexRel.MatchRelD3MirPartial
