module

public import RegexRel.MatchRelD1MirResidualInnerResources

@[expose] public section
namespace RegexRel.MatchRelD1MirResidualLayouts

open RustResidualAlgebra (Reg)
open RustPartialDag (Dag)
open MatchRelD3MirDag (Image State Address visit entered execute)
open MatchRelC1NfaResource (FitsLayout layout_mono)

def Retained (a b : State) : Prop :=
  a.epsilon ⊆ b.epsilon ∧ a.tailed ⊆ b.tailed ∧ a.seen ⊆ b.seen

theorem retained_self (s : State) : Retained s s := ⟨le_rfl,le_rfl,le_rfl⟩

theorem retained_trans {a b c : State} (ab : Retained a b) (bc : Retained b c) :
    Retained a c := ⟨ab.1.trans bc.1,ab.2.1.trans bc.2.1,ab.2.2.trans bc.2.2⟩

theorem visit_retains (image : Image) (ptr : Address) (tail : Reg) (s : State) :
    Retained s (visit image ptr tail s).2 := by
  unfold visit
  split
  · exact ⟨Finset.subset_insert ..,le_rfl,le_rfl⟩
  · exact ⟨le_rfl,Finset.subset_insert ..,le_rfl⟩

theorem entered_retains (image : Image) (follow : Bool) (ptr : Address) (tail : Reg)
    (s : State) (body : State → State) (retains : ∀ initial, Retained initial (body initial)) :
    Retained s (entered image follow ptr tail s body) := by
  cases markedEq : visit image ptr tail s with
  | mk fresh marked =>
    simp only [entered,markedEq]
    have growth : Retained s marked := by
      simpa only [markedEq] using visit_retains image ptr tail s
    split
    · exact retained_trans growth (retains marked)
    · exact growth

theorem fold_retains {α : Type} (children : List α) (work : State → α → State)
    (keeps : ∀ initial child, Retained initial (work initial child)) (s : State) :
    Retained s (children.foldl work s) := by
  induction children generalizing s with
  | nil => exact retained_self s
  | cons child rest ih =>
    exact retained_trans (keeps s child) (ih (work s child))

/-- Each flatten call only inserts. The endpoint census therefore bounds
the rows already present in every visited intermediate container. -/
theorem execute_retains (image : Image) (combine : Reg → Reg → Reg) (g : Dag)
    (i : Nat) (tail : Reg) (s : State) : Retained s (execute image combine g i tail s) := by
  rw [execute]
  split
  · exact retained_self s
  · split <;> dsimp only <;> split
    all_goals first | exact retained_self s | exact ⟨le_rfl,le_rfl,Finset.subset_insert ..⟩
  · rename_i left right _
    apply retained_trans (entered_retains image image.leftFresh (.node left.val) tail s _
      (fun initial => execute_retains image combine g left.val tail initial))
    exact entered_retains image image.rightFresh (.node right.val) tail _ _
      (fun initial => execute_retains image combine g right.val tail initial)
  · rename_i children _
    apply entered_retains
    intro initial
    exact fold_retains children _ (fun start child => execute_retains image combine g child.val tail start) initial
  · rename_i child pending normal _
    apply entered_retains
    intro initial
    exact execute_retains image combine g child.val _ initial
termination_by i
decreasing_by all_goals exact Fin.isLt _

structure FlattenLayouts (ep tailed survivors : Nat) where
  epsBuckets : Nat
  epsOverhead : Nat
  tailBuckets : Nat
  tailOverhead : Nat
  seenBuckets : Nat
  seenOverhead : Nat
  epHeld : ep ≤ epsBuckets
  tailedHeld : tailed ≤ tailBuckets
  seenHeld : survivors ≤ seenBuckets
  epsilonFits : FitsTable usizeStride epsBuckets epsOverhead
  tailedFits : FitsTable tailedStride tailBuckets tailOverhead
  seenFits : FitsTable regStride seenBuckets seenOverhead
  collectedFits : FitsLayout regStride survivors

theorem flatten_census_bound (image : Image) (combine : Reg → Reg → Reg) (g : Dag)
    (i : Nat) (tail : Reg) (s : State) :
    let done := execute image combine g i tail s
    s.epsilon.card ≤ done.epsilon.card ∧ s.tailed.card ≤ done.tailed.card ∧ s.seen.card ≤ done.seen.card := by
  obtain ⟨ep,tailed,seen⟩ := execute_retains image combine g i tail s
  exact ⟨Finset.card_le_card ep,Finset.card_le_card tailed,Finset.card_le_card seen⟩

theorem flatten_request_safe (s final : State)
    (counts : Retained s final)
    (plan : FlattenLayouts final.epsilon.card final.tailed.card final.seen.card)
    (epsBuckets epsOverhead tailBuckets tailOverhead seenBuckets seenOverhead : Nat)
    (epBound : epsBuckets ≤ plan.epsBuckets) (epExtra : epsOverhead ≤ plan.epsOverhead)
    (tailBound : tailBuckets ≤ plan.tailBuckets) (tailExtra : tailOverhead ≤ plan.tailOverhead)
    (seenBound : seenBuckets ≤ plan.seenBuckets) (seenExtra : seenOverhead ≤ plan.seenOverhead) :
    FitsTable usizeStride epsBuckets epsOverhead ∧ FitsTable tailedStride tailBuckets tailOverhead ∧
      FitsTable regStride seenBuckets seenOverhead ∧ FitsLayout regStride s.seen.card := by
  exact ⟨table_request_bound plan.epsilonFits epBound epExtra,
    table_request_bound plan.tailedFits tailBound tailExtra,
    table_request_bound plan.seenFits seenBound seenExtra,
    layout_mono (Finset.card_le_card counts.2.2) plan.collectedFits⟩

/-- Rc payload stride is measured. Its header and alignment padding
are supplied by the allocator/runtime contract. -/
theorem shared_payload_request (payload header ceiling : Nat)
    (known : payload + header ≤ ceiling) (stillSigned : ceiling < 2^63) :
    payload + header < 2^63 := known.trans_lt stillSigned

end RegexRel.MatchRelD1MirResidualLayouts
