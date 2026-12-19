module

public import RegexRel.MatchRelD3MirDagMemo
public import RegexRel.MatchRelD3MirOrderFlatten

@[expose] public section
namespace RegexRel.MatchRelD3MirDag

open RustPartialDag (Dag eager attachTail unionResults)
open RustResidualAlgebra (Reg)
open RustDerivativeCarrier (thenReg then_eps_right then_normal)

theorem fold_exact (body : Fin n → State → State) (g : Dag) (bound : Nat) (tail : Reg)
    (children : List (Fin n)) (s : State) (good : Valid g bound s)
    (each : ∀ j ∈ children, ∀ st, Valid g bound st →
      Effect g bound st (body j st) (attachTail (eager g j.val) tail)) :
    Effect g bound s (children.foldl (fun st j => body j st) s)
      (attachTail (unionResults (children.map (fun j => eager g j.val))) tail) := by
  induction children generalizing s with
  | nil => simpa only [List.map_nil,List.foldl_nil,unionResults,List.foldr_nil,RustPartialDag.attach_empty] using
      Effect.stable good
  | cons j rest ih =>
    have first := each j List.mem_cons_self s good
    have remainder := ih (body j s) first.valid
      (fun k mem => each k (List.mem_cons_of_mem _ mem))
    simpa only [List.foldl_cons,List.map_cons,unionResults,List.foldr_cons,RustPartialDag.attach_union] using
      first.compose remainder

theorem leaf_exact (g : Dag) (bound : Nat) (r tail : Reg) (normal : r.Normal) (s : State)
    (good : Valid g bound s) :
    Effect g bound s
      (let applied := if tail = .eps then r else thenReg r tail
       if applied = .null then s else {s with seen := insert applied s.seen})
      (attachTail (if r = .null then ∅ else {r}) tail) := by
  have seen := RustPartialDag.leaf_push r tail normal ⟨∅,s.seen⟩
  let applied := if tail = .eps then r else thenReg r tail
  rw [show (if tail = .eps then r else thenReg r tail) = applied from rfl] at seen
  change Effect g bound s (if applied = .null then s else {s with seen := insert applied s.seen}) _
  by_cases dead : applied = .null
  · rw [ite_eq_left dead]
    exact ⟨good,fun _ _ _ => Iff.rfl,by simpa only [ite_eq_left dead] using seen⟩
  · rw [ite_eq_right dead]
    refine ⟨?_,fun _ _ _ => Iff.rfl,by simpa only [ite_eq_right dead] using seen⟩
    intro ptr context within h term member
    exact Finset.mem_insert_of_mem (good ptr context within h member)

/-- Exact survivor membership, with separate epsilon and tailed tables,
and a frame for entries owned by larger active allocations. -/
theorem captured_walk_exact (g : Dag) (i : Nat) (tail : Reg) (normal : tail.Normal)
    (s : State) (good : Valid g (Address.node i).rank s) :
    Effect g (Address.node i).rank s (execute capturedWalk thenReg g i tail s)
      (attachTail (eager g i) tail) := by
  induction i using Nat.strong_induction_on generalizing tail s with
  | ind i ih =>
    rw [execute,eager]
    cases shape : g i with
    | empty => simpa only [RustPartialDag.attach_empty] using Effect.stable good
    | leaf r normalR =>
      simpa only [show capturedWalk.leafEpsTag = 1 from rfl,
        show capturedWalk.discardTag = 0 from rfl,eps_tag,null_tag] using
        leaf_exact g (Address.node i).rank r tail normalR s good
    | union left right =>
      have leftRank : (Address.node left.val).rank < (Address.node i).rank := by
        have below := left.isLt
        simp only [Address.rank]
        omega
      have rightRank : (Address.node right.val).rank < (Address.node i).rank := by
        have below := right.isLt
        simp only [Address.rank]
        omega
      have first := entered_exact g _ (.node left.val) tail s
        (execute capturedWalk thenReg g left.val tail) leftRank good
        (fun st valid => ih left.val left.isLt tail normal st valid)
      have second := entered_exact g _ (.node right.val) tail _
        (execute capturedWalk thenReg g right.val tail) rightRank first.valid
        (fun st valid => ih right.val right.isLt tail normal st valid)
      simpa only [contribution,Address.id,RustPartialDag.attach_union,
        show capturedWalk.leftFresh = true from rfl,
        show capturedWalk.rightFresh = true from rfl] using first.compose second
    | many children =>
      have groupRank : (Address.group i).rank < (Address.node i).rank := by
        simp only [Address.rank]
        omega
      have terms : contribution g (.group i) tail =
          attachTail (unionResults (children.map (fun j => eager g j.val))) tail := by
        unfold contribution Address.id
        rw [eager,shape]
      rw [show capturedWalk.groupFresh = true from rfl,← terms]
      apply entered_exact g _ (.group i) tail s _ groupRank good
      intro st valid
      rw [terms]
      apply fold_exact _ g _ tail children st valid
      intro j _ current lawful
      have childRank : (Address.node j.val).rank ≤ (Address.group i).rank := by
        have below := j.isLt
        simp only [Address.rank]
        omega
      have small : Valid g (Address.node j.val).rank current :=
        fun ptr context fits => lawful ptr context (fits.trans_le childRank)
      exact (ih j.val j.isLt tail normal current small).extend childRank lawful
    | thenAll child pending pendingNormal =>
      have checked : (if tail = .eps then pending else thenReg pending tail) = thenReg pending tail := by
        by_cases ep : tail = .eps
        · subst tail
          simp only [ite_true]
          exact (then_eps_right pending pendingNormal).symm
        · simp only [ite_eq_right ep]
      simp only [show capturedWalk.composeEpsTag = 1 from rfl,eps_tag,checked,
        show capturedWalk.thenFresh = true from rfl]
      rw [RustPartialDag.attach_compose _ _ _
        (RustPartialDag.eager_good g child.val).2 pendingNormal normal]
      have childRank : (Address.node child.val).rank < (Address.node i).rank := by
        have below := child.isLt
        simp only [Address.rank]
        omega
      exact entered_exact g _ (.node child.val) (thenReg pending tail) s _
        childRank good (fun st valid =>
          ih child.val child.isLt _ (then_normal pendingNormal normal) st valid)

theorem empty_valid (g : Dag) (bound : Nat) : Valid g bound empty := by
  intro ptr tail within found
  by_cases ep : tail = .eps <;> simp [Present,ep,empty] at found

theorem captured_survivors (g : Dag) (root : Nat) :
    (execute capturedWalk thenReg g root .eps empty).seen = eager g root := by
  have ran := captured_walk_exact g root .eps Reg.Normal.eps empty (empty_valid g _)
  have normalized := RustPartialDag.eager_good g root
  rw [ran.seen,RustPartialDag.attach_eps _ normalized.2 normalized.1]
  exact Finset.empty_union _

def flattenCalls : MatchRelD3MirOrder.FlattenCalls (Dag × Nat)
    (Finset Address) (Finset (Address × Reg)) (Finset Reg) where
  emptyEpsilon := ∅
  emptyTailed := ∅
  emptySeen := ∅
  walk := fun (g,root) tail ep tailed seen =>
    let result := execute capturedWalk thenReg g root tail ⟨ep,tailed,seen⟩
    (result.epsilon,result.tailed,result.seen)
  collect := fun seen => RustPartialDag.render seen

/-- Compose the decoded traversal, set collection, and structural sort.
The resulting vector agrees exactly with eager semantics of the same DAG. -/
theorem captured_flatten_exact (g : Dag) (root : Nat) :
    MatchRelD3MirOrder.flatten MatchRelD3MirOrder.capturedOrder flattenCalls (g,root) =
      RustPartialDag.flattenEager g root := by
  have keys := captured_survivors g root
  have noNull := (RustPartialDag.eager_good g root).1
  have canonical := RustPartialDag.render_canonical (eager g root) noNull
  change MatchRelD3MirOrder.sortSurvivors MatchRelD3MirOrder.capturedOrder
    (RustPartialDag.render (execute capturedWalk thenReg g root .eps empty).seen) =
      RustPartialDag.render (eager g root)
  rw [keys]
  apply RustLinearForm.form_unique _ _
    (MatchRelD3MirOrder.captured_sort_canonical _ canonical.1 canonical.2.2) canonical
  ext term
  rw [List.mem_toFinset,List.mem_toFinset,MatchRelD3MirOrder.sort_membership]

end RegexRel.MatchRelD3MirDag
