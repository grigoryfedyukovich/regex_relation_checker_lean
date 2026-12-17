module

public import RegexRel.RustScalarAbstraction
public import RegexRel.RustOwnedNormalize
public import RegexRel.RustNfaBackend
public import RegexRel.RustNfaLabelBudget

@[expose] public section

namespace RegexRel.RustSearchResourceEnvelope

open RustAstAdapter RustNfaArena RustNfaCompile

private def sumWith (weight : Expr → Nat) (items : List Expr) : Nat := (items.map weight).sum

private theorem sum_append (weight : Expr → Nat) (first second : List Expr) :
    sumWith weight (first ++ second) = sumWith weight first + sumWith weight second := by
  simp [sumWith, List.sum_append]

private theorem sum_sublist (weight : Expr → Nat) {first second : List Expr} (included : first.Sublist second) :
    sumWith weight first ≤ sumWith weight second := by
  induction included with
  | slnil => rfl
  | cons first rest prior => simp [sumWith] at prior ⊢; omega
  | cons_cons first rest prior => simp [sumWith] at prior ⊢; omega

private theorem plans_state_sum (limit : Nat) (items : List Expr) :
    (plans limit items).states = sumWith (stateCost limit) items := by
  induction items with
  | nil => simp [plans, sumWith]
  | cons head tail ih => simpa [plans, sumWith, stateCost] using ih

theorem state_cost_at_least_two (limit : Nat) (expr : Expr) : 2 ≤ stateCost limit expr := by
  induction expr using Expr.rec
      (motive_2 := fun children => children ≠ [] → 2 ≤ (plans limit children).states) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simp [stateCost, plan]
  | concat parts span ih =>
    cases parts with
    | nil => simp [stateCost, plan]
    | cons first rest => simpa only [stateCost, plan] using ih (List.cons_ne_nil _ _)
  | alt parts span ih => simp only [stateCost, plan]; omega
  | «repeat» body lo hi span ih => cases hi <;> simp only [stateCost, plan] <;> omega
  | nil => contradiction
  | cons first rest head tail =>
    have firstCost : 2 ≤ (plan limit first).states := head
    simp only [plans]
    omega

private theorem concat_child_cost (limit : Nat) (expr : Expr) :
    sumWith (stateCost limit) expr.concatChildren ≤ stateCost limit expr := by
  cases expr with
  | concat parts span =>
    cases parts
    · simp [Expr.concatChildren, sumWith, stateCost, plan]
    · simp only [Expr.concatChildren, stateCost, plan]
      rw [plans_state_sum]
  | empty span => simp [Expr.concatChildren, sumWith, stateCost, plan]
  | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ | alt _ _ | «repeat» _ _ _ _ =>
    simp [Expr.concatChildren, sumWith]

private theorem collapsed_concat_cost (limit : Nat) (span : Span) (pieces : List Expr) :
    stateCost limit (Expr.collapseConcat span pieces) = max 2 (sumWith (stateCost limit) pieces) := by
  cases pieces with
  | nil => simp [Expr.collapseConcat, stateCost, plan, sumWith]
  | cons first rest =>
    have enough : 2 ≤ sumWith (stateCost limit) (first :: rest) := by
      have head := state_cost_at_least_two limit first
      simp only [sumWith, List.map_cons, List.sum_cons]
      omega
    rw [max_eq_right enough]
    cases rest
    · simp [Expr.collapseConcat, sumWith]
    · simp only [Expr.collapseConcat, stateCost, plan, plans_state_sum]

private theorem collapsed_alt_cost (limit : Nat) (span : Span) (pieces : List Expr) :
    stateCost limit (Expr.collapseAlt span pieces) ≤ 2 + sumWith (stateCost limit) pieces := by
  cases pieces with
  | nil => simp [Expr.collapseAlt, stateCost, plan, sumWith]
  | cons first rest =>
    cases rest
    · simp [Expr.collapseAlt, sumWith]
    · simp only [Expr.collapseAlt, stateCost, plan, plans_state_sum, Nat.le_refl]

private theorem sorted_cost (limit : Nat) (le : Expr → Expr → Bool) (parts : List Expr) :
    sumWith (stateCost limit) (RustNormalization.sortDedup le Expr.sameKind parts) ≤
      sumWith (stateCost limit) parts := by
  have bounded := sum_sublist (stateCost limit)
    (RustDebugFullNormalize.dedupAdjacent_sublist Expr.sameKind (parts.mergeSort le))
  have same := ((List.mergeSort_perm parts le).map (stateCost limit)).sum_eq
  unfold RustNormalization.sortDedup
  exact bounded.trans_eq same

private theorem normalized_cost (limit : Nat) (le : Expr → Expr → Bool) (root : Expr) :
    stateCost limit (root.normalize le) ≤ stateCost limit root := by
  induction root using Expr.rec
      (motive_2 := fun parts =>
        sumWith (stateCost limit) (parts.map (Expr.normalize le)) ≤ sumWith (stateCost limit) parts ∧
        sumWith (stateCost limit) ((parts.map (Expr.normalize le)).flatMap Expr.concatChildren) ≤
          sumWith (stateCost limit) parts) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simp [Expr.normalize]
  | concat parts span ih =>
    rw [Expr.normalize, collapsed_concat_cost]
    apply max_le (state_cost_at_least_two limit (.concat parts span))
    generalize partsEq : parts = pieces at ih ⊢
    cases pieces with
    | nil => simp [sumWith, stateCost, plan]
    | cons first rest =>
      simpa only [stateCost, plan, plans_state_sum] using ih.2
  | alt branches span ih =>
    rw [Expr.normalize]
    have shrinks := (sorted_cost limit le (branches.map (Expr.normalize le))).trans ih.1
    have bounded := collapsed_alt_cost limit span (RustNormalization.sortDedup le Expr.sameKind
      (branches.map (Expr.normalize le)))
    exact bounded.trans (by
      simp only [stateCost, plan, plans_state_sum]
      exact Nat.add_le_add_left shrinks _)
  | «repeat» body lo hi span ih =>
    cases hi with
    | none =>
      simp only [Expr.normalize, stateCost, plan] at ih ⊢
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
    | some hi =>
      simp only [Expr.normalize, stateCost, plan] at ih ⊢
      apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _)
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _)
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons first rest head tail =>
    constructor
    · exact Nat.add_le_add head tail.1
    · simp only [List.map_cons, List.flatMap_cons, sum_append]
      change sumWith (stateCost limit) (first.normalize le).concatChildren +
        sumWith (stateCost limit) ((rest.map (Expr.normalize le)).flatMap Expr.concatChildren) ≤
        stateCost limit first + sumWith (stateCost limit) rest
      exact Nat.add_le_add ((concat_child_cost limit (first.normalize le)).trans head) tail.2

theorem normalize_stateCost_le (limit bytes heap : Nat) (root result : Expr)
    (nonzero : 0 < bytes)
    (admitted : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap root)
    (observed : RustOwnedNormalize.normalize bytes heap root = some result) :
    stateCost limit result ≤ stateCost limit root := by
  rw [RustOwnedNormalize.normalize_admitted bytes heap root nonzero admitted] at observed
  obtain rfl := (Option.some.inj observed).symm
  exact normalized_cost limit RustDebugFullOrder.le root

private theorem literal_state_cost (limit : Nat) (value : Scalar) (span : Span) :
    stateCost limit (.literal value span) = 2 := by
  simp [stateCost, plan]

theorem abstract_stateCost_le {n : Nat} (code : Fin n → Scalar) (lookup : Expr → Option (Fin n))
    (limit : Nat) (root : Expr) :
    stateCost limit (RustScalarAbstraction.abstractExpr code lookup root) ≤ stateCost limit root := by
  induction root using Expr.rec
      (motive_2 := fun parts =>
        sumWith (stateCost limit) (parts.map (RustScalarAbstraction.abstractExpr code lookup)) ≤
          sumWith (stateCost limit) parts) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · rw [literal_state_cost]
      exact state_cost_at_least_two _ _
    · exact le_rfl
  | concat parts span ih =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · rw [literal_state_cost]
      exact state_cost_at_least_two _ _
    · cases parts with
      | nil => exact le_rfl
      | cons first rest =>
        simpa only [RustScalarAbstraction.descend, List.map_cons, stateCost, plan, plans_state_sum] using ih
  | alt branches span ih =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · rw [literal_state_cost]
      exact state_cost_at_least_two _ _
    · simpa only [RustScalarAbstraction.descend, stateCost, plan, plans_state_sum] using Nat.add_le_add_left ih 2
  | «repeat» body lo hi span ih =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · rw [literal_state_cost]
      exact state_cost_at_least_two _ _
    · cases hi with
      | none =>
        simp only [RustScalarAbstraction.descend, stateCost, plan] at ih ⊢
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      | some hi =>
        simp only [RustScalarAbstraction.descend, stateCost, plan] at ih ⊢
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left ih _))
  | nil => exact le_rfl
  | cons first rest head tail => exact Nat.add_le_add head tail

open RustSourceCandidates (subexprs mem_subexprs_concat mem_subexprs_alt mem_subexprs_repeat)
open RustQuickSortRecursiveResourceEnvelope (altWidth maxAltWidth)

def labelWidth : Expr → Nat
  | .literal .. => 1
  | .charSet label _ => label.val.length
  | _ => 0

def maxLabelWidth (root : Expr) : Nat :=
  (subexprs root).foldr (fun node bound => max (labelWidth node) bound) 1

def NodeCheck (width intervals limit : Nat) : Expr → Prop
  | .literal .. => 1 ≤ intervals
  | .charSet label _ => label.val.length ≤ intervals ∧ labelAdmitted label = true
  | .alt branches _ => branches.length ≤ width
  | .repeat _ lo none _ => lo ≤ limit
  | .repeat _ lo (some hi) _ => lo ≤ hi ∧ hi ≤ limit
  | _ => True

def Fits (width intervals limit : Nat) (root : Expr) : Prop :=
  ∀ node ∈ subexprs root, NodeCheck width intervals limit node

section
variable {width intervals limit : Nat}

private theorem fits_concat {parts : List Expr} {span : Span} :
    Fits width intervals limit (.concat parts span) ↔
      ∀ child ∈ parts, Fits width intervals limit child := by
  constructor
  · intro h child member node inside
    exact h node (mem_subexprs_concat _ _ _ |>.mpr (.inr ⟨child, member, inside⟩))
  · intro h node member
    rcases (mem_subexprs_concat _ _ _).mp member with rfl | ⟨child, inside, nested⟩
    · trivial
    · exact h child inside node nested

private theorem fits_alt {parts : List Expr} {span : Span} :
    Fits width intervals limit (.alt parts span) ↔
      parts.length ≤ width ∧ ∀ child ∈ parts, Fits width intervals limit child := by
  constructor
  · intro h
    exact ⟨h _ (RustSourceCandidates.root_mem_subexprs _), fun child member node nested =>
      h node ((mem_subexprs_alt _ _ _).mpr (.inr ⟨child, member, nested⟩))⟩
  · rintro ⟨length, h⟩ node member
    rcases (mem_subexprs_alt _ _ _).mp member with rfl | ⟨child, inside, nested⟩
    · exact length
    · exact h child inside node nested

private theorem fits_repeat {body : Expr} {lo : Nat} {hi : Option Nat} {span : Span} :
    Fits width intervals limit (.repeat body lo hi span) ↔
      NodeCheck width intervals limit (.repeat body lo hi span) ∧ Fits width intervals limit body := by
  constructor
  · intro h
    exact ⟨h _ (RustSourceCandidates.root_mem_subexprs _),
      fun node inside => h node ((mem_subexprs_repeat _ _ _ _ _).mpr (.inr inside))⟩
  · rintro ⟨bound, h⟩ node member
    rcases (mem_subexprs_repeat _ _ _ _ _).mp member with rfl | inside
    · exact bound
    · exact h node inside

private theorem fits_empty (span : Span) : Fits width intervals limit (.empty span) := by
  simp [Fits, subexprs, NodeCheck]

private theorem fits_empty_set (span : Span) : Fits width intervals limit (.charSet emptySet span) := by
  simp [Fits, subexprs, NodeCheck, emptySet, labelAdmitted]

private theorem fits_literal (value : Scalar) (span : Span) (room : 1 ≤ intervals) :
    Fits width intervals limit (.literal value span) := by
  simpa [Fits, subexprs, NodeCheck] using room

private theorem fits_concat_children {root : Expr} (valid : Fits width intervals limit root) :
    ∀ child ∈ root.concatChildren, Fits width intervals limit child := by
  cases root with
  | empty span => simp [Expr.concatChildren]
  | concat parts span => exact fits_concat.mp valid
  | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ | alt _ _ | «repeat» _ _ _ _ =>
    simpa only [Expr.concatChildren, List.mem_singleton, forall_eq] using valid

private theorem fits_collapse_concat (span : Span) (parts : List Expr)
    (valid : ∀ child ∈ parts, Fits width intervals limit child) :
    Fits width intervals limit (Expr.collapseConcat span parts) := by
  cases parts with
  | nil => exact fits_empty span
  | cons head tail =>
    cases tail with
    | nil => exact valid head (List.mem_cons_self ..)
    | cons next rest => exact fits_concat.mpr valid

private theorem fits_collapse_alt (span : Span) (parts : List Expr) (size : parts.length ≤ width)
    (valid : ∀ child ∈ parts, Fits width intervals limit child) :
    Fits width intervals limit (Expr.collapseAlt span parts) := by
  cases parts with
  | nil => exact fits_empty_set span
  | cons head tail =>
    cases tail with
    | nil => exact valid head (List.mem_cons_self ..)
    | cons next rest => exact fits_alt.mpr ⟨size, valid⟩

theorem normalize_fits (le : Expr → Expr → Bool) (root : Expr)
    (valid : Fits width intervals limit root) : Fits width intervals limit (root.normalize le) := by
  induction root using Expr.rec
      (motive_2 := fun parts =>
        (∀ child ∈ parts, Fits width intervals limit child) →
          (∀ child ∈ parts.map (Expr.normalize le), Fits width intervals limit child)) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simpa [Expr.normalize] using valid
  | concat parts span ih =>
    rw [Expr.normalize]
    apply fits_collapse_concat
    intro child member
    obtain ⟨parent, normalized, inside⟩ := List.mem_flatMap.mp member
    exact fits_concat_children (ih (fits_concat.mp valid) parent normalized) child inside
  | alt parts span ih =>
    obtain ⟨before, children⟩ := fits_alt.mp valid
    rw [Expr.normalize]
    have sorted := RustDebugFullNormalize.dedupAdjacent_sublist Expr.sameKind ((parts.map (Expr.normalize le)).mergeSort le)
    have permutation := List.mergeSort_perm (parts.map (Expr.normalize le)) le
    apply fits_collapse_alt
    · exact sorted.length_le.trans (by simpa [permutation.length_eq] using before)
    · intro child included
      exact ih children child (permutation.mem_iff.mp (sorted.subset included))
  | «repeat» body lo hi span ih =>
    obtain ⟨bound, inside⟩ := fits_repeat.mp valid
    rw [Expr.normalize]
    apply fits_repeat.mpr
    exact ⟨by cases hi <;> exact bound, ih inside⟩
  | nil =>
    rename_i member
    cases member
  | cons first rest head tail =>
    rename_i before child member
    simp only [List.map_cons, List.mem_cons] at member
    rcases member with rfl | member
    · exact head (before first (List.mem_cons_self ..))
    · exact tail (fun node inside => before node (List.mem_cons_of_mem _ inside)) child member

theorem abstract_fits {n : Nat} (code : Fin n → Scalar) (lookup : Expr → Option (Fin n))
    (room : 1 ≤ intervals) (root : Expr) (valid : Fits width intervals limit root) :
    Fits width intervals limit (RustScalarAbstraction.abstractExpr code lookup root) := by
  induction root using Expr.rec
    (motive_2 := fun parts =>
      (∀ child ∈ parts, Fits width intervals limit child) →
        (∀ child ∈ parts.map (RustScalarAbstraction.abstractExpr code lookup), Fits width intervals limit child)) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · exact fits_literal _ _ room
    · exact valid
  | concat parts span ih =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · exact fits_literal _ _ room
    · exact fits_concat.mpr (ih (fits_concat.mp valid))
  | alt parts span ih =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · exact fits_literal _ _ room
    · obtain ⟨size, children⟩ := fits_alt.mp valid
      exact fits_alt.mpr ⟨by simpa using size, ih children⟩
  | «repeat» body lo hi span ih =>
    rw [RustScalarAbstraction.abstractExpr_shape]
    split
    · exact fits_literal _ _ room
    · obtain ⟨bound, inside⟩ := fits_repeat.mp valid
      exact fits_repeat.mpr ⟨by cases hi <;> exact bound, ih inside⟩
  | nil =>
    rename_i member
    cases member
  | cons first rest head tail =>
    rename_i before child member
    simp only [List.map_cons, List.mem_cons] at member
    rcases member with rfl | member
    · exact head (before first (List.mem_cons_self ..))
    · exact tail (fun node inside => before node (List.mem_cons_of_mem _ inside)) child member

theorem fits_implies_admitted (root : Expr) (valid : Fits width intervals limit root) :
    SourceAdmissible limit root := by
  induction root using Expr.rec
    (motive_2 := fun parts => (∀ child ∈ parts, Fits width intervals limit child) →
      (plans limit parts).admitted = true) with
  | empty _ | literal _ _ | anchorStart _ | anchorEnd _ =>
    simp [SourceAdmissible, plan]
  | charSet label span =>
    have bound : NodeCheck width intervals limit (.charSet label span) := valid _ (by simp)
    simpa [SourceAdmissible, plan] using bound.2
  | concat parts span ih =>
    cases parts with
    | nil => simp [SourceAdmissible, plan]
    | cons head tail => simpa [SourceAdmissible, plan] using ih (fits_concat.mp valid)
  | alt parts span ih => simpa [SourceAdmissible, plan] using ih (fits_alt.mp valid).2
  | «repeat» body lo hi span ih =>
    obtain ⟨bound, inside⟩ := fits_repeat.mp valid
    have child := ih inside
    cases hi <;> simpa [SourceAdmissible, plan, NodeCheck] using And.intro child bound
  | nil => simp [plans]
  | cons first rest head tail =>
    rename_i h
    simp only [plans, Bool.and_eq_true]
    exact ⟨head (h first (List.mem_cons_self ..)), tail (fun node inside => h node (List.mem_cons_of_mem _ inside))⟩

end

private theorem node_admitted (limit : Nat) (root : Expr) (valid : SourceAdmissible limit root) :
    ∀ node ∈ subexprs root, SourceAdmissible limit node := by
  induction root using Expr.rec
    (motive_2 := fun children => (plans limit children).admitted = true →
      ∀ child ∈ children, ∀ node ∈ subexprs child, SourceAdmissible limit node) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    simpa [subexprs] using valid
  | concat parts span ih =>
    intro node member
    rcases (mem_subexprs_concat _ _ _).mp member with rfl | ⟨child, inside, nested⟩
    · exact valid
    · have all : (plans limit parts).admitted = true := by
        cases parts <;> simp_all [SourceAdmissible, plan, plans]
      exact ih all child inside node nested
  | alt parts span ih =>
    intro node member
    rcases (mem_subexprs_alt _ _ _).mp member with rfl | ⟨child, inside, nested⟩
    · exact valid
    · exact ih (by simpa [SourceAdmissible, plan] using valid) child inside node nested
  | «repeat» body lo hi span ih =>
    intro node member
    rcases (mem_subexprs_repeat _ _ _ _ _).mp member with rfl | nested
    · exact valid
    · have child : SourceAdmissible limit body := by
        cases hi <;> simp_all [SourceAdmissible, plan]
      exact ih child node nested
  | nil =>
    rename_i _ _ childMember _ _
    cases childMember
  | cons first rest head tail =>
    rename_i admitted child member node nested
    have all : (plan limit first).admitted = true ∧ (plans limit rest).admitted = true := by
      simpa only [plans, Bool.and_eq_true] using admitted
    rcases List.mem_cons.mp member with rfl | old
    · exact head all.1 node nested
    · exact tail all.2 child old node nested

private theorem weight_le_foldMax (weight : Expr → Nat) (nodes : List Expr) (floor : Nat)
    (node : Expr) (member : node ∈ nodes) :
    weight node ≤ nodes.foldr (fun current bound => max (weight current) bound) floor := by
  induction nodes with
  | nil => cases member
  | cons first rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | old
    · exact Nat.le_max_left _ _
    · exact (ih old).trans (Nat.le_max_right _ _)

private theorem foldMax_le (weight : Expr → Nat) (nodes : List Expr) (floor bound : Nat)
    (base : floor ≤ bound) (each : ∀ node ∈ nodes, weight node ≤ bound) :
    nodes.foldr (fun current bound => max (weight current) bound) floor ≤ bound := by
  induction nodes with
  | nil => exact base
  | cons first rest ih =>
    exact max_le (each first (List.mem_cons_self ..)) (ih (fun node old => each node (List.mem_cons_of_mem _ old)))

theorem label_floor (root : Expr) : 1 ≤ maxLabelWidth root := by
  unfold maxLabelWidth
  induction subexprs root with
  | nil => exact le_rfl
  | cons first rest ih => exact ih.trans (Nat.le_max_right _ _)

theorem input_fits (limit : Nat) (root : Expr) (valid : SourceAdmissible limit root) :
    Fits (maxAltWidth root) (maxLabelWidth root) limit root := by
  intro node member
  have width := weight_le_foldMax altWidth _ 0 node member
  have label := weight_le_foldMax labelWidth _ 1 node member
  have validNode := node_admitted limit root valid node member
  cases node with
  | literal _ _ => exact label_floor _
  | charSet set span => exact ⟨label, by simpa [SourceAdmissible, plan] using validNode⟩
  | alt parts span => exact width
  | «repeat» body lo hi span =>
    cases hi
    · simp [SourceAdmissible, plan] at validNode
      exact validNode.2
    · simp [SourceAdmissible, plan] at validNode
      exact validNode.2
  | empty _ | concat _ _ | anchorStart _ | anchorEnd _ => trivial

theorem fits_maxima {width intervals limit : Nat} (root : Expr) (fits : Fits width intervals limit root)
    (room : 1 ≤ intervals) : maxAltWidth root ≤ width ∧ maxLabelWidth root ≤ intervals := by
  refine ⟨foldMax_le _ _ _ _ (Nat.zero_le _) ?_, foldMax_le _ _ _ _ room ?_⟩
  · intro node member
    have bound := fits node member
    cases node <;> simp [altWidth, NodeCheck] at bound ⊢
    all_goals assumption
  · intro node member
    have bound := fits node member
    cases node <;> simp [labelWidth, NodeCheck] at bound ⊢ <;> first | exact room | exact bound.1

theorem admissible_transforms (limit bytes heap : Nat) (root normalized : Expr)
    (nonzero : 0 < bytes) (space : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap root)
    (normal : RustOwnedNormalize.normalize bytes heap root = some normalized)
    (valid : SourceAdmissible limit root) :
    SourceAdmissible limit normalized ∧ maxAltWidth normalized ≤ maxAltWidth root ∧
      maxLabelWidth normalized ≤ maxLabelWidth root ∧
      ∀ {n : Nat} (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)),
        let abstract := RustScalarAbstraction.abstractExpr code lookup normalized
        SourceAdmissible limit abstract ∧ maxAltWidth abstract ≤ maxAltWidth root ∧
          maxLabelWidth abstract ≤ maxLabelWidth root := by
  rw [RustOwnedNormalize.normalize_admitted bytes heap root nonzero space] at normal
  obtain rfl := (Option.some.inj normal).symm
  have norm := normalize_fits RustDebugFullOrder.le root (input_fits limit root valid)
  refine ⟨fits_implies_admitted _ norm, (fits_maxima _ norm (label_floor _)).1,
    (fits_maxima _ norm (label_floor _)).2, ?_⟩
  intro n code lookup
  have transformed := abstract_fits code lookup (label_floor root) _ norm
  exact ⟨fits_implies_admitted _ transformed, (fits_maxima _ transformed (label_floor _)).1,
    (fits_maxima _ transformed (label_floor _)).2⟩

/-- The construction arena remains sized for both inputs independently.
The later search keeps both NFAs resident, sharing its queue and witness budget. -/
def arenaResources (limit : Nat) (left right : Expr) : Resources :=
  let states := max (stateCost limit left) (stateCost limit right)
  ⟨states, 2 * states, limit⟩

theorem all_construction_calls_admitted (limit bytes heap : Nat) (left right root normalized : Expr)
    (selected : root = left ∨ root = right)
    (word : max (stateCost limit left) (stateCost limit right) ≤ limit)
    (nonzero : 0 < bytes) (space : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap root)
    (normal : RustOwnedNormalize.normalize bytes heap root = some normalized)
    (valid : SourceAdmissible limit root) :
    let resources := arenaResources limit left right
    (SourceAdmissible limit root ∧ BuildEnvelope resources [] root) ∧
    (SourceAdmissible limit normalized ∧ BuildEnvelope resources [] normalized) ∧
    ∀ {n : Nat} (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)),
      let abstract := RustScalarAbstraction.abstractExpr code lookup normalized
      SourceAdmissible limit abstract ∧ BuildEnvelope resources [] abstract := by
  let cap := max (stateCost limit left) (stateCost limit right)
  have rootFits : stateCost limit root ≤ cap := by
    rcases selected with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have fromBound (expr : Expr) (states : stateCost limit expr ≤ cap) :
      BuildEnvelope (arenaResources limit left right) [] expr := by
    have edges := (uniform_edge_bound limit expr).trans (Nat.mul_le_mul_left 2 states)
    simpa [BuildEnvelope, arenaResources, edgeCount, cap] using
      And.intro states (And.intro (states.trans word) edges)
  have admitted := admissible_transforms limit bytes heap root normalized nonzero space normal valid
  have normalizedBound := (normalize_stateCost_le limit bytes heap root normalized nonzero space normal).trans rootFits
  refine ⟨⟨valid, fromBound root rootFits⟩, ⟨admitted.1, fromBound normalized normalizedBound⟩, ?_⟩
  intro n code lookup
  exact ⟨(admitted.2.2.2 code lookup).1, fromBound _ ((abstract_stateCost_le code lookup limit normalized).trans normalizedBound)⟩

theorem fits_label_budget {width intervals limit : Nat} (root : Expr)
    (fits : Fits width intervals limit root) (room : 1 ≤ intervals) :
    RustNfaLabelBudget.Covers intervals root :=
  ⟨room, fun label span belongs => (fits (.charSet label span) belongs).1⟩

structure Reservation where
  arena : Resources
  labelWidth : Nat
  closureSlots : Nat
  representativeSlots : Nat
  queueEntries : Nat
  storedStateSlots : Nat
  witnessScalars : Nat
  transitions : Nat
  clockObservations : Nat

def reserve (limit cap : Nat) (left right : Expr) : Reservation :=
  let arena := arenaResources limit left right
  let labelWidth := max (maxLabelWidth left) (maxLabelWidth right)
  let closure := 2 * arena.stateSlots
  let representatives := 2 + 2 * (labelWidth * (2 * arena.edgeSlots))
  ⟨arena, labelWidth, closure, representatives, cap, cap * closure, cap,
    cap * representatives, cap * (representatives + 1)⟩

structure Budget where
  word : Nat
  closureSlots : Nat
  representativeSlots : Nat
  queueEntries : Nat
  storedStateSlots : Nat
  witnessScalars : Nat
  clockObservations : Nat

def Budget.admits (budget : Budget) (reservation : Reservation) : Prop :=
  reservation.closureSlots ≤ budget.closureSlots ∧
  reservation.representativeSlots ≤ budget.representativeSlots ∧
  reservation.queueEntries ≤ budget.queueEntries ∧
  reservation.storedStateSlots ≤ budget.storedStateSlots ∧
  reservation.witnessScalars ≤ budget.witnessScalars ∧
  reservation.transitions ≤ budget.word ∧
  reservation.clockObservations ≤ budget.clockObservations

open RustSearchMachine (Query Profile)

theorem pair_reserve (limit cap : Nat) (left right : Expr) (kind : RustSearchMachine.ProductQuery)
    (first second : Nfa) (firstWF : NfaWF (arenaResources limit left right) first)
    (secondWF : NfaWF (arenaResources limit left right) second)
    (firstLabels : RustNfaLabelBudget.Fits (reserve limit cap left right).labelWidth first.states)
    (secondLabels : RustNfaLabelBudget.Fits (reserve limit cap left right).labelWidth second.states) :
    RustSearchResources.fanout (Query.product kind first second) ≤
      (reserve limit cap left right).representativeSlots := by
  let env := reserve limit cap left right
  have a := RustNfaLabelBudget.arena_intervals env.labelWidth first.states firstLabels
  have b := RustNfaLabelBudget.arena_intervals env.labelWidth second.states secondLabels
  have edge := Nat.add_le_add firstWF.toArenaWF.edgeSlots secondWF.toArenaWF.edgeSlots
  change edgeCount first.states + edgeCount second.states ≤ env.arena.edgeSlots + env.arena.edgeSlots at edge
  have both := Nat.mul_le_mul_left env.labelWidth edge
  rw [Nat.mul_add, ← Nat.two_mul env.arena.edgeSlots] at both
  change 2 + 2 * (RustNfaOutgoing.intervals (RustNfaOutgoing.labels first.states) +
    RustNfaOutgoing.intervals (RustNfaOutgoing.labels second.states)) ≤
    2 + 2 * (env.labelWidth * (2 * env.arena.edgeSlots))
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.add_le_add a b).trans both)) _

theorem bounded_pair_call (limit cap deadline : Nat) (left right first second : Expr)
    (kind : RustSearchMachine.ProductQuery) (budget : Budget) (clock : RustSearchExpand.ObservationSupply)
    (positive : 0 < cap) (room : budget.admits (reserve limit cap left right))
    (firstOK : SourceAdmissible limit first) (secondOK : SourceAdmissible limit second)
    (firstRoom : BuildEnvelope (arenaResources limit left right) [] first)
    (secondRoom : BuildEnvelope (arenaResources limit left right) [] second)
    (firstLabels : RustNfaLabelBudget.Covers (reserve limit cap left right).labelWidth first)
    (secondLabels : RustNfaLabelBudget.Covers (reserve limit cap left right).labelWidth second) :
    ∃ a b, RustNfaBackend.compile (arenaResources limit left right) first = some a ∧
      RustNfaBackend.compile (arenaResources limit left right) second = some b ∧
      ∃ report, RustSearchDriver.run (query := .product kind a.nfa b.nfa) (a.side, b.side)
          cap deadline clock = some report ∧
        RustSearchDriver.StoreSafe (query := .product kind a.nfa b.nfa) (a.side, b.side) cap report := by
  let resources := arenaResources limit left right
  obtain ⟨a, leftBuilt, _⟩ := RustNfaBackend.compile_admitted resources first firstOK firstRoom
  obtain ⟨b, rightBuilt, _⟩ := RustNfaBackend.compile_admitted resources second secondOK secondRoom
  have compiled {expr : Expr} {result : RustNfaBackend.Compiled}
      (ran : RustNfaBackend.compile resources expr = some result)
      (labels : RustNfaLabelBudget.Covers (reserve limit cap left right).labelWidth expr) :
      NfaWF resources result.nfa ∧ RustNfaLabelBudget.Fits (reserve limit cap left right).labelWidth result.nfa.states := by
    unfold RustNfaBackend.compile at ran
    obtain ⟨nfa, built, output⟩ := Option.bind_eq_some_iff.mp ran
    split at output
    next checked =>
      cases output
      exact ⟨(checkNfa_iff _ _).mp checked, RustNfaLabelBudget.from_expr_labels _ labels built⟩
    next _ => contradiction
  have aOK := compiled leftBuilt firstLabels
  have bOK := compiled rightBuilt secondLabels
  have fan := pair_reserve limit cap left right kind a.nfa b.nfa aOK.1 bOK.1 aOK.2 bOK.2
  let query := Query.product kind a.nfa b.nfa
  let profile : Profile query := (a.side, b.side)
  have arithmetic : cap * (reserve limit cap left right).representativeSlots ≤ budget.word :=
    room.2.2.2.2.2.1
  obtain ⟨report, ran, safe⟩ := RustSearchDriver.run_admitted (query := query) profile cap deadline
    (reserve limit cap left right).representativeSlots budget.word clock positive arithmetic
    (fun key labels valid read => (RustSearchResources.outgoing_bound query key labels valid read).trans fan)
  exact ⟨a, b, leftBuilt, rightBuilt, report, ran, safe⟩

inductive ActualCall (bytes heap : Nat) (original : Expr) : Expr → Prop where
  | original : ActualCall bytes heap original original
  | normalized (result : Expr) :
      RustOwnedNormalize.normalize bytes heap original = some result →
      ActualCall bytes heap original result
  | abstract {n : Nat} (result : Expr) (code : Fin n → Scalar) (lookup : Expr → Option (Fin n)) :
      RustOwnedNormalize.normalize bytes heap original = some result →
      ActualCall bytes heap original (RustScalarAbstraction.abstractExpr code lookup result)

private theorem one_call (limit cap bytes heap : Nat) (left right root expr : Expr)
    (chosen : root = left ∨ root = right)
    (word : max (stateCost limit left) (stateCost limit right) ≤ limit)
    (nonzero : 0 < bytes) (heapRoom : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap root)
    (valid : SourceAdmissible limit root)
    (called : ActualCall bytes heap root expr) :
    SourceAdmissible limit expr ∧ BuildEnvelope (arenaResources limit left right) [] expr ∧
      RustNfaLabelBudget.Covers (reserve limit cap left right).labelWidth expr := by
  have shared : maxLabelWidth root ≤ (reserve limit cap left right).labelWidth := by
    rcases chosen with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have labelsOf (tree : Expr) (labels : maxLabelWidth tree ≤ maxLabelWidth root)
      (admitted : SourceAdmissible limit tree) :
      RustNfaLabelBudget.Covers (reserve limit cap left right).labelWidth tree := by
    obtain ⟨one, items⟩ := fits_label_budget tree (input_fits limit tree admitted) (label_floor tree)
    exact ⟨one.trans (labels.trans shared), fun label span member => (items label span member).trans (labels.trans shared)⟩
  cases called with
  | original =>
    let norm := root.normalize RustDebugFullOrder.le
    have eq : RustOwnedNormalize.normalize bytes heap root = some norm :=
      RustOwnedNormalize.normalize_admitted bytes heap root nonzero heapRoom
    obtain ⟨originalReady, _⟩ :=
      all_construction_calls_admitted limit bytes heap left right root norm chosen word nonzero heapRoom eq valid
    exact ⟨originalReady.1, originalReady.2, labelsOf root le_rfl originalReady.1⟩
  | normalized result observed =>
    obtain ⟨_, ready, _⟩ :=
      all_construction_calls_admitted limit bytes heap left right root expr chosen word nonzero heapRoom observed valid
    have preservation := admissible_transforms limit bytes heap root expr nonzero heapRoom observed valid
    exact ⟨ready.1, ready.2, labelsOf expr preservation.2.2.1 ready.1⟩
  | abstract result code lookup observed =>
    obtain ⟨_, _, ready⟩ :=
      all_construction_calls_admitted limit bytes heap left right root result chosen word nonzero heapRoom observed valid
    have preservation := admissible_transforms limit bytes heap root result nonzero heapRoom observed valid
    exact ⟨(ready code lookup).1, (ready code lookup).2,
      labelsOf _ (preservation.2.2.2 code lookup).2.2 (ready code lookup).1⟩

theorem all_calls_admitted (limit cap deadline bytes heap : Nat) (left right first second : Expr)
    (kind : RustSearchMachine.ProductQuery) (budget : Budget) (clock : RustSearchExpand.ObservationSupply)
    (positive : 0 < cap) (elementWidth : 0 < bytes)
    (word : max (stateCost limit left) (stateCost limit right) ≤ limit)
    (room : budget.admits (reserve limit cap left right))
    (leftSource : SourceAdmissible limit left) (rightSource : SourceAdmissible limit right)
    (leftSort : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap left)
    (rightSort : RustQuickSortRecursiveResourceEnvelope.CapacityEnvelope heap right)
    (leftCall : ActualCall bytes heap left first) (rightCall : ActualCall bytes heap right second) :
    ∃ a b, RustNfaBackend.compile (arenaResources limit left right) first = some a ∧
      RustNfaBackend.compile (arenaResources limit left right) second = some b ∧
      ∃ report, RustSearchDriver.run (query := .product kind a.nfa b.nfa) (a.side, b.side)
          cap deadline clock = some report ∧
        RustSearchDriver.StoreSafe (query := .product kind a.nfa b.nfa) (a.side, b.side) cap report := by
  obtain ⟨a, b, c⟩ := one_call limit cap bytes heap left right left first (.inl rfl) word elementWidth
    leftSort leftSource leftCall
  obtain ⟨x, y, z⟩ := one_call limit cap bytes heap left right right second (.inr rfl) word elementWidth
    rightSort rightSource rightCall
  exact bounded_pair_call limit cap deadline left right first second kind budget clock positive room a x b y c z

namespace Controls

open RustNfaCompile.Controls (literalA span)

def concatWithNarrowAlternatives : Expr := .concat (List.replicate 5 (.alt [literalA] span)) span

theorem concat_width_tracks_alternatives_only :
    maxAltWidth concatWithNarrowAlternatives = 1 ∧ stateCost 100 concatWithNarrowAlternatives = 20 :=
  ⟨by simp [maxAltWidth, concatWithNarrowAlternatives, subexprs, altWidth, literalA],
    by simp [concatWithNarrowAlternatives, stateCost, plan, plans, literalA]⟩

theorem large_repeat_can_fail_word_room :
    stateCost 100 (.repeat literalA 100 (some 100) span) > 100 := by
  simp [stateCost, plan, literalA]

theorem marker_can_add_labeled_edges_at_equal_state_cost :
    let empty := Expr.charSet emptySet span
    let mark := RustScalarAbstraction.abstractExpr
      (fun _ : Fin 1 => RustNfaBuilderAtoms.Controls.letter) (fun _ => some 0) empty
    stateCost 100 mark = stateCost 100 empty ∧ edgeCost 100 empty < edgeCost 100 mark := by
  simp [RustScalarAbstraction.abstractExpr_shape, stateCost, edgeCost, plan, emptySet]

theorem duplicates_shrink_normalized_alternative :
    maxAltWidth ((Expr.alt [literalA, literalA] span).normalize RustDebugFullOrder.le) = 0 := by
  have permutation := List.mergeSort_perm [literalA, literalA] RustDebugFullOrder.le
  have sorted : [literalA, literalA].mergeSort RustDebugFullOrder.le = [literalA, literalA] := by
    generalize sortedEq : [literalA, literalA].mergeSort RustDebugFullOrder.le = items at permutation ⊢
    have length := permutation.length_eq
    have only (item : Expr) (member : item ∈ items) : item = literalA := by
      simpa using permutation.mem_iff.mp member
    cases items with
    | nil => simp at length
    | cons first tail =>
      have firstValue := only first (List.mem_cons_self ..)
      cases tail with
      | nil => simp at length
      | cons second rest =>
        have secondValue := only second (by simp)
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
        simp [firstValue, secondValue, empty]
  have atom : literalA.normalize RustDebugFullOrder.le = literalA := by
    simp [literalA, Expr.normalize]
  rw [Expr.normalize]
  simp only [List.map_cons, List.map_nil, atom, RustNormalization.sortDedup, sorted]
  simp [RustNormalization.dedupAdjacent, RustNormalization.dedupTail, Expr.collapseAlt,
    maxAltWidth, altWidth, subexprs, literalA, RustDebugKindRepresentatives.sameKind_refl]

end Controls

end RegexRel.RustSearchResourceEnvelope
