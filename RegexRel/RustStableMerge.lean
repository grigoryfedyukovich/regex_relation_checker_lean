module

public import RegexRel.RustInsertionSort

@[expose] public section

/-!
# Stable logical merging in both source directions

Forward merging compares the right head with the left head, taking the right
only for a strict positive answer and retaining the left on ties. Backward
merging scans both runs from their high ends and takes the right on ties.
Permutation holds for every pure Boolean predicate. Sortedness and the complete
equal-key subsequence law use sorted inputs and a strict linear-order key.
Physical scratch copying, pointers and panic unwinding are separate refinements.
-/

namespace RegexRel.RustStableMerge

universe u v
variable {T : Type u}

/-- The source `merge_up` choice, with the right argument compared first. -/
def forward (less : T → T → Bool) : List T → List T → List T
  | [], right => right
  | left, [] => left
  | left :: lefts, right :: rights =>
      if less right left then
        right :: forward less (left :: lefts) rights
      else
        left :: forward less lefts (right :: rights)
termination_by left right => left.length + right.length

@[simp] theorem forward_nil_left (less : T → T → Bool) (right : List T) :
    forward less [] right = right := by rw [forward]

@[simp] theorem forward_nil_right (less : T → T → Bool) (left : List T) :
    forward less left [] = left := by cases left <;> simp [forward]

theorem forward_cons (less : T → T → Bool) (left right : T) (lefts rights : List T) :
    forward less (left :: lefts) (right :: rights) =
      if less right left then right :: forward less (left :: lefts) rights
      else left :: forward less lefts (right :: rights) := by rw [forward]

/-- Correspondence with the separate library merge using the non-strict,
left-preferring adapter. The executable definition above does not call it. -/
theorem forward_eq_merge (less : T → T → Bool) (left right : List T) :
    forward less left right = List.merge left right (fun a b => !(less b a)) := by
  induction left generalizing right with
  | nil => simp
  | cons x xs ih =>
      induction right with
      | nil => simp
      | cons y ys ihRight =>
          cases h : less y x <;>
            simp [forward_cons, h, ih, ihRight]

theorem forward_perm (less : T → T → Bool) (left right : List T) :
    (forward less left right).Perm (left ++ right) := by
  rw [forward_eq_merge]
  exact List.merge_perm_append _

@[simp] theorem forward_length (less : T → T → Bool) (left right : List T) :
    (forward less left right).length = left.length + right.length := by
  simpa only [List.length_append] using (forward_perm less left right).length_eq

theorem forward_mem (less : T → T → Bool) (left right : List T) (value : T) :
    value ∈ forward less left right ↔ value ∈ left ∨ value ∈ right := by
  rw [(forward_perm less left right).mem_iff, List.mem_append]

/-- Reversed source `merge_down`: the right run wins equal-key ties at the
high end, so reversing the completed output restores left-before-right order. -/
def backward (less : T → T → Bool) (left right : List T) : List T :=
  (forward (fun a b => less b a) right.reverse left.reverse).reverse

@[simp] theorem backward_nil_left (less : T → T → Bool) (right : List T) :
    backward less [] right = right := by simp [backward]

@[simp] theorem backward_nil_right (less : T → T → Bool) (left : List T) :
    backward less left [] = left := by simp [backward]

theorem backward_append_singleton (less : T → T → Bool) (left right : T)
    (lefts rights : List T) :
    backward less (lefts ++ [left]) (rights ++ [right]) =
      if less right left then backward less lefts (rights ++ [right]) ++ [left]
      else backward less (lefts ++ [left]) rights ++ [right] := by
  cases h : less right left <;>
    simp [backward, List.reverse_append, forward_cons, h]

theorem backward_perm (less : T → T → Bool) (left right : List T) :
    (backward less left right).Perm (left ++ right) := by
  unfold backward
  exact (List.reverse_perm _).trans ((forward_perm _ _ _).trans
    (((List.reverse_perm right).append (List.reverse_perm left)).trans
      (List.perm_append_comm)))

@[simp] theorem backward_length (less : T → T → Bool) (left right : List T) :
    (backward less left right).length = left.length + right.length := by
  simpa only [List.length_append] using (backward_perm less left right).length_eq

theorem backward_mem (less : T → T → Bool) (left right : List T) (value : T) :
    value ∈ backward less left right ↔ value ∈ left ∨ value ∈ right := by
  rw [(backward_perm less left right).mem_iff, List.mem_append]

section Keys

variable {K : Type v} [LinearOrder K]

open RustInsertionSort (keyLess)

theorem forward_sorted (key : T → K) (left right : List T)
    (hl : left.Pairwise (fun a b => key a ≤ key b))
    (hr : right.Pairwise (fun a b => key a ≤ key b)) :
    (forward (keyLess key) left right).Pairwise (fun a b => key a ≤ key b) := by
  induction left generalizing right with
  | nil => simpa using hr
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      induction right with
      | nil => simpa using hl
      | cons y ys ihRight =>
          obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hr
          by_cases hlt : key y < key x
          · simp only [forward_cons, keyLess, hlt, decide_true, ite_true]
            apply List.pairwise_cons.mpr
            constructor
            · intro z hz
              rcases (forward_mem (keyLess key) (x :: xs) ys z).mp hz with hzx | hzy
              · rcases List.mem_cons.mp hzx with rfl | hzxs
                · exact le_of_lt hlt
                · exact le_trans (le_of_lt hlt) (hx z hzxs)
              · exact hy z hzy
            · exact ihRight hys
          · simp only [forward_cons, keyLess, hlt, decide_false, Bool.false_eq_true, ite_false]
            apply List.pairwise_cons.mpr
            constructor
            · intro z hz
              rcases (forward_mem (keyLess key) xs (y :: ys) z).mp hz with hzx | hzy
              · exact hx z hzx
              · rcases List.mem_cons.mp hzy with rfl | hzys
                · exact le_of_not_gt hlt
                · exact le_trans (le_of_not_gt hlt) (hy z hzys)
            · exact ih _ hxs hr

/-- Sortedness of the left run alone prevents a right occurrence from passing
an equal-key occurrence hidden later in the left run. -/
theorem forward_filter_key_of_left_sorted (key : T → K) (wanted : K)
    (left right : List T) (hl : left.Pairwise (fun a b => key a ≤ key b)) :
    (forward (keyLess key) left right).filter (fun x => decide (key x = wanted)) =
      left.filter (fun x => decide (key x = wanted)) ++
        right.filter (fun x => decide (key x = wanted)) := by
  induction left generalizing right with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      induction right with
      | nil => simp
      | cons y ys ihRight =>
          by_cases hlt : key y < key x
          · simp only [forward_cons, keyLess, hlt, decide_true, ite_true]
            by_cases he : key y = wanted
            · have hnil : (x :: xs).filter (fun z => decide (key z = wanted)) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro z hz
                simp only [decide_eq_true_eq]
                intro hzw
                have hxz : key x ≤ key z := by
                  rcases List.mem_cons.mp hz with rfl | hz
                  · exact le_rfl
                  · exact hx z hz
                exact (ne_of_lt (lt_of_lt_of_le hlt hxz)) (he.trans hzw.symm)
              simp [he, ihRight, hnil]
            · simp [List.filter_cons, he, ihRight]
          · simp only [forward_cons, keyLess, hlt, decide_false, Bool.false_eq_true, ite_false]
            rw [List.filter_cons, ih _ hxs]
            by_cases he : key x = wanted <;> simp [List.filter_cons, he]

theorem forward_filter_key (key : T → K) (wanted : K) (left right : List T)
    (hl : left.Pairwise (fun a b => key a ≤ key b))
    (_hr : right.Pairwise (fun a b => key a ≤ key b)) :
    (forward (keyLess key) left right).filter (fun x => decide (key x = wanted)) =
      left.filter (fun x => decide (key x = wanted)) ++
        right.filter (fun x => decide (key x = wanted)) :=
  forward_filter_key_of_left_sorted key wanted left right hl

theorem keyLess_flip (key : T → K) :
    (fun a b => keyLess key b a) = keyLess (K := OrderDual K) (fun a => OrderDual.toDual (key a)) := rfl

theorem backward_sorted (key : T → K) (left right : List T)
    (hl : left.Pairwise (fun a b => key a ≤ key b))
    (hr : right.Pairwise (fun a b => key a ≤ key b)) :
    (backward (keyLess key) left right).Pairwise (fun a b => key a ≤ key b) := by
  unfold backward
  rw [List.pairwise_reverse, keyLess_flip]
  have hrd : right.reverse.Pairwise (fun a b => OrderDual.toDual (key a) ≤ OrderDual.toDual (key b)) := by
    simpa only [List.pairwise_reverse, OrderDual.toDual_le_toDual] using hr
  have hld : left.reverse.Pairwise (fun a b => OrderDual.toDual (key a) ≤ OrderDual.toDual (key b)) := by
    simpa only [List.pairwise_reverse, OrderDual.toDual_le_toDual] using hl
  exact forward_sorted (K := OrderDual K) (fun a => OrderDual.toDual (key a)) right.reverse left.reverse hrd hld

theorem backward_filter_key (key : T → K) (wanted : K) (left right : List T)
    (hl : left.Pairwise (fun a b => key a ≤ key b))
    (hr : right.Pairwise (fun a b => key a ≤ key b)) :
    (backward (keyLess key) left right).filter (fun x => decide (key x = wanted)) =
      left.filter (fun x => decide (key x = wanted)) ++
        right.filter (fun x => decide (key x = wanted)) := by
  unfold backward
  rw [List.filter_reverse, keyLess_flip]
  have hrd : right.reverse.Pairwise (fun a b => OrderDual.toDual (key a) ≤ OrderDual.toDual (key b)) := by
    simpa only [List.pairwise_reverse, OrderDual.toDual_le_toDual] using hr
  have hld : left.reverse.Pairwise (fun a b => OrderDual.toDual (key a) ≤ OrderDual.toDual (key b)) := by
    simpa only [List.pairwise_reverse, OrderDual.toDual_le_toDual] using hl
  have h := forward_filter_key (K := OrderDual K) (fun a => OrderDual.toDual (key a))
    (OrderDual.toDual wanted) right.reverse left.reverse hrd hld
  simp only [OrderDual.toDual_inj] at h
  rw [h]
  simp only [List.reverse_append, List.filter_reverse, List.reverse_reverse]

end Keys

end RegexRel.RustStableMerge
