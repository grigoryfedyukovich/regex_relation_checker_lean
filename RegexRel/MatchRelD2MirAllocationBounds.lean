module

public import RegexRel.MatchRelD2MirCharsetBounds

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr Span)
open RustSourceCandidates (subexprs mem_subexprs_concat mem_subexprs_alt mem_subexprs_repeat)
open RustParserAnchors (eraseAnchors)
open RustOrientation.SourceReversal (reverseExpr reverseChildren)
open MatchOrient (Mode orient)

def repeatReservations (wordMax : Nat) (expression : Expr) : List Nat :=
  (subexprs expression).filterMap fun node =>
    match node with
    | .repeat _ lower _ _ => some (min wordMax (lower + 1))
    | _ => none

def peakRepeatReservation (wordMax : Nat) (expression : Expr) : Nat :=
  ((repeatReservations wordMax expression).max?).getD 0

theorem reservation_at_occurrence (wordMax : Nat) (expression body : Expr)
    (lower : Nat) (upper : Option Nat) (span : Span)
    (member : Expr.repeat body lower upper span ∈ subexprs expression) :
    min wordMax (lower + 1) ≤ peakRepeatReservation wordMax expression := by
  have included : min wordMax (lower + 1) ∈ repeatReservations wordMax expression :=
    List.mem_filterMap.mpr ⟨_, member, rfl⟩
  unfold peakRepeatReservation
  cases maximum : (repeatReservations wordMax expression).max? with
  | none =>
    have empty : repeatReservations wordMax expression = [] := List.max?_eq_none_iff.mp maximum
    simp [empty] at included
  | some high => exact (List.max?_eq_some_iff.mp maximum).2 _ included

theorem reservations_from_occurrences (reserve : Nat → Bool) (wordMax : Nat) (expression : Expr)
    (allocation : ∀ body lower upper (span : Span), Expr.repeat body lower upper span ∈ subexprs expression →
      reserve (min wordMax (lower + 1)) = true) :
    Reserved reserve wordMax expression := by
  revert allocation
  induction expression using Expr.rec
      (motive_2 := fun parts => (∀ body lower upper (span : Span),
        (∃ child ∈ parts, Expr.repeat body lower upper span ∈ subexprs child) →
          reserve (min wordMax (lower + 1)) = true) → ReservedList reserve wordMax parts) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => simp [Reserved]
  | concat parts span ih =>
    intro allocation
    rw [Reserved]
    exact ih (fun body lower upper location inChildren => allocation body lower upper location
      ((mem_subexprs_concat ..).mpr (.inr inChildren)))
  | alt parts span ih =>
    intro allocation
    rw [Reserved]
    exact ih (fun body lower upper location inChildren => allocation body lower upper location
      ((mem_subexprs_alt ..).mpr (.inr inChildren)))
  | «repeat» body lower upper span ih =>
    intro allocation
    rw [Reserved]
    exact ⟨allocation body lower upper span (RustSourceCandidates.root_mem_subexprs _),
      ih (fun nested lo hi location inside => allocation nested lo hi location
        ((mem_subexprs_repeat ..).mpr (.inr inside)))⟩
  | nil => simp [ReservedList]
  | cons head rest ihHead ihRest =>
    rename_i allocation
    rw [ReservedList]
    refine ⟨ihHead ?_, ihRest ?_⟩
    · intro body lower upper span inside
      exact allocation body lower upper span ⟨head, List.mem_cons_self, inside⟩
    · rintro body lower upper span ⟨child, member, inside⟩
      exact allocation body lower upper span ⟨child, List.mem_cons_of_mem _ member, inside⟩

/-- This per-expression budget permits zero repeat slots for an expression
    without a repetition and includes every syntactic repeat, even when
    an outer zero-count repeat discards the inner result. -/
theorem reservations_from_peak (reserve : Nat → Bool) (wordMax : Nat) (expression : Expr)
    (allocation : ∀ n ≤ peakRepeatReservation wordMax expression, reserve n = true) :
    Reserved reserve wordMax expression :=
  reservations_from_occurrences reserve wordMax expression (fun body lower upper span inside =>
    allocation _ (reservation_at_occurrence wordMax expression body lower upper span inside))

theorem child_count_le_flattened (parts : List Expr) :
    parts.length ≤ (parts.flatMap subexprs).length := by
  induction parts with
  | nil => simp
  | cons head rest ih =>
    have nonempty : 0 < (subexprs head).length :=
      List.length_pos_of_mem (RustSourceCandidates.root_mem_subexprs head)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

theorem child_subexpr_length (parts : List Expr) (child : Expr) (member : child ∈ parts) :
    (subexprs child).length ≤ (parts.flatMap subexprs).length := by
  induction parts with
  | nil => cases member
  | cons head rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp member with rfl | tail
    · omega
    · have bound := ih tail
      omega

theorem subexpr_shape_bound (root node : Expr) (inside : node ∈ subexprs root) :
    (subexprs node).length ≤ (subexprs root).length := by
  revert inside
  induction root using Expr.rec
      (motive_2 := fun parts => ∀ child ∈ parts, node ∈ subexprs child →
        (subexprs node).length ≤ (parts.flatMap subexprs).length) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ =>
    intro found
    simp only [subexprs, List.mem_singleton] at found
    subst node
    omega
  | concat parts span ih =>
    intro found
    rcases (mem_subexprs_concat ..).mp found with rfl | ⟨child, member, nested⟩
    · rfl
    · exact (ih child member nested).trans (by simp [subexprs])
  | alt parts span ih =>
    intro found
    rcases (mem_subexprs_alt ..).mp found with rfl | ⟨child, member, nested⟩
    · rfl
    · exact (ih child member nested).trans (by simp [subexprs])
  | «repeat» body lower upper span ih =>
    intro found
    rcases (mem_subexprs_repeat ..).mp found with rfl | nested
    · rfl
    · exact (ih nested).trans (by simp [subexprs])
  | nil =>
    rename_i member _
    cases member
  | cons first rest ihFirst ihRest =>
    rename_i child member nested
    rcases List.mem_cons.mp member with rfl | tail
    · exact (ihFirst nested).trans (child_subexpr_length _ _ List.mem_cons_self)
    · have bound := ihRest child tail nested
      exact bound.trans (by simp [List.flatMap_cons])

theorem erased_reversed_node_count (mode : Mode) (expression : Expr) :
    (subexprs (orient mode (eraseAnchors expression))).length = (subexprs expression).length := by
  have erased (e : Expr) : (subexprs (eraseAnchors e)).length = (subexprs e).length := by
    induction e using Expr.rec
        (motive_2 := fun xs => ((xs.map eraseAnchors).flatMap subexprs).length = (xs.flatMap subexprs).length) with
    | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => simp [eraseAnchors, subexprs]
    | concat _ _ ih | alt _ _ ih => simp [eraseAnchors, subexprs, ih]
    | «repeat» _ _ _ _ ih => simp [eraseAnchors, subexprs, ih]
    | nil => rfl
    | cons head rest ihHead ihRest => simp [List.flatMap_cons, ihHead, ihRest]
  have reversed (e : Expr) : (subexprs (reverseExpr e)).length = (subexprs e).length := by
    induction e using Expr.rec
        (motive_2 := fun xs => ((xs.map reverseExpr).flatMap subexprs).length = (xs.flatMap subexprs).length) with
    | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => simp [reverseExpr, subexprs]
    | concat parts span ih =>
      have permutation := (List.reverse_perm (parts.map reverseExpr)).flatMap_right subexprs
      simp [reverseExpr, reverseChildren_map, subexprs, permutation.length_eq, ih]
    | alt _ _ ih => simp [reverseExpr, reverseChildren_map, subexprs, ih]
    | «repeat» _ _ _ _ ih => simp [reverseExpr, subexprs, ih]
    | nil => rfl
    | cons head rest ihHead ihRest => simp [List.flatMap_cons, ihHead, ihRest]
  unfold orient
  split
  · rw [reversed, erased]
  · exact erased expression

/-- An explicit unexpanded AST node budget covers every concat or alt
    collection performed by the oriented residual converter. -/
theorem oriented_mapper_width (mode : Mode) (expression : Expr) (parts : List Expr) (span : Span)
    (node : Expr.concat parts span ∈ subexprs (orient mode (eraseAnchors expression)) ∨
      Expr.alt parts span ∈ subexprs (orient mode (eraseAnchors expression))) :
    parts.length ≤ (subexprs expression).length := by
  have state := child_count_le_flattened parts
  rcases node with concat | alt
  · have width := subexpr_shape_bound _ (.concat parts span) concat
    rw [erased_reversed_node_count] at width
    simp only [subexprs, List.length_cons] at width
    omega
  · have width := subexpr_shape_bound _ (.alt parts span) alt
    rw [erased_reversed_node_count] at width
    simp only [subexprs, List.length_cons] at width
    omega

end RegexRel.MatchRelD2MirFromExpr
