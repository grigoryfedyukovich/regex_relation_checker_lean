module

public import RegexRel.CegarAbstraction

@[expose] public section

/-!
# Executable freshness guards and literal support

The corrected Rust driver checks both original trees before normalization and
before replacing any subtree. This file isolates that check's mathematical
contract. A successful guard means every original literal/class rejects every
allocated marker code. The Lean normalizer and abstraction only discard or
duplicate original classes, so the same check protects all later refinement rounds,
including descendants hidden by an earlier replacement.

Classes are interpreted by `test`; this includes singleton literals and interval
classes, and does not assume that public ASTs obey the configured alphabet.
Marker allocation injectivity is a separate obligation: freshness alone does
not distinguish two markers with the same code. Rust's repaired empty
alternation normalizes to an empty class (which rejects every marker), whereas
the Lean normalizer uses `.zero`; the source representation bridge is separate.
-/

namespace RegexRel.CegarFreshness

open CegarAbstraction

universe u v w
variable {C : Type u} {α : Type v} {M : Type w}

/-- All class occurrences, including descendants of later abstraction targets. -/
def atoms : Regex C → List C
  | .zero | .eps => []
  | .atom c => [c]
  | .alt left right | .concat left right => atoms left ++ atoms right
  | .star body => atoms body

/-- Original classes still exposed in a mixed literal/marker expression. -/
def literalAtoms : Regex (Sum C M) → List C
  | .zero | .eps | .atom (.inr _) => []
  | .atom (.inl c) => [c]
  | .alt left right | .concat left right => literalAtoms left ++ literalAtoms right
  | .star body => literalAtoms body

/-- Recursive check that a single symbol is rejected by every original class. -/
def rejectsSymbol (test : C → α → Bool) (a : α) : Regex C → Bool
  | .zero | .eps => true
  | .atom c => !(test c a)
  | .alt left right | .concat left right =>
      rejectsSymbol test a left && rejectsSymbol test a right
  | .star body => rejectsSymbol test a body

theorem rejectsSymbol_iff (test : C → α → Bool) (a : α) (r : Regex C) :
    rejectsSymbol test a r = true ↔ ∀ c ∈ atoms r, test c a = false := by
  induction r <;> simp_all [rejectsSymbol, atoms, List.mem_append, or_imp,
    forall_and]

/-- Recursive guard over the entire original tree and the entire allocated pool. -/
def freshGuard (pool : List (Regex C)) (test : C → α → Bool)
    (encode : Marker pool → α) : Regex C → Bool
  | .zero | .eps => true
  | .atom c => (List.finRange pool.length).all (fun marker => !(test c (encode marker)))
  | .alt left right | .concat left right =>
      freshGuard pool test encode left && freshGuard pool test encode right
  | .star body => freshGuard pool test encode body

theorem freshGuard_iff (pool : List (Regex C)) (test : C → α → Bool)
    (encode : Marker pool → α) (r : Regex C) :
    freshGuard pool test encode r = true ↔
      ∀ c ∈ atoms r, ∀ marker, test c (encode marker) = false := by
  induction r <;> simp_all [freshGuard, atoms, List.all_eq_true,
    List.mem_append, or_imp, forall_and]

/-- The node-first guard equals checking each allocated code against the tree. -/
theorem freshGuard_eq_all_rejectsSymbol (pool : List (Regex C))
    (test : C → α → Bool) (encode : Marker pool → α) (r : Regex C) :
    freshGuard pool test encode r =
      (List.finRange pool.length).all (fun marker => rejectsSymbol test (encode marker) r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [freshGuard_iff, List.all_eq_true, rejectsSymbol_iff,
    List.mem_finRange, forall_true_left]
  constructor
  · intro h marker c hc
    exact h c hc marker
  · intro h c hc marker
    exact h marker c hc

/-- Abstraction can hide classes, but it cannot invent a new original class. -/
theorem literalAtoms_abstract_subset [DecidableEq C] (pool : List (Regex C))
    (active : Finset (Marker pool)) (r : Regex C) :
    ∀ c ∈ literalAtoms (abstract pool active r), c ∈ atoms r := by
  induction r with
  | zero =>
      cases h : findMarker pool active .zero <;>
        simp [abstract, h, literalAtoms]
  | eps =>
      cases h : findMarker pool active .eps <;>
        simp [abstract, h, literalAtoms]
  | atom d =>
      cases h : findMarker pool active (.atom d) <;>
        simp [abstract, h, literalAtoms, atoms]
  | alt left right ihl ihr =>
      cases h : findMarker pool active (.alt left right) with
      | some marker => simp [abstract, h, literalAtoms]
      | none =>
          rw [abstract, h]
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (ihl c hc)
          · exact List.mem_append_right _ (ihr c hc)
  | concat left right ihl ihr =>
      cases h : findMarker pool active (.concat left right) with
      | some marker => simp [abstract, h, literalAtoms]
      | none =>
          rw [abstract, h]
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact List.mem_append_left _ (ihl c hc)
          · exact List.mem_append_right _ (ihr c hc)
  | star body ih =>
      cases h : findMarker pool active (.star body) with
      | some marker => simp [abstract, h, literalAtoms]
      | none => rw [abstract, h]; exact ih

/-- One successful original-tree check protects every active subset, including
after refinement has exposed previously hidden literal classes. -/
theorem freshGuard_abstract_literals [DecidableEq C] (pool : List (Regex C))
    (test : C → α → Bool) (encode : Marker pool → α) (r : Regex C)
    (h : freshGuard pool test encode r = true) (active : Finset (Marker pool)) :
    ∀ c ∈ literalAtoms (abstract pool active r), ∀ marker,
      test c (encode marker) = false := by
  intro c hc marker
  exact (freshGuard_iff pool test encode r).mp h c
    (literalAtoms_abstract_subset pool active r c hc) marker

/-- Every mixed atom belongs to exactly the expected support component. -/
theorem inl_mem_atoms_iff (r : Regex (Sum C M)) (c : C) :
    Sum.inl c ∈ atoms r ↔ c ∈ literalAtoms r := by
  induction r with
  | zero | eps => simp [atoms, literalAtoms]
  | atom atom => cases atom <;> simp [atoms, literalAtoms]
  | alt left right ihl ihr | concat left right ihl ihr =>
      simp [atoms, literalAtoms, ihl, ihr]
  | star body ih => exact ih

/-! ## The public n-ary AST and its executable normalizer -/

def publicAtoms : PublicAst C → List C
  | .empty => []
  | .atom c => [c]
  | .alt branches | .concat branches => branches.flatMap publicAtoms
  | .repeat body _ _ => publicAtoms body

mutual
  /-- This has the corrected driver's tree-first structure: leaves check every
  allocated marker; n-ary nodes check every child; repetitions check their body. -/
  def publicFreshGuard (pool : List (Regex C)) (test : C → α → Bool)
      (encode : Marker pool → α) : PublicAst C → Bool
    | .empty => true
    | .atom c => (List.finRange pool.length).all (fun marker => !(test c (encode marker)))
    | .alt branches | .concat branches => publicFreshGuardList pool test encode branches
    | .repeat body _ _ => publicFreshGuard pool test encode body
  termination_by r => sizeOf r
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- Ordered traversal of the children of a public n-ary node. -/
  def publicFreshGuardList (pool : List (Regex C)) (test : C → α → Bool)
      (encode : Marker pool → α) : List (PublicAst C) → Bool
    | [] => true
    | r :: rs => publicFreshGuard pool test encode r && publicFreshGuardList pool test encode rs
  termination_by rs => sizeOf rs
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

theorem publicFreshGuard_iff (pool : List (Regex C)) (test : C → α → Bool)
    (encode : Marker pool → α) (r : PublicAst C) :
    publicFreshGuard pool test encode r = true ↔
      ∀ c ∈ publicAtoms r, ∀ marker, test c (encode marker) = false := by
  induction r using PublicAst.rec
      (motive_2 := fun rs =>
        publicFreshGuardList pool test encode rs = true ↔
          ∀ c ∈ rs.flatMap publicAtoms, ∀ marker, test c (encode marker) = false) with
  | empty => simp [publicFreshGuard, publicAtoms]
  | atom c => simp [publicFreshGuard, publicAtoms, List.all_eq_true]
  | alt rs ih | concat rs ih => simpa only [publicFreshGuard, publicAtoms] using ih
  | «repeat» body lo hi ih => simpa only [publicFreshGuard, publicAtoms] using ih
  | nil => simp [publicFreshGuardList]
  | cons r rs ihr ihs =>
      simp only [publicFreshGuardList, Bool.and_eq_true, List.flatMap_cons, ihr, ihs,
        List.mem_append, or_imp, forall_and]

theorem atoms_smartAlt_subset [DecidableEq C] (left right : Regex C) :
    ∀ c ∈ atoms (Regex.smartAlt left right), c ∈ atoms left ∨ c ∈ atoms right := by
  intro c hc
  unfold Regex.smartAlt at hc
  split at hc
  · exact Or.inr hc
  · split at hc
    · exact Or.inl hc
    · split at hc
      · exact Or.inl hc
      · exact List.mem_append.mp hc

theorem atoms_smartConcat_subset (left right : Regex C) :
    ∀ c ∈ atoms (Regex.smartConcat left right), c ∈ atoms left ∨ c ∈ atoms right := by
  cases left <;> cases right <;> simp [Regex.smartConcat, atoms, or_assoc]

theorem atoms_normalizedAltList_subset [DecidableEq C] (rs : List (Regex C)) :
    ∀ c ∈ atoms (Regex.normalizedAltList rs), ∃ r ∈ rs, c ∈ atoms r := by
  induction rs with
  | nil => simp [Regex.normalizedAltList, atoms]
  | cons r rs ih =>
      intro c hc
      have hsplit := atoms_smartAlt_subset r (Regex.normalizedAltList rs) c hc
      rcases hsplit with hc | hc
      · exact ⟨r, by simp, hc⟩
      · obtain ⟨s, hs, hc⟩ := ih c hc
        exact ⟨s, List.mem_cons_of_mem r hs, hc⟩

theorem atoms_normalizedConcatList_subset (rs : List (Regex C)) :
    ∀ c ∈ atoms (Regex.normalizedConcatList rs), ∃ r ∈ rs, c ∈ atoms r := by
  induction rs with
  | nil => simp [Regex.normalizedConcatList, atoms]
  | cons r rs ih =>
      intro c hc
      have hsplit := atoms_smartConcat_subset r (Regex.normalizedConcatList rs) c hc
      rcases hsplit with hc | hc
      · exact ⟨r, by simp, hc⟩
      · obtain ⟨s, hs, hc⟩ := ih c hc
        exact ⟨s, List.mem_cons_of_mem r hs, hc⟩

theorem atoms_repeatExactly_subset (r : Regex C) (n : Nat) :
    ∀ c ∈ atoms (Regex.repeatExactly r n), c ∈ atoms r := by
  induction n with
  | zero => simp [Regex.repeatExactly, atoms]
  | succ n ih =>
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hc
      · exact ih c hc

theorem atoms_repeatAtLeast_subset (r : Regex C) (n : Nat) :
    ∀ c ∈ atoms (Regex.repeatAtLeast r n), c ∈ atoms r := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact atoms_repeatExactly_subset r n c hc
  · exact hc

theorem atoms_repeatBounded_subset (r : Regex C) (lo hi : Nat) :
    ∀ c ∈ atoms (Regex.repeatBounded r lo hi), c ∈ atoms r := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact atoms_repeatExactly_subset r lo c hc
  · have := atoms_repeatExactly_subset (.alt .eps r) (hi - lo) c hc
    simpa [atoms] using this

/-- Normalization can erase atoms (for example a zero-repeat body), so support
is inclusion rather than equality. No class absent from the original appears. -/
theorem atoms_public_normalize_subset [decC : DecidableEq C] (r : PublicAst C) :
    ∀ c ∈ atoms (PublicAst.normalize r), c ∈ publicAtoms r := by
  refine PublicAst.rec (C := C)
    (motive_1 := fun r : PublicAst C =>
      ∀ c ∈ atoms (@PublicAst.normalize C decC r), c ∈ publicAtoms r)
    (motive_2 := fun rs : List (PublicAst C) => ∀ r ∈ rs,
      ∀ c ∈ atoms (@PublicAst.normalize C decC r), c ∈ publicAtoms r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · simp [PublicAst.normalize, atoms]
  · intro d
    simp [PublicAst.normalize, atoms, publicAtoms]
  · intro rs ih c hc
    rw [PublicAst.normalize] at hc
    obtain ⟨s, hs, hc⟩ := atoms_normalizedAltList_subset
      (rs.map PublicAst.normalize) c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    simpa only [publicAtoms] using
      (List.mem_flatMap.mpr ⟨r, hr, ih r hr c hc⟩ : c ∈ rs.flatMap publicAtoms)
  · intro rs ih c hc
    rw [PublicAst.normalize] at hc
    obtain ⟨s, hs, hc⟩ := atoms_normalizedConcatList_subset
      (rs.map PublicAst.normalize) c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    simpa only [publicAtoms] using
      (List.mem_flatMap.mpr ⟨r, hr, ih r hr c hc⟩ : c ∈ rs.flatMap publicAtoms)
  · intro body lo hi ih c hc
    cases hi with
    | none =>
        rw [PublicAst.normalize] at hc
        simpa only [publicAtoms] using ih c (atoms_repeatAtLeast_subset _ lo c hc)
    | some hi =>
        rw [PublicAst.normalize] at hc
        simpa only [publicAtoms] using ih c (atoms_repeatBounded_subset _ lo hi c hc)
  · simp
  · intro r rs ihr ihs s hs c hc
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ihr c hc
    · exact ihs s hs c hc

theorem publicFreshGuard_normalize [DecidableEq C] (pool : List (Regex C))
    (test : C → α → Bool) (encode : Marker pool → α) (r : PublicAst C)
    (h : publicFreshGuard pool test encode r = true) :
    freshGuard pool test encode (PublicAst.normalize r) = true := by
  apply (freshGuard_iff pool test encode _).mpr
  intro c hc marker
  exact (publicFreshGuard_iff pool test encode r).mp h c
    (atoms_public_normalize_subset r c hc) marker

/-- The original public-AST check is sufficient before normalization and for
every later active dictionary, with no invariant about currently visible atoms. -/
theorem publicFreshGuard_abstract_literals [DecidableEq C] (pool : List (Regex C))
    (test : C → α → Bool) (encode : Marker pool → α) (r : PublicAst C)
    (h : publicFreshGuard pool test encode r = true) (active : Finset (Marker pool)) :
    ∀ c ∈ literalAtoms (abstract pool active (PublicAst.normalize r)), ∀ marker,
      test c (encode marker) = false :=
  freshGuard_abstract_literals pool test encode _
    (publicFreshGuard_normalize pool test encode r h) active

/-- The prior empty-alternation repair introduces a class rather than deleting
an atom. It preserves the exact guard result when that class rejects every
allocated code, including under arbitrary n-ary and repetition contexts. -/
theorem publicFreshGuard_repairEmptyAlternations (pool : List (Regex C))
    (test : C → α → Bool) (encode : Marker pool → α) (emptyClass : C)
    (hempty : ∀ marker, test emptyClass (encode marker) = false) (r : PublicAst C) :
    publicFreshGuard pool test encode (PublicAst.repairEmptyAlternations emptyClass r) =
      publicFreshGuard pool test encode r := by
  induction r using PublicAst.rec
      (motive_2 := fun rs =>
        publicFreshGuardList pool test encode
          (PublicAst.repairEmptyAlternationsList emptyClass rs) =
        publicFreshGuardList pool test encode rs) with
  | empty => simp only [PublicAst.repairEmptyAlternations]
  | atom c => simp only [PublicAst.repairEmptyAlternations]
  | alt rs ih =>
      cases rs with
      | nil => simp [PublicAst.repairEmptyAlternations, publicFreshGuard,
          publicFreshGuardList, hempty]
      | cons r rs =>
          simpa only [PublicAst.repairEmptyAlternations, publicFreshGuard] using ih
  | concat rs ih =>
      simpa only [PublicAst.repairEmptyAlternations, publicFreshGuard] using ih
  | «repeat» body lo hi ih =>
      simpa only [PublicAst.repairEmptyAlternations, publicFreshGuard] using ih
  | nil => simp only [PublicAst.repairEmptyAlternationsList]
  | cons r rs ihr ihs =>
      simp only [PublicAst.repairEmptyAlternationsList, publicFreshGuardList, ihr, ihs]

theorem publicFreshGuard_repair_then_normalize [DecidableEq C]
    (pool : List (Regex C)) (test : C → α → Bool) (encode : Marker pool → α)
    (emptyClass : C) (hempty : ∀ marker, test emptyClass (encode marker) = false)
    (r : PublicAst C) (h : publicFreshGuard pool test encode r = true) :
    freshGuard pool test encode
      (PublicAst.normalize (PublicAst.repairEmptyAlternations emptyClass r)) = true := by
  apply publicFreshGuard_normalize pool test encode _
  rw [publicFreshGuard_repairEmptyAlternations pool test encode emptyClass hempty]
  exact h

end RegexRel.CegarFreshness
