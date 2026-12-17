module

public import RegexRel.RustIntervals
public import RegexRel.RustNormalization
public import RegexRel.CegarEncoding

@[expose] public section

/-!
# Span-bearing Rust AST, interval classes, and the CEGAR interface

This executable adapter retains the Rust constructors and every source span.
Character classes carry the ordered, non-overlapping vector invariant required
by the predecessor membership theorem. Establishing that invariant for every
Rust constructor is an explicit source obligation, not an assumed project axiom.

The normalizer follows the source's constructor cases, including retaining
anchors in concatenations and comparing kinds without the current node's span
while retaining descendant spans. Its sorting comparator is a parameter:
language preservation holds for every comparator, so it does not depend on
reproducing the Rust Debug formatter. Rust library sort traces, machine-word
bounds, parsing, and heap layout are outside these language theorems.

As in the source NFA constructor, anchors denote epsilon here. This is not a
claim about arbitrary positional assertions in a general regex parser.
The final transport abstracts the lowered binary core. Commuting Rust's
n-ary subtree replacement with erasure/lowering remains a candidate-map
correspondence obligation. Repeat semantics are algebraic on natural bounds;
the source public API separately requires ordered finite bounds.
-/

namespace RegexRel.RustAstAdapter

open PublicAst CegarFreshness CegarAbstraction

/-- The invariant consumed by `CharSet.contains`; scalar queries may cross a
surrogate gap inside a stored interval. Endpoints are not restricted to ASCII. -/
abbrev CheckedSet := {intervals : List Interval //
  RustIntervals.WellFormed intervals ∧ RustIntervals.Separated intervals}

def emptySet : CheckedSet := ⟨[], by
  simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

inductive Atom where
  | literal (value : Scalar)
  | charSet (set : CheckedSet)
  deriving DecidableEq, Repr

namespace Atom

/-- Source-shaped character membership, without configured-alphabet clipping. -/
def test : Atom → Scalar → Bool
  | .literal value, c => decide (value = c)
  | .charSet set, c => RustIntervals.test set.val c

/-- Independent union-of-closed-intervals meaning. -/
def spec : Atom → Scalar → Bool
  | .literal value, c => decide (value = c)
  | .charSet set, c => set.val.any (fun i => i.contains c)

theorem test_eq_spec (atom : Atom) (c : Scalar) : test atom c = spec atom c := by
  cases atom with
  | literal value => rfl
  | charSet set =>
      apply Bool.eq_iff_iff.mpr
      simpa only [test, spec, List.any_eq_true] using
        RustIntervals.test_iff set.val c set.property.1 set.property.2

@[simp] theorem empty_test (c : Scalar) : test (.charSet emptySet) c = false := rfl

@[simp] theorem empty_spec (c : Scalar) : spec (.charSet emptySet) c = false := rfl

end Atom

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def zeroSpan : Span := ⟨0, 0⟩

/-- Constructor-for-constructor syntax, with source metadata at every node. -/
inductive Expr where
  | empty (span : Span)
  | literal (value : Scalar) (span : Span)
  | charSet (set : CheckedSet) (span : Span)
  | concat (parts : List Expr) (span : Span)
  | alt (branches : List Expr) (span : Span)
  | repeat (body : Expr) (min : Nat) (max : Option Nat) (span : Span)
  | anchorStart (span : Span)
  | anchorEnd (span : Span)
  deriving Repr

namespace Expr

mutual
  /-- Executable structural equality, including every current and descendant
  span. Character classes compare their interval vectors; subtype proofs carry
  no runtime data. -/
  def eqExpr : Expr → Expr → Bool
    | .empty s, .empty t => decide (s = t)
    | .literal c s, .literal d t => decide (c = d) && decide (s = t)
    | .charSet c s, .charSet d t => decide (c = d) && decide (s = t)
    | .concat xs s, .concat ys t => eqExprList xs ys && decide (s = t)
    | .alt xs s, .alt ys t => eqExprList xs ys && decide (s = t)
    | .repeat r lo hi s, .repeat q lo' hi' t =>
        eqExpr r q && decide (lo = lo') && decide (hi = hi') && decide (s = t)
    | .anchorStart s, .anchorStart t => decide (s = t)
    | .anchorEnd s, .anchorEnd t => decide (s = t)
    | _, _ => false
  termination_by left _ => sizeOf left
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- Ordered child lists are compared element by element. -/
  def eqExprList : List Expr → List Expr → Bool
    | [], [] => true
    | r :: rs, q :: qs => eqExpr r q && eqExprList rs qs
    | _, _ => false
  termination_by left _ => sizeOf left
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

theorem eqExpr_eq_true_iff (left right : Expr) :
    eqExpr left right = true ↔ left = right := by
  revert right
  refine Expr.rec
    (motive_1 := fun left => ∀ right, eqExpr left right = true ↔ left = right)
    (motive_2 := fun left => ∀ right, eqExprList left right = true ↔ left = right)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ left
  · intro s right
    cases right <;> simp [eqExpr]
  · intro c s right
    cases right <;> simp [eqExpr]
  · intro c s right
    cases right <;> simp [eqExpr]
  · intro children s ih right
    cases right <;> simp [eqExpr, ih]
  · intro children s ih right
    cases right <;> simp [eqExpr, ih]
  · intro body lo hi s ih right
    cases right <;> simp [eqExpr, ih, and_assoc]
  · intro s right
    cases right <;> simp [eqExpr]
  · intro s right
    cases right <;> simp [eqExpr]
  · intro right
    cases right <;> simp [eqExprList]
  · intro child children ihChild ihChildren right
    cases right <;> simp [eqExprList, ihChild, ihChildren]

theorem eqExprList_eq_true_iff (left right : List Expr) :
    eqExprList left right = true ↔ left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [eqExprList]
  | cons child children ih =>
      cases right <;> simp [eqExprList, eqExpr_eq_true_iff, ih]

/-- The instance uses the verified Boolean traversal, not classical equality. -/
instance instDecidableEq : DecidableEq Expr := fun left right =>
  if h : eqExpr left right = true then
    isTrue ((eqExpr_eq_true_iff left right).mp h)
  else
    isFalse (fun heq => h ((eqExpr_eq_true_iff left right).mpr heq))

/-- Exposes the executable comparison behind the instance for closed examples.
Well-founded mutual definitions should be reduced with their equation lemmas,
rather than relying on `decide` to unfold the whole recursor definitionally. -/
theorem decide_eq_eqExpr (left right : Expr) :
    decide (left = right) = eqExpr left right := by
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (eqExpr_eq_true_iff left right).symm

@[simp] theorem eqExpr_self (r : Expr) : eqExpr r r = true :=
  (eqExpr_eq_true_iff r r).mpr rfl

end Expr

namespace Expr

def span : Expr → Span
  | .empty s | .literal _ s | .charSet _ s | .concat _ s | .alt _ s
  | .repeat _ _ _ s | .anchorStart s | .anchorEnd s => s

/-- Replace only the current node's span, retaining every descendant span. -/
def withSpan : Expr → Span → Expr
  | .empty _, s => .empty s
  | .literal value _, s => .literal value s
  | .charSet set _, s => .charSet set s
  | .concat parts _, s => .concat parts s
  | .alt branches _, s => .alt branches s
  | .repeat body lo hi _, s => .repeat body lo hi s
  | .anchorStart _, s => .anchorStart s
  | .anchorEnd _, s => .anchorEnd s

/-- `a.kind == b.kind`: ignore only their own spans. -/
def sameKind (a b : Expr) : Bool :=
  decide (withSpan a zeroSpan = withSpan b zeroSpan)

def erase : Expr → PublicAst Atom
  | .empty _ | .anchorStart _ | .anchorEnd _ => .empty
  | .literal value _ => .atom (.literal value)
  | .charSet set _ => .atom (.charSet set)
  | .concat parts _ => .concat (parts.map erase)
  | .alt branches _ => .alt (branches.map erase)
  | .repeat body lo hi _ => .repeat (erase body) lo hi

/-- Independent n-ary language semantics of the source-shaped tree. -/
def denote : Expr → Language Scalar
  | .empty _ | .anchorStart _ | .anchorEnd _ => 1
  | .literal value _ => {word | word = [value]}
  | .charSet set _ => {word | ∃ c, set.val.any (fun i => i.contains c) = true ∧ word = [c]}
  | .concat parts _ => concatLanguages (parts.map denote)
  | .alt branches _ => unionLanguages (branches.map denote)
  | .repeat body lo none _ => (denote body) ^ lo * KStar.kstar (denote body)
  | .repeat body lo (some hi) _ => (denote body) ^ lo * (1 + denote body) ^ (hi - lo)

theorem erase_denote (r : Expr) : PublicAst.denote Atom.spec (erase r) = denote r := by
  induction r using Expr.rec
      (motive_2 := fun rs =>
        rs.map (fun r => PublicAst.denote Atom.spec (erase r)) = rs.map denote) with
  | empty s | anchorStart s | anchorEnd s => simp only [erase, PublicAst.denote, denote]
  | literal value s =>
      ext word
      simp [erase, PublicAst.denote, Atom.spec, denote]
  | charSet set s =>
      simp only [erase, PublicAst.denote, denote, Atom.spec]
      rfl
  | concat rs s ih =>
      simpa only [erase, PublicAst.denote, denote, List.map_map, Function.comp_def]
        using congrArg concatLanguages ih
  | alt rs s ih =>
      simpa only [erase, PublicAst.denote, denote, List.map_map, Function.comp_def]
        using congrArg unionLanguages ih
  | «repeat» body lo hi s ih =>
      cases hi <;> simp only [erase, PublicAst.denote, denote, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem erase_test_denote (r : Expr) : PublicAst.denote Atom.test (erase r) = denote r := by
  have ht : Atom.test = Atom.spec := funext fun atom => funext (Atom.test_eq_spec atom)
  rw [ht, erase_denote]

@[simp] theorem denote_withSpan (r : Expr) (s : Span) : denote (withSpan r s) = denote r := by
  cases r with
  | «repeat» body lo hi old => cases hi <;> simp only [withSpan, denote]
  | empty old | literal value old | charSet value old | concat parts old
  | alt parts old | anchorStart old | anchorEnd old =>
      simp only [withSpan, denote] <;> rfl

@[simp] theorem erase_withSpan (r : Expr) (s : Span) : erase (withSpan r s) = erase r := by
  cases r <;> simp only [withSpan, erase]

theorem sameKind_denote (a b : Expr) (h : sameKind a b = true) : denote a = denote b := by
  have heq := of_decide_eq_true h
  simpa only [denote_withSpan] using congrArg denote heq

theorem sameKind_erase (a b : Expr) (h : sameKind a b = true) : erase a = erase b := by
  have heq := of_decide_eq_true h
  simpa only [erase_withSpan] using congrArg erase heq

/-- The same public ordered-repeat contract is available after metadata erasure. -/
def admissibleRepeats (r : Expr) : Bool := PublicAst.wellFormedRepeats (erase r)

theorem invalid_repeat_rejected (body : Expr) (lo hi : Nat) (s : Span) (h : hi < lo) :
    admissibleRepeats (.repeat body lo (some hi) s) = false := by
  simpa only [admissibleRepeats, erase] using
    PublicAst.invalid_repeat_bounds_rejected (erase body) lo hi h

/-! ## Original-tree marker guard -/

mutual
  def fresh (pool : List (Regex Atom)) (code : Marker pool → Scalar) : Expr → Bool
    | .empty _ | .anchorStart _ | .anchorEnd _ => true
    | .literal value _ =>
        (List.finRange pool.length).all (fun marker => !(Atom.test (.literal value) (code marker)))
    | .charSet set _ =>
        (List.finRange pool.length).all (fun marker => !(Atom.test (.charSet set) (code marker)))
    | .concat parts _ | .alt parts _ => freshList pool code parts
    | .repeat body _ _ _ => fresh pool code body
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  def freshList (pool : List (Regex Atom)) (code : Marker pool → Scalar) : List Expr → Bool
    | [] => true
    | r :: rs => fresh pool code r && freshList pool code rs
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem fresh_erase (pool : List (Regex Atom)) (code : Marker pool → Scalar) (r : Expr) :
    fresh pool code r = publicFreshGuard pool Atom.test code (erase r) := by
  induction r using Expr.rec
      (motive_2 := fun rs => freshList pool code rs =
        publicFreshGuardList pool Atom.test code (rs.map erase)) with
  | empty s | anchorStart s | anchorEnd s =>
      simp only [fresh, erase, publicFreshGuard]
  | literal value s | charSet value s =>
      simp only [fresh, erase, publicFreshGuard]
  | concat rs s ih | alt rs s ih =>
      simpa only [fresh, erase, publicFreshGuard] using ih
  | «repeat» body lo hi s ih => simpa only [fresh, erase, publicFreshGuard] using ih
  | nil => simp only [freshList, List.map_nil, publicFreshGuardList]
  | cons r rs ihr ihs =>
      simp only [freshList, List.map_cons, publicFreshGuardList, ihr, ihs]

theorem fresh_iff (pool : List (Regex Atom)) (code : Marker pool → Scalar) (r : Expr) :
    fresh pool code r = true ↔
      ∀ atom ∈ publicAtoms (erase r), ∀ marker, Atom.spec atom (code marker) = false := by
  rw [fresh_erase, publicFreshGuard_iff]
  simp only [Atom.test_eq_spec]

/-! ## Source-shaped n-ary normalization -/

/-- Anchors are retained. Only the actual `Empty` constructor is dropped. -/
def concatChildren : Expr → List Expr
  | .empty _ => []
  | .concat parts _ => parts
  | r => [r]

def collapseConcat (s : Span) : List Expr → Expr
  | [] => .empty s
  | [r] => r
  | rs => .concat rs s

def collapseAlt (s : Span) : List Expr → Expr
  | [] => .charSet emptySet s
  | [r] => r
  | rs => .alt rs s

theorem concatChildren_correct (r : Expr) :
    concatLanguages ((concatChildren r).map denote) = denote r := by
  cases r <;>
    simp only [concatChildren, List.map_nil, List.map_cons, concatLanguages, mul_one] <;>
    simp only [denote, concatLanguages]

theorem collapseConcat_correct (s : Span) (rs : List Expr) :
    denote (collapseConcat s rs) = concatLanguages (rs.map denote) := by
  cases rs with
  | nil => simp only [collapseConcat, denote, List.map_nil, concatLanguages]
  | cons r rs => cases rs <;> simp [collapseConcat, denote, concatLanguages]

theorem collapseAlt_correct (s : Span) (rs : List Expr) :
    denote (collapseAlt s rs) = unionLanguages (rs.map denote) := by
  cases rs with
  | nil =>
      ext word
      simp [collapseAlt, denote, emptySet, unionLanguages]
      exact Language.notMem_zero word
  | cons r rs => cases rs <;> simp [collapseAlt, denote, unionLanguages]

/-- The comparator may be instantiated by the source's full Debug text order.
The proof needs only the permutation property of sorting. -/
def normalize (le : Expr → Expr → Bool) : Expr → Expr
  | .concat parts s =>
      collapseConcat s ((parts.map (normalize le)).flatMap concatChildren)
  | .alt branches s =>
      collapseAlt s (RustNormalization.sortDedup le sameKind (branches.map (normalize le)))
  | .repeat body lo hi s => .repeat (normalize le body) lo hi s
  | r => r

theorem normalize_correct (le : Expr → Expr → Bool) (r : Expr) :
    denote (normalize le r) = denote r := by
  induction r using Expr.rec
      (motive_2 := fun rs => rs.map (fun r => denote (normalize le r)) = rs.map denote) with
  | empty s | literal value s | charSet value s | anchorStart s | anchorEnd s => simp only [normalize]
  | concat rs s ih =>
      simp only [normalize, collapseConcat_correct,
        RustNormalization.concatLanguages_flatMap denote concatChildren concatChildren_correct,
        List.map_map, Function.comp_def, ih, denote]
  | alt rs s ih =>
      simp only [normalize, collapseAlt_correct,
        RustNormalization.sortDedup_correct denote le sameKind sameKind_denote,
        List.map_map, Function.comp_def, ih, denote]
  | «repeat» body lo hi s ih => cases hi <;> simp only [normalize, denote, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

/-- Full language equality after source-shaped normalization and core lowering. -/
theorem normalize_then_lower_correct (le : Expr → Expr → Bool) (r : Expr) :
    Regex.denote Atom.test (PublicAst.normalize (erase (normalize le r))) = denote r := by
  rw [PublicAst.normalize_correct, erase_test_denote, normalize_correct]

/-! ## Freshness support through the source-shaped normalizer -/

def atoms (r : Expr) : List Atom := publicAtoms (erase r)

theorem concatChildren_atoms (r : Expr) :
    (concatChildren r).flatMap atoms = atoms r := by
  cases r <;> simp [concatChildren, atoms, erase, publicAtoms, List.flatMap_map] <;> rfl

theorem collapseConcat_atoms (s : Span) (rs : List Expr) :
    atoms (collapseConcat s rs) = rs.flatMap atoms := by
  cases rs with
  | nil => simp only [collapseConcat, atoms, erase, publicAtoms, List.flatMap_nil]
  | cons r rs =>
      cases rs <;> simp [collapseConcat, atoms, erase, publicAtoms, List.flatMap_map] <;> rfl

theorem collapseAlt_atoms (s : Span) (rs : List Expr) :
    atoms (collapseAlt s rs) ⊆ Atom.charSet emptySet :: rs.flatMap atoms := by
  cases rs with
  | nil => simp [collapseAlt, atoms, erase, publicAtoms]
  | cons r rs =>
      cases rs with
      | nil =>
          intro atom ha
          apply List.mem_cons_of_mem
          simpa [collapseAlt, atoms, erase, publicAtoms, List.flatMap_map] using ha
      | cons t ts =>
          intro atom ha
          apply List.mem_cons_of_mem
          simpa [collapseAlt, atoms, erase, publicAtoms, List.flatMap_map] using ha

theorem flattenConcat_atoms (rs : List Expr) :
    (rs.flatMap concatChildren).flatMap atoms = rs.flatMap atoms := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.flatMap_cons, List.flatMap_append, concatChildren_atoms, ih]

theorem normalize_atoms_subset (le : Expr → Expr → Bool) (r : Expr) :
    ∀ atom ∈ atoms (normalize le r), atom = Atom.charSet emptySet ∨ atom ∈ atoms r := by
  refine Expr.rec
    (motive_1 := fun r => ∀ atom ∈ atoms (normalize le r),
      atom = Atom.charSet emptySet ∨ atom ∈ atoms r)
    (motive_2 := fun rs => ∀ atom ∈ (rs.map (normalize le)).flatMap atoms,
      atom = Atom.charSet emptySet ∨ atom ∈ rs.flatMap atoms)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · intro s
    simp only [normalize, atoms, erase, publicAtoms, List.not_mem_nil, false_implies,
      implies_true]
  · intro value s atom ha
    right
    simpa only [normalize] using ha
  · intro set s atom ha
    right
    simpa only [normalize] using ha
  · intro rs s ih atom ha
    simp only [normalize, collapseConcat_atoms, flattenConcat_atoms] at ha
    simp only [atoms, erase, publicAtoms, List.flatMap_map, Function.comp_def]
    change atom = Atom.charSet emptySet ∨ atom ∈ rs.flatMap atoms
    exact ih atom ha
  · intro rs s ih atom ha
    simp only [normalize] at ha
    rcases List.mem_cons.mp (collapseAlt_atoms s _ ha) with heq | hm
    · exact Or.inl heq
    · rcases List.mem_flatMap.mp hm with ⟨part, hp, ha⟩
      have hp' := RustNormalization.sortDedup_subset le sameKind _ hp
      simp only [atoms, erase, publicAtoms, List.flatMap_map, Function.comp_def]
      change atom = Atom.charSet emptySet ∨ atom ∈ rs.flatMap atoms
      exact ih atom (List.mem_flatMap.mpr ⟨part, hp', ha⟩)
  · intro body lo hi s ih
    simpa only [normalize, atoms, erase, publicAtoms] using ih
  · intro s
    simp only [normalize, atoms, erase, publicAtoms, List.not_mem_nil, false_implies,
      implies_true]
  · intro s
    simp only [normalize, atoms, erase, publicAtoms, List.not_mem_nil, false_implies,
      implies_true]
  · simp only [List.map_nil, List.flatMap_nil, List.not_mem_nil, false_implies,
      implies_true]
  · intro r rs ihr ihs atom ha
    simp only [List.map_cons, List.flatMap_cons] at ha ⊢
    rcases List.mem_append.mp ha with ha | ha
    · rcases ihr atom ha with heq | hm
      · exact Or.inl heq
      · exact Or.inr (List.mem_append_left _ hm)
    · rcases ihs atom ha with heq | hm
      · exact Or.inl heq
      · exact Or.inr (List.mem_append_right _ hm)

theorem normalize_fresh (pool : List (Regex Atom)) (code : Marker pool → Scalar)
    (le : Expr → Expr → Bool) (r : Expr) (h : fresh pool code r = true) :
    fresh pool code (normalize le r) = true := by
  apply (fresh_iff pool code _).mpr
  intro atom ha marker
  rcases normalize_atoms_subset le r atom ha with heq | hm
  · subst atom
    rfl
  · exact (fresh_iff pool code r).mp h atom hm marker

/-- The checked scalar abstraction proves a relation about the original
source-shaped ASTs, through their actual normalization branch structure. -/
theorem scalar_included (pool : List (Regex Atom)) (active : Finset (Marker pool))
    (code : Marker pool → Scalar) (hinj : Function.Injective code)
    (le : Expr → Expr → Bool) (left right : Expr)
    (hleft : fresh pool code left = true) (hright : fresh pool code right = true)
    (h : (abstract pool active (PublicAst.normalize (erase (normalize le left)))).denote
        (CegarEncoding.scalarTest Atom.test code) ≤
      (abstract pool active (PublicAst.normalize (erase (normalize le right)))).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    denote left ≤ denote right := by
  have hl := normalize_fresh pool code le left hleft
  have hr := normalize_fresh pool code le right hright
  rw [fresh_erase] at hl hr
  have result := CegarEncoding.public_scalar_included pool active Atom.test code hinj
    (erase (normalize le left)) (erase (normalize le right)) hl hr h
  simpa only [erase_test_denote, normalize_correct] using result

theorem scalar_equivalent (pool : List (Regex Atom)) (active : Finset (Marker pool))
    (code : Marker pool → Scalar) (hinj : Function.Injective code)
    (le : Expr → Expr → Bool) (left right : Expr)
    (hleft : fresh pool code left = true) (hright : fresh pool code right = true)
    (h : (abstract pool active (PublicAst.normalize (erase (normalize le left)))).denote
        (CegarEncoding.scalarTest Atom.test code) =
      (abstract pool active (PublicAst.normalize (erase (normalize le right)))).denote
        (CegarEncoding.scalarTest Atom.test code)) :
    denote left = denote right := by
  apply le_antisymm
  · exact scalar_included pool active code hinj le left right hleft hright h.le
  · exact scalar_included pool active code hinj le right left hright hleft h.ge

end Expr
end RegexRel.RustAstAdapter
