module

public import RegexRel.RustSourceSelection
public import RegexRel.RustSourceAgreement

@[expose] public section

/-!
# Computed source candidate maps and CEGAR entry points

The constructor selects source representatives, assigns stable identifiers in
the resulting order, and allocates distinct checked Unicode scalar markers.
The public runners construct their own map from normalized inputs. Callers do
not supply key-uniqueness or marker-injectivity hypotheses. The original source
trees still pass through the executable freshness guard and concrete fallback.

Language soundness holds for any rendering comparator. Under injectivity on
canonical keys, `RustSourceSelection` proves enumeration independence and
equivalence of the source's sort/filter operation order for that supplied
renderer. Identifying it with actual Rust Debug text order, identifying the
normalizer's full-expression Debug comparator, and mutable container traces
remain separate obligations.
-/

namespace RegexRel.RustSourceConstruction

open RustAstAdapter RustSourceKey CegarLoop

/-- A computed initial vector with one source representative per key and enough
physical scalar codes for every stable identifier. -/
structure InitialMap where
  entries : List Expr
  unique_keys : (entries.map key).Nodup
  fits : entries.length ≤ CegarAgreement.markerCapacity

namespace InitialMap

def target (map : InitialMap) : Fin map.entries.length → Expr := map.entries.get

def code (map : InitialMap) : Fin map.entries.length → Scalar :=
  CegarEncoding.allocatedScalar map.entries.length map.fits

def state (map : InitialMap) : State map.entries.length := State.all map.entries.length

theorem target_mem (map : InitialMap) (i : Fin map.entries.length) :
    map.target i ∈ map.entries := List.get_mem map.entries i

theorem consistent (map : InitialMap) : Consistent map.state.active map.state.order :=
  consistent_all map.entries.length

theorem uniqueKeys (map : InitialMap) : UniqueKeys map.target map.state.active := by
  intro i hi j hj hk
  apply (List.nodup_iff_injective_get.mp (List.Nodup.of_map key map.unique_keys))
  exact List.inj_on_of_nodup_map map.unique_keys (map.target_mem i) (map.target_mem j) hk

/-- Every possible active subset inherits the constructor's global key uniqueness. -/
theorem uniqueKeys_active (map : InitialMap) (active : Finset (Fin map.entries.length)) :
    UniqueKeys map.target active :=
  uniqueKeys_mono map.target (Finset.subset_univ active) map.uniqueKeys

theorem code_injective (map : InitialMap) : Function.Injective map.code :=
  CegarEncoding.allocatedScalar_injective map.entries.length map.fits

theorem code_checked (map : InitialMap) (i : Fin map.entries.length) :
    CegarAgreement.markerCode i.val = some (map.code i).val :=
  CegarEncoding.allocatedCode_checked map.entries.length map.fits i

theorem code_valid (map : InitialMap) (i : Fin map.entries.length) :
    IsScalar (map.code i).val := (map.code i).property

theorem code_outside_ascii (map : InitialMap) (i : Fin map.entries.length) :
    Alphabet.ascii.admits (map.code i) = false :=
  CegarEncoding.allocatedScalar_outside_ascii map.entries.length map.fits i

/-- The newly allocated entry is found under its own unchanged stable ID. -/
theorem lookup_self (map : InitialMap) (i : Fin map.entries.length) :
    lookup map.target map.state.active map.state.order (map.target i) = some i := by
  apply (lookup_eq_some_iff map.target map.state.active map.state.order
    map.consistent map.uniqueKeys (map.target i) i).mpr
  exact ⟨by simp [state, State.all], rfl⟩

end InitialMap

universe u
variable {κ : Type u} [LinearOrder κ]

/-- Inputs to `build` are already source-normalized. The list remains the
selected actual source representatives, with their first-occurrence spans. -/
def build (scoreCap : Nat) (render : Expr → κ) (left right : Expr)
    (requested : Nat) : InitialMap where
  entries := RustSourceSelection.select scoreCap render left right requested
  unique_keys := RustSourceSelection.select_key_nodup scoreCap render left right requested
  fits := RustSourceSelection.select_length_le_capacity scoreCap render left right requested

theorem build_length_le_requested (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat) :
    (build scoreCap render left right requested).entries.length ≤ requested :=
  RustSourceSelection.select_length_le_requested scoreCap render left right requested

theorem build_entry_eligible (scoreCap : Nat) (render : Expr → κ)
    (left right : Expr) (requested : Nat)
    (i : Fin (build scoreCap render left right requested).entries.length) :
    RustSourceCandidates.Eligible scoreCap left right
      ((build scoreCap render left right requested).target i) :=
  RustSourceSelection.select_eligible scoreCap render left right requested
    ((build scoreCap render left right requested).target_mem i)

/-- A source-facing bounded runner whose candidate pool and physical marker
assignment are computed, rather than supplied with proof obligations. -/
def runBounded (relation : Relation) (scoreCap : Nat) (render : Expr → κ)
    (le : Expr → Expr → Bool) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    Report Scalar :=
  let map := build scoreCap render (Expr.normalize le left) (Expr.normalize le right) requested
  (RustSourceLoop.runBounded relation le left right map.target map.code allowMarkers
    maxRefinements budgets).report

theorem runBounded_sound (relation : Relation) (scoreCap : Nat) (render : Expr → κ)
    (le : Expr → Expr → Bool) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).answer.Sound relation left.denote right.denote := by
  unfold runBounded
  exact RustSourceLoop.runBounded_sound relation le left right _ _
    (InitialMap.code_injective _) allowMarkers maxRefinements budgets

theorem runBounded_bounds (relation : Relation) (scoreCap : Nat) (render : Expr → κ)
    (le : Expr → Expr → Bool) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds) :
    (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).abstractCalls ≤ maxRefinements + 1 ∧
    (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).refinements ≤ min maxRefinements requested ∧
    (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).concreteCalls ≤ 1 := by
  let map := build scoreCap render (Expr.normalize le left) (Expr.normalize le right) requested
  obtain ⟨ha, hr, hc⟩ := RustSourceLoop.runBounded_bounds relation le left right
    map.target map.code allowMarkers maxRefinements budgets
  have hlen : map.entries.length ≤ requested :=
    build_length_le_requested scoreCap render _ _ requested
  exact ⟨ha, le_min (hr.trans (min_le_left _ _))
    ((hr.trans (min_le_right _ _)).trans hlen), hc⟩

/-- Negative witnesses come exclusively from the verified concrete fallback. -/
theorem runBounded_no_shortest (relation : Relation) (scoreCap : Nat) (render : Expr → κ)
    (le : Expr → Expr → Bool) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (budgets : Nat → Option Bounds)
    (witness : Option (List Scalar))
    (h : (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).answer = .no witness) :
    ∃ word, witness = some word ∧ BadWord relation left.denote right.denote word ∧
      ∀ other, BadWord relation left.denote right.denote other → word.length ≤ other.length := by
  exact RustSourceLoop.runBounded_no_shortest relation le left right _ _
    allowMarkers maxRefinements budgets witness h

/-- Key uniqueness also holds in the final state retained by the underlying
source loop, because every active ID still indexes the same computed vector. -/
theorem computed_final_state_uniqueKeys (relation : Relation) (scoreCap : Nat)
    (render : Expr → κ) (le : Expr → Expr → Bool) (left right : Expr)
    (requested : Nat) (allowMarkers : Bool) (maxRefinements : Nat)
    (budgets : Nat → Option Bounds) :
    let map := build scoreCap render (Expr.normalize le left) (Expr.normalize le right) requested
    UniqueKeys map.target
      (RustSourceLoop.runBounded relation le left right map.target map.code allowMarkers
        maxRefinements budgets).state.active := by
  intro map
  exact map.uniqueKeys_active _

/-- Total mode constructs the same map and uses a finite complete fallback.
Its negative decision is a verdict, not an extracted counterexample word. -/
def completeDecision (relation : Relation) (scoreCap : Nat) (render : Expr → κ)
    (le : Expr → Expr → Bool) (left right : Expr) (requested : Nat)
    (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) : Bool :=
  let map := build scoreCap render (Expr.normalize le left) (Expr.normalize le right) requested
  RustSourceAgreement.completeDecision relation le left right map.target map.code
    allowMarkers maxRefinements abstractBounds

theorem completeDecision_eq_decideRelation (relation : Relation) (scoreCap : Nat)
    (render : Expr → κ) (le : Expr → Expr → Bool) (left right : Expr)
    (requested : Nat) (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision relation scoreCap render le left right requested allowMarkers
      maxRefinements abstractBounds =
      CegarAgreement.decideRelation relation Atom.test
        (RustSourceLoop.core left) (RustSourceLoop.core right) := by
  unfold completeDecision
  exact RustSourceAgreement.completeDecision_eq_decideRelation relation le left right _ _
    (InitialMap.code_injective _) allowMarkers maxRefinements abstractBounds

theorem completeDecision_correct (relation : Relation) (scoreCap : Nat)
    (render : Expr → κ) (le : Expr → Expr → Bool) (left right : Expr)
    (requested : Nat) (allowMarkers : Bool) (maxRefinements : Nat) (abstractBounds : Bounds) :
    completeDecision relation scoreCap render le left right requested allowMarkers
      maxRefinements abstractBounds = true ↔ Holds relation left.denote right.denote := by
  rw [completeDecision_eq_decideRelation, CegarAgreement.decideRelation_correct,
    RustSourceLoop.core_denote, RustSourceLoop.core_denote]

/-- Every definitive computed bounded verdict agrees with the total finite
relation decision, without caller-supplied map or marker hypotheses. -/
theorem bounded_total_agreement (relation : Relation) (scoreCap : Nat)
    (render : Expr → κ) (le : Expr → Expr → Bool) (left right : Expr)
    (requested : Nat) (allowMarkers : Bool) (maxRefinements : Nat)
    (budgets : Nat → Option Bounds)
    (hdef : (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).answer.verdict ≠ .unknown) :
    (runBounded relation scoreCap render le left right requested allowMarkers
      maxRefinements budgets).answer.verdict =
      (CegarAgreement.totalAnswer relation Atom.test
        (RustSourceLoop.core left) (RustSourceLoop.core right)).verdict := by
  have htotal : (CegarAgreement.totalAnswer relation Atom.test
      (RustSourceLoop.core left) (RustSourceLoop.core right)).Sound
      relation left.denote right.denote := by
    simpa only [RustSourceLoop.core_denote] using
      CegarAgreement.totalAnswer_sound relation Atom.test
        (RustSourceLoop.core left) (RustSourceLoop.core right)
  exact Policies.definitive_agreement
    (Answer.sound_verdict relation _ _ _
      (runBounded_sound relation scoreCap render le left right requested allowMarkers
        maxRefinements budgets))
    (Answer.sound_verdict relation _ _ _ htotal) hdef
    (CegarAgreement.totalAnswer_definitive relation Atom.test
      (RustSourceLoop.core left) (RustSourceLoop.core right))

end RegexRel.RustSourceConstruction
