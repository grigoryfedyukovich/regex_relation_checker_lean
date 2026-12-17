module

public import RegexRel.RustAstAdapter
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Span-clearing source keys and stable candidate-map operations

`zeroSpans` follows the source traversal and retains every constructor,
interval vector, child order and repeat bound. Its result is an executable
structural key. The actual Rust `Debug` string representation is a separate
encoding obligation; no injectivity property of that formatter is assumed
as a project axiom.

A fixed target function supplies stable marker identifiers. The active set
models dictionary membership, while the order list models the source scan.
This separates the semantic lookup invariant from Rust hash-table storage,
allocation and scoring. Removing an identifier never renumbers a survivor.
-/

namespace RegexRel.RustSourceKey

open RustAstAdapter

/-- Clear every span, including descendants embedded inside constructor kinds. -/
def zeroSpans : Expr → Expr
  | .empty _ => .empty zeroSpan
  | .literal value _ => .literal value zeroSpan
  | .charSet set _ => .charSet set zeroSpan
  | .concat parts _ => .concat (parts.map zeroSpans) zeroSpan
  | .alt branches _ => .alt (branches.map zeroSpans) zeroSpan
  | .repeat body lo hi _ => .repeat (zeroSpans body) lo hi zeroSpan
  | .anchorStart _ => .anchorStart zeroSpan
  | .anchorEnd _ => .anchorEnd zeroSpan

/-- The structural payload whose faithful encoding a concrete text key needs. -/
def key (r : Expr) : Expr := zeroSpans r

/-- Reuse the previously verified executable tree/list equality traversal. -/
def sameKey (left right : Expr) : Bool := Expr.eqExpr (key left) (key right)

theorem zeroSpans_idempotent (r : Expr) : zeroSpans (zeroSpans r) = zeroSpans r := by
  induction r using Expr.rec
      (motive_2 := fun rs =>
        rs.map (fun r => zeroSpans (zeroSpans r)) = rs.map zeroSpans) with
  | empty s | literal value s | charSet set s | anchorStart s | anchorEnd s =>
      simp only [zeroSpans]
  | concat rs s ih | alt rs s ih =>
      simp only [zeroSpans, List.map_map, Function.comp_def, ih]
  | «repeat» body lo hi s ih => simp only [zeroSpans, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

@[simp] theorem key_idempotent (r : Expr) : key (key r) = key r :=
  zeroSpans_idempotent r

@[simp] theorem key_withSpan (r : Expr) (s : Span) : key (r.withSpan s) = key r := by
  cases r <;> simp only [key, Expr.withSpan, zeroSpans]

@[simp] theorem span_zeroSpans (r : Expr) : (zeroSpans r).span = zeroSpan := by
  cases r <;> simp only [zeroSpans, Expr.span]

theorem zeroSpans_erase (r : Expr) : (zeroSpans r).erase = r.erase := by
  induction r using Expr.rec
      (motive_2 := fun rs =>
        rs.map (fun r => (zeroSpans r).erase) = rs.map Expr.erase) with
  | empty s | literal value s | charSet set s | anchorStart s | anchorEnd s =>
      simp only [zeroSpans, Expr.erase]
  | concat rs s ih | alt rs s ih =>
      simp only [zeroSpans, Expr.erase, List.map_map, Function.comp_def, ih]
  | «repeat» body lo hi s ih => simp only [zeroSpans, Expr.erase, ih]
  | nil => rfl
  | cons r rs ihr ihs => simp only [List.map_cons, ihr, ihs]

theorem zeroSpans_denote (r : Expr) : (zeroSpans r).denote = r.denote := by
  rw [← Expr.erase_denote (zeroSpans r), zeroSpans_erase, Expr.erase_denote]

@[simp] theorem key_erase (r : Expr) : (key r).erase = r.erase := zeroSpans_erase r

@[simp] theorem key_denote (r : Expr) : (key r).denote = r.denote := zeroSpans_denote r

theorem key_eq_erase {left right : Expr} (h : key left = key right) :
    left.erase = right.erase := by
  simpa only [key_erase] using congrArg Expr.erase h

theorem key_eq_denote {left right : Expr} (h : key left = key right) :
    left.denote = right.denote := by
  simpa only [key_denote] using congrArg Expr.denote h

@[simp] theorem sameKey_iff (left right : Expr) :
    sameKey left right = true ↔ key left = key right :=
  Expr.eqExpr_eq_true_iff _ _

@[simp] theorem sameKey_self (r : Expr) : sameKey r r = true :=
  (sameKey_iff r r).mpr rfl

theorem sameKey_erase {left right : Expr} (h : sameKey left right = true) :
    left.erase = right.erase := key_eq_erase ((sameKey_iff left right).mp h)

theorem sameKey_denote {left right : Expr} (h : sameKey left right = true) :
    left.denote = right.denote := key_eq_denote ((sameKey_iff left right).mp h)

theorem sameKey_symmetric {left right : Expr} (h : sameKey left right = true) :
    sameKey right left = true :=
  (sameKey_iff right left).mpr ((sameKey_iff left right).mp h).symm

theorem sameKey_transitive {a b c : Expr}
    (hab : sameKey a b = true) (hbc : sameKey b c = true) : sameKey a c = true :=
  (sameKey_iff a c).mpr (((sameKey_iff a b).mp hab).trans ((sameKey_iff b c).mp hbc))

theorem sameKind_implies_sameKey {left right : Expr}
    (h : Expr.sameKind left right = true) : sameKey left right = true := by
  apply (sameKey_iff left right).mpr
  have heq : left.withSpan zeroSpan = right.withSpan zeroSpan := of_decide_eq_true h
  simpa only [key_withSpan] using congrArg key heq

/-- Faithfulness is required only on canonical, fully span-cleared keys.
The formatter may ignore metadata on arbitrary noncanonical inputs. -/
def FaithfulOnKeys {κ : Type*} (render : Expr → κ) : Prop :=
  ∀ left right, render (key left) = render (key right) → key left = key right

/-- A conditional encoding bridge. Instantiating this with Rust `Debug`
requires a separate proof of faithfulness on the canonical key image. -/
theorem renderedKey_eq_iff {κ : Type*} (render : Expr → κ)
    (faithful : FaithfulOnKeys render) (left right : Expr) :
    render (key left) = render (key right) ↔ key left = key right :=
  ⟨faithful left right, congrArg render⟩

theorem renderedKey_eq_erase {κ : Type*} (render : Expr → κ)
    (faithful : FaithfulOnKeys render) {left right : Expr}
    (h : render (key left) = render (key right)) : left.erase = right.erase :=
  key_eq_erase (faithful left right h)

theorem renderedKey_eq_denote {κ : Type*} (render : Expr → κ)
    (faithful : FaithfulOnKeys render) {left right : Expr}
    (h : render (key left) = render (key right)) : left.denote = right.denote :=
  key_eq_denote (faithful left right h)

/-! ## Ordered lookup with stable identifiers -/

variable {n : Nat}

/-- The source's ordered scan, with inactive dictionary entries skipped. -/
def lookup (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) : Option (Fin n) :=
  order.find? (fun i => decide (i ∈ active) && sameKey r (target i))

/-- The same ordered scan using encoded keys. A concrete formatter's
faithfulness is the explicit remaining premise of this interface. -/
def lookupRendered {κ : Type*} [DecidableEq κ] (render : Expr → κ)
    (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) : Option (Fin n) :=
  order.find? (fun i => decide (i ∈ active) &&
    decide (render (key r) = render (key (target i))))

theorem lookupRendered_eq_lookup {κ : Type*} [DecidableEq κ] (render : Expr → κ)
    (faithful : FaithfulOnKeys render) (target : Fin n → Expr)
    (active : Finset (Fin n)) (order : List (Fin n)) (r : Expr) :
    lookupRendered render target active order r = lookup target active order r := by
  unfold lookupRendered lookup
  apply congrArg (fun predicate : Fin n → Bool => order.find? predicate)
  funext i
  have hb : decide (render (key r) = render (key (target i))) = sameKey r (target i) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, sameKey_iff] using
      renderedKey_eq_iff render faithful r (target i)
  rw [hb]

theorem lookup_some (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) {i : Fin n}
    (h : lookup target active order r = some i) :
    i ∈ order ∧ i ∈ active ∧ key r = key (target i) := by
  have hp := List.find?_some (p := fun j => decide (j ∈ active) && sameKey r (target j)) h
  have hm := List.mem_of_find?_eq_some h
  have hp' : i ∈ active ∧ key r = key (target i) := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, sameKey_iff] using hp
  exact ⟨hm, hp'⟩

theorem lookup_erase (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) {i : Fin n}
    (h : lookup target active order r = some i) : (target i).erase = r.erase :=
  (key_eq_erase (lookup_some target active order r h).2.2).symm

theorem lookup_denote (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) {i : Fin n}
    (h : lookup target active order r = some i) : (target i).denote = r.denote :=
  (key_eq_denote (lookup_some target active order r h).2.2).symm

@[simp] theorem lookup_nil (target : Fin n → Expr) (active : Finset (Fin n)) (r : Expr) :
    lookup target active [] r = none := rfl

@[simp] theorem lookup_empty (target : Fin n → Expr) (order : List (Fin n)) (r : Expr) :
    lookup target ∅ order r = none := by simp [lookup]

theorem lookup_cons_hit (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) (i : Fin n)
    (hi : i ∈ active) (hk : key r = key (target i)) :
    lookup target active (i :: order) r = some i := by
  simp [lookup, hi, (sameKey_iff r (target i)).mpr hk]

theorem lookup_cons_inactive (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) (i : Fin n) (hi : i ∉ active) :
    lookup target active (i :: order) r = lookup target active order r := by
  simp [lookup, hi]

theorem lookup_singleton (target : Fin n → Expr) (active : Finset (Fin n))
    (r : Expr) (i : Fin n) :
    lookup target active [i] r =
      if i ∈ active ∧ key r = key (target i) then some i else none := by
  by_cases ha : i ∈ active
  · by_cases hk : key r = key (target i)
    · simp [lookup, ha, (sameKey_iff r (target i)).mpr hk, hk]
    · have hb : sameKey r (target i) = false := by
        cases h : sameKey r (target i) with
        | false => rfl
        | true => exact False.elim (hk ((sameKey_iff r (target i)).mp h))
      simp [lookup, ha, hb, hk]
  · simp [lookup, ha]

theorem lookup_none_iff (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (r : Expr) :
    lookup target active order r = none ↔
      ∀ i ∈ order, i ∈ active → key r ≠ key (target i) := by
  simp only [lookup, List.find?_eq_none, Bool.and_eq_true, decide_eq_true_eq, sameKey_iff]
  simp only [not_and]

/-- Order is duplicate-free and contains exactly the active dictionary IDs. -/
def Consistent (active : Finset (Fin n)) (order : List (Fin n)) : Prop :=
  order.Nodup ∧ ∀ i, i ∈ order ↔ i ∈ active

/-- Distinct live IDs have distinct structural keys. Semantic equality alone
is intentionally insufficient for this representation invariant. -/
def UniqueKeys (target : Fin n → Expr) (active : Finset (Fin n)) : Prop :=
  ∀ i ∈ active, ∀ j ∈ active, key (target i) = key (target j) → i = j

theorem uniqueKeys_mono (target : Fin n → Expr) {small large : Finset (Fin n)}
    (h : small ⊆ large) (hu : UniqueKeys target large) : UniqueKeys target small := by
  intro i hi j hj heq
  exact hu i (h hi) j (h hj) heq

theorem lookup_none_active_iff (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (hc : Consistent active order) (r : Expr) :
    lookup target active order r = none ↔
      ∀ i ∈ active, key r ≠ key (target i) := by
  rw [lookup_none_iff]
  constructor
  · intro h i hi
    exact h i ((hc.2 i).mpr hi) hi
  · intro h i _ hi
    exact h i hi

theorem lookup_eq_some_iff (target : Fin n → Expr) (active : Finset (Fin n))
    (order : List (Fin n)) (hc : Consistent active order)
    (hu : UniqueKeys target active) (r : Expr) (i : Fin n) :
    lookup target active order r = some i ↔
      i ∈ active ∧ key r = key (target i) := by
  constructor
  · intro h
    exact (lookup_some target active order r h).2
  · rintro ⟨hi, hk⟩
    cases hf : lookup target active order r with
    | none =>
        exact False.elim ((lookup_none_active_iff target active order hc r).mp hf i hi hk)
    | some j =>
        have hj := (lookup_some target active order r hf).2
        have heq : j = i := hu j hj.1 i hi (hj.2.symm.trans hk)
        exact congrArg some heq

/-- Changing scan order cannot change the selected marker when the live
dictionary has one ID per key and both orders enumerate that dictionary. -/
theorem lookup_order_independent (target : Fin n → Expr) (active : Finset (Fin n))
    (first second : List (Fin n)) (hfirst : Consistent active first)
    (hsecond : Consistent active second) (hu : UniqueKeys target active) (r : Expr) :
    lookup target active first r = lookup target active second r := by
  cases hf : lookup target active first r with
  | none =>
      have hn := (lookup_none_active_iff target active first hfirst r).mp hf
      exact ((lookup_none_active_iff target active second hsecond r).mpr hn).symm
  | some i =>
      have hi := (lookup_eq_some_iff target active first hfirst hu r i).mp hf
      exact ((lookup_eq_some_iff target active second hsecond hu r i).mpr hi).symm

/-! ## Dictionary/order consistency through refinement -/

structure State (n : Nat) where
  active : Finset (Fin n)
  order : List (Fin n)
  deriving DecidableEq

namespace State

def empty (n : Nat) : State n := ⟨∅, []⟩

def all (n : Nat) : State n := ⟨Finset.univ, List.finRange n⟩

/-- `expand_one` removes the dictionary entry and every occurrence in order. -/
def remove (state : State n) (i : Fin n) : State n :=
  ⟨state.active.erase i, state.order.filter (fun j => decide (j ≠ i))⟩

/-- Batch removal represents a set of marker IDs read from an abstract hint. -/
def removeMany (state : State n) (used : Finset (Fin n)) : State n :=
  ⟨state.active \ used, state.order.filter (fun j => decide (j ∉ used))⟩

/-- Insert a previously allocated ID once, preserving the existing order. -/
def activate (state : State n) (i : Fin n) : State n :=
  if i ∈ state.active then state else ⟨insert i state.active, state.order ++ [i]⟩

end State

@[simp] theorem consistent_empty (n : Nat) :
    Consistent (State.empty n).active (State.empty n).order := by
  simp [Consistent, State.empty]

theorem consistent_all (n : Nat) :
    Consistent (State.all n).active (State.all n).order := by
  exact ⟨List.nodup_finRange n, fun i => by simp [State.all, List.mem_finRange]⟩

theorem consistent_remove (state : State n)
    (hc : Consistent state.active state.order) (i : Fin n) :
    Consistent (state.remove i).active (state.remove i).order := by
  constructor
  · exact List.Nodup.filter _ hc.1
  · intro j
    simp only [State.remove, List.mem_filter, decide_eq_true_eq, Finset.mem_erase]
    rw [hc.2 j]
    exact and_comm

theorem consistent_removeMany (state : State n)
    (hc : Consistent state.active state.order) (used : Finset (Fin n)) :
    Consistent (state.removeMany used).active (state.removeMany used).order := by
  constructor
  · exact List.Nodup.filter _ hc.1
  · intro j
    simp only [State.removeMany, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
    rw [hc.2 j]

theorem consistent_activate (state : State n)
    (hc : Consistent state.active state.order) (i : Fin n) :
    Consistent (state.activate i).active (state.activate i).order := by
  by_cases hi : i ∈ state.active
  · simpa only [State.activate, if_pos hi] using hc
  · have horder : i ∉ state.order := fun hm => hi ((hc.2 i).mp hm)
    simp only [State.activate, if_neg hi]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨hc.1, by simp, ?_⟩
      intro a ha b hb
      have hbi : b = i := by simpa only [List.mem_singleton] using hb
      subst b
      intro hai
      exact horder (hai ▸ ha)
    · intro j
      simp only [List.mem_append, List.mem_singleton, Finset.mem_insert]
      rw [hc.2 j]
      exact or_comm

@[simp] theorem remove_active_iff (state : State n) (i j : Fin n) :
    j ∈ (state.remove i).active ↔ j ≠ i ∧ j ∈ state.active := by
  simp only [State.remove, Finset.mem_erase]

@[simp] theorem removeMany_active_iff (state : State n) (used : Finset (Fin n)) (j : Fin n) :
    j ∈ (state.removeMany used).active ↔ j ∈ state.active ∧ j ∉ used := by
  simp only [State.removeMany, Finset.mem_sdiff]

theorem remove_progress (state : State n) (i : Fin n) (hi : i ∈ state.active) :
    (state.remove i).active.card < state.active.card :=
  Finset.card_erase_lt_of_mem hi

theorem remove_surviving_lookup (target : Fin n → Expr) (state : State n)
    (hc : Consistent state.active state.order) (hu : UniqueKeys target state.active)
    (r : Expr) {i : Fin n} (h : lookup target state.active state.order r = some i)
    (removed : Fin n) (survives : i ≠ removed) :
    lookup target (state.remove removed).active (state.remove removed).order r = some i := by
  have hi := (lookup_some target state.active state.order r h).2
  apply (lookup_eq_some_iff target _ _ (consistent_remove state hc removed)
    (uniqueKeys_mono target (Finset.erase_subset _ _) hu) r i).mpr
  exact ⟨(remove_active_iff state removed i).mpr ⟨survives, hi.1⟩, hi.2⟩

theorem removeMany_surviving_lookup (target : Fin n → Expr) (state : State n)
    (hc : Consistent state.active state.order) (hu : UniqueKeys target state.active)
    (r : Expr) {i : Fin n} (h : lookup target state.active state.order r = some i)
    (used : Finset (Fin n)) (survives : i ∉ used) :
    lookup target (state.removeMany used).active (state.removeMany used).order r = some i := by
  have hi := (lookup_some target state.active state.order r h).2
  have hsub : (state.removeMany used).active ⊆ state.active :=
    fun _ hm => ((removeMany_active_iff state used _).mp hm).1
  apply (lookup_eq_some_iff target _ _ (consistent_removeMany state hc used)
    (uniqueKeys_mono target hsub hu) r i).mpr
  exact ⟨(removeMany_active_iff state used i).mpr ⟨hi.1, survives⟩, hi.2⟩

theorem removed_key_no_match (target : Fin n → Expr) (state : State n)
    (hu : UniqueKeys target state.active) (i : Fin n) (hi : i ∈ state.active) :
    lookup target (state.remove i).active (state.remove i).order (target i) = none := by
  apply (lookup_none_iff target _ _ _).mpr
  intro j _ hj heq
  obtain ⟨hji, hjold⟩ := (remove_active_iff state i j).mp hj
  exact hji (hu j hjold i hi heq.symm)

end RegexRel.RustSourceKey
