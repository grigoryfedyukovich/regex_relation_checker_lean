module

public import RegexRel.RustDebugDerivedBridge
public import RegexRel.RustDebugExecution

@[expose] public section

/-!
# Concrete ordinary Debug keys in lookup and candidate selection

This module closes the output correspondence between the independent builder
traversal and the earlier canonical text, decoder and unsigned UTF-8 order.
The execution theorem is for a successful append writer with the proved leaf
outputs. Compiler lowering, raw buffer memory and allocator behavior are not
asserted by these Lean functions.
-/

namespace RegexRel.RustDebugDerivedIntegration

open RustAstAdapter (Expr)
open RustSourceKey (key)
open RustDebugDerived
open RustUnicodeSearchClassifier (binaryPolicy)

/-- Ordinary Debug of a kind; descendant Expr records retain their spans. -/
def kindString (r : Expr) : String := String.ofList (kindChars sourcePrimitives r)

/-- Fix04 clears all spans, then formats the resulting root kind. -/
def structuralKey (r : Expr) : String := kindString (key r)

theorem structuralKey_eq_render (r : Expr) :
    structuralKey r = RustDebugText.render binaryPolicy r := by
  unfold structuralKey kindString
  rw [RustDebugDerivedBridge.source_kindChars_key_eq_renderChars]
  rfl

theorem structuralKey_function_eq : structuralKey = RustDebugText.render binaryPolicy := by
  funext r
  exact structuralKey_eq_render r

@[simp] theorem structuralKey_key (r : Expr) : structuralKey (key r) = structuralKey r := by
  simp only [structuralKey, RustSourceKey.key_idempotent]

theorem structuralKey_eq_iff_key_eq (left right : Expr) :
    structuralKey left = structuralKey right ↔ key left = key right := by
  rw [structuralKey_eq_render, structuralKey_eq_render, RustDebugText.render_eq_iff_key_eq]

theorem structuralKey_faithful : RustSourceKey.FaithfulOnKeys structuralKey := by
  rw [structuralKey_function_eq]
  exact RustDebugText.render_faithful binaryPolicy

theorem kindString_faithful : RustSourceKey.FaithfulOnKeys kindString := by
  intro left right h
  exact (structuralKey_eq_iff_key_eq left right).mp h

@[simp] theorem decode_structuralKey (r : Expr) :
    RustDebugText.decode (structuralKey r) = some (key r) := by
  rw [structuralKey_eq_render, RustDebugText.decode_render]

theorem structuralKey_equal_erase {left right : Expr}
    (h : structuralKey left = structuralKey right) : left.erase = right.erase :=
  RustSourceKey.key_eq_erase ((structuralKey_eq_iff_key_eq left right).mp h)

theorem structuralKey_equal_denote {left right : Expr}
    (h : structuralKey left = structuralKey right) : left.denote = right.denote :=
  RustSourceKey.key_eq_denote ((structuralKey_eq_iff_key_eq left right).mp h)

theorem sameStructuralKey_eq_sameKey (left right : Expr) :
    decide (structuralKey left = structuralKey right) = RustSourceKey.sameKey left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, structuralKey_eq_iff_key_eq, RustSourceKey.sameKey_iff]

theorem lookup_kindString_eq_lookup {n : Nat} (target : Fin n → Expr)
    (active : Finset (Fin n)) (order : List (Fin n)) (r : Expr) :
    RustSourceKey.lookupRendered kindString target active order r =
      RustSourceKey.lookup target active order r :=
  RustSourceKey.lookupRendered_eq_lookup kindString kindString_faithful target active order r

/-- Successful deferred execution produces the independently recovered key. -/
theorem emit_structuralKey_append (r : Expr) (before : List Char) :
    RustDebugExecution.emitKind RustDebugBuilder.appendWriter
      (RustDebugExecution.appendLeaves sourcePrimitives) (key r) before =
      .ok (before ++ (structuralKey r).toList) := by
  rw [RustDebugExecution.emitKind_append]
  simp only [structuralKey, kindString, String.toList_ofList]

theorem emit_structuralKey_render (r : Expr) (before : List Char) :
    RustDebugExecution.emitKind RustDebugBuilder.appendWriter
      (RustDebugExecution.appendLeaves sourcePrimitives) (key r) before =
      .ok (before ++ (RustDebugText.render binaryPolicy r).toList) := by
  rw [emit_structuralKey_append, structuralKey_eq_render]

def byteKey (r : Expr) : List Nat := RustUtf8Order.bytes (structuralKey r)

theorem byteKey_eq (r : Expr) : byteKey r = RustDebugOrder.byteKey binaryPolicy r := by
  simp only [byteKey, structuralKey_eq_render, RustDebugOrder.byteKey]

theorem byteKey_eq_iff_key_eq (left right : Expr) :
    byteKey left = byteKey right ↔ key left = key right := by
  rw [byteKey_eq, byteKey_eq, RustDebugOrder.byteKey_eq_iff_key_eq]

def candidateCompare (scoreCap : Nat) (left right : Expr) : Ordering :=
  (compare (RustSourceScore.exprSize scoreCap right) (RustSourceScore.exprSize scoreCap left)).then
    (RustUtf8Order.compareUtf8 (structuralKey left) (structuralKey right))

theorem candidateCompare_eq (scoreCap : Nat) (left right : Expr) :
    candidateCompare scoreCap left right =
      RustDebugOrder.candidateCompare scoreCap binaryPolicy left right := by
  simp only [candidateCompare, structuralKey_eq_render, RustDebugOrder.candidateCompare]

theorem candidateCompare_eq_iff_keys (scoreCap : Nat) (left right : Expr) :
    candidateCompare scoreCap left right = .eq ↔ key left = key right := by
  rw [candidateCompare_eq, RustDebugOrder.candidateCompare_eq_iff_keys]

def rank (scoreCap : Nat) (entries : List Expr) : List Expr :=
  entries.mergeSort (fun left right => (candidateCompare scoreCap left right).isLE)

theorem rank_eq (scoreCap : Nat) (entries : List Expr) :
    rank scoreCap entries = RustDebugOrder.rank scoreCap binaryPolicy entries := by
  simp only [rank, candidateCompare_eq, RustDebugOrder.rank]

theorem rank_permutation (scoreCap : Nat) (xs ys : List Expr)
    (hkeys : (xs.map key).Nodup) (hp : xs.Perm ys) :
    rank scoreCap xs = rank scoreCap ys := by
  rw [rank_eq, rank_eq]
  exact RustDebugOrder.rank_permutation scoreCap binaryPolicy xs ys hkeys hp

def select (scoreCap : Nat) (left right : Expr) (requested : Nat) : List Expr :=
  ((rank scoreCap (RustSourceCandidates.sharedCandidates scoreCap left right)).filter
    (RustSourceCandidates.rootAllowed left right)).take (min requested CegarAgreement.markerCapacity)

theorem select_eq (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    select scoreCap left right requested =
      RustDebugOrder.select scoreCap binaryPolicy left right requested := by
  simp only [select, rank_eq, RustDebugOrder.select]

theorem select_eq_expanded (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    select scoreCap left right requested =
      RustDebugOrder.select scoreCap RustUnicodeClassifier.expandedPolicy left right requested := by
  rw [select_eq, RustUnicodeSearchClassifier.select_eq]

theorem select_eq_source (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    select scoreCap left right requested =
      RustSourceSelection.select scoreCap structuralKey left right requested := by
  rw [select_eq, RustDebugOrder.select_eq_text, structuralKey_function_eq]

theorem select_key_nodup (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    ((select scoreCap left right requested).map key).Nodup := by
  rw [select_eq]
  exact RustDebugOrder.select_key_nodup scoreCap binaryPolicy left right requested

theorem select_length_le_requested (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    (select scoreCap left right requested).length ≤ requested := by
  rw [select_eq]
  exact RustDebugOrder.select_length_le_requested scoreCap binaryPolicy left right requested

theorem select_length_le_capacity (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    (select scoreCap left right requested).length ≤ CegarAgreement.markerCapacity := by
  rw [select_eq]
  exact RustDebugOrder.select_length_le_capacity scoreCap binaryPolicy left right requested

theorem select_eligible (scoreCap : Nat) (left right : Expr) (requested : Nat) {r : Expr}
    (h : r ∈ select scoreCap left right requested) :
    RustSourceCandidates.Eligible scoreCap left right r := by
  rw [select_eq] at h
  exact RustDebugOrder.select_eligible scoreCap binaryPolicy left right requested h

end RegexRel.RustDebugDerivedIntegration
