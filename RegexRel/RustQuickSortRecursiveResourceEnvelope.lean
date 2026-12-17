module

public import RegexRel.RustQuickSortRecursiveAdmission

@[expose] public section

/-!
# Whole-input resource envelope for recursive normalization

Stage86 expresses fallback freedom through `WholeExpressionResources`, a
per-source-node predicate.  This stage discharges that predicate from one
whole-input arithmetic envelope.

`maxAltWidth` is computed directly from the source preorder and records the
largest branch list of any source `alt` node.  A `ResourceEnvelope` requires
that this one width fit the source native-word bound and that every list length
up to it satisfy the heap side condition.  A still simpler
`CapacityEnvelope` replaces the latter range condition by one unconditional
allocation-capacity bound.  The source workspace request is always at most the
maximum of the list length and the fixed general small-sort scratch length, so
that simple bound is sufficient for every element size and every large
normalization call in the expression.

The resulting theorems feed the Stage86 no-fallback results directly: under a
single capacity envelope, every large recursive normalization call executes the
Stage84 `recursiveNormalEntry` path rather than the specification-only canonical
fallback.
-/

namespace RegexRel.RustQuickSortRecursiveResourceEnvelope

open RustAstAdapter (Expr Span)
open RustSourceCandidates
open RustStableEntryWorkspace
open RustStableSmallSort
open RustDriftDriver
open RustStableEntryRecursiveNormalize
open RustQuickSortRecursiveNormalize
open RustQuickSortRecursiveAdmission

/-- Width contributed by one source node to the whole-expression alternative
width envelope. -/
def altWidth : Expr → Nat
  | .alt branches _ => branches.length
  | _ => 0

/-- Largest source `alt` branch count in the preorder of an expression. -/
def maxAltWidth (root : Expr) : Nat :=
  (subexprs root).foldr (fun node bound => max (altWidth node) bound) 0

/-- Every member contributes no more than the fold-right maximum of its list. -/
theorem altWidth_le_foldr_max (nodes : List Expr) (node : Expr)
    (hnode : node ∈ nodes) :
    altWidth node ≤ nodes.foldr (fun current bound => max (altWidth current) bound) 0 := by
  induction nodes with
  | nil => simp at hnode
  | cons head tail ih =>
      simp only [List.mem_cons] at hnode
      simp only [List.foldr_cons]
      rcases hnode with rfl | hnode
      · exact Nat.le_max_left _ _
      · exact le_trans (ih hnode) (Nat.le_max_right _ _)

/-- Any source alternative branch count is bounded by the one global width. -/
theorem alt_length_le_maxAltWidth (root : Expr) (branches : List Expr) (span : Span)
    (hsub : Expr.alt branches span ∈ subexprs root) :
    branches.length ≤ maxAltWidth root := by
  unfold maxAltWidth
  simpa only [altWidth] using
    altWidth_le_foldr_max (subexprs root) (Expr.alt branches span) hsub

/-- The source workspace request never exceeds the larger of the represented
list length and the fixed 48-slot general small-sort workspace.  This removes
all element-size-dependent terms from a conservative whole-input heap bound. -/
theorem requested_le_max_length_scratch (length elementBytes : Nat) :
    requested length elementBytes ≤ max length generalScratchLength := by
  unfold requested
  apply max_le
  · apply max_le
    · exact le_trans (Nat.sub_le _ _) (Nat.le_max_left _ _)
    · exact le_trans (min_le_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_max_right _ _

/-- Exact whole-input resource envelope.  Instead of quantifying over source
nodes, it quantifies only over numeric lengths up to the largest alternative
width. -/
def ResourceEnvelope (elementBytes heapCapacity : Nat) (root : Expr) : Prop :=
  maxAltWidth root < scaleBase ∧
    ∀ length ≤ maxAltWidth root,
      stackCapacity elementBytes < requested length elementBytes →
        requested length elementBytes ≤ heapCapacity

/-- Simple sufficient envelope: enough heap for the larger of the maximum
source alternative width and the fixed small-sort workspace, plus the native
word-size bound.  It is deliberately conservative but contains no per-node or
per-call premise. -/
def CapacityEnvelope (heapCapacity : Nat) (root : Expr) : Prop :=
  maxAltWidth root < scaleBase ∧
    max (maxAltWidth root) generalScratchLength ≤ heapCapacity

/-- The simple allocation bound supplies the exact numeric resource envelope
for every element size. -/
theorem capacityEnvelope_resourceEnvelope (elementBytes heapCapacity : Nat)
    (root : Expr) (henvelope : CapacityEnvelope heapCapacity root) :
    ResourceEnvelope elementBytes heapCapacity root := by
  refine ⟨henvelope.1, ?_⟩
  intro length hlength _hstack
  have hrequest := requested_le_max_length_scratch length elementBytes
  have hmax : max length generalScratchLength ≤
      max (maxAltWidth root) generalScratchLength := by
    apply max_le
    · exact le_trans hlength (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _
  exact le_trans hrequest (le_trans hmax henvelope.2)

/-- One global width/resource envelope implies Stage86's per-node admission
predicate. -/
theorem resourceEnvelope_wholeExpressionResources (elementBytes heapCapacity : Nat)
    (root : Expr) (henvelope : ResourceEnvelope elementBytes heapCapacity root) :
    WholeExpressionResources elementBytes heapCapacity root := by
  intro node hnode
  cases node with
  | empty span | literal value span | charSet value span | anchorStart span | anchorEnd span =>
      simp only [NodeResources]
  | concat parts span =>
      simp only [NodeResources]
  | «repeat» body lo hi span =>
      simp only [NodeResources]
  | alt branches span =>
      simp only [NodeResources]
      intro _hlarge
      have hwidth : branches.length ≤ maxAltWidth root :=
        alt_length_le_maxAltWidth root branches span hnode
      refine ⟨lt_of_le_of_lt hwidth henvelope.1, ?_⟩
      intro hstack
      exact henvelope.2 branches.length hwidth hstack

/-- The simple capacity envelope therefore discharges the entire Stage86
whole-expression resource predicate. -/
theorem capacityEnvelope_wholeExpressionResources (elementBytes heapCapacity : Nat)
    (root : Expr) (henvelope : CapacityEnvelope heapCapacity root) :
    WholeExpressionResources elementBytes heapCapacity root :=
  resourceEnvelope_wholeExpressionResources elementBytes heapCapacity root
    (capacityEnvelope_resourceEnvelope elementBytes heapCapacity root henvelope)

/-- Every characterized large recursive-normalization call has concrete source
entry resources under one simple whole-input envelope. -/
theorem largeNormalizationCall_resources_of_capacityEnvelope (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (root : Expr)
    (henvelope : CapacityEnvelope heapCapacity root)
    (entries : List Expr)
    (hcall : LargeNormalizationCall smallElement elementBytes heapCapacity root entries) :
    LargeResources elementBytes heapCapacity entries.length := by
  exact largeNormalizationCall_resources smallElement elementBytes heapCapacity root
    (capacityEnvelope_wholeExpressionResources elementBytes heapCapacity root henvelope)
    entries hcall

/-- Under the whole-input capacity envelope, every large recursive normalization
call takes the concrete recursive stable-entry branch. -/
theorem largeNormalizationCall_no_fallback_of_capacityEnvelope (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (root : Expr)
    (henvelope : CapacityEnvelope heapCapacity root)
    (entries : List Expr)
    (hcall : LargeNormalizationCall smallElement elementBytes heapCapacity root entries) :
    ∃ resources : LargeResources elementBytes heapCapacity entries.length,
      recursiveEntryLarge smallElement elementBytes heapCapacity entries =
        RustQuickSortRecursiveEntry.recursiveNormalEntry RustDebugFullOrder.exprString
          smallElement elementBytes heapCapacity entries resources.1 := by
  exact largeNormalizationCall_no_fallback smallElement elementBytes heapCapacity root
    (capacityEnvelope_wholeExpressionResources elementBytes heapCapacity root henvelope)
    entries hcall

/-- Specialized source-node form: one whole-input capacity envelope is enough
to show every large source alternative executes the recursive entry through the
complete small/large sorting front. -/
theorem alt_sortFront_executes_recursiveEntry_of_capacityEnvelope (smallElement : Bool)
    (elementBytes heapCapacity : Nat) (root : Expr)
    (henvelope : CapacityEnvelope heapCapacity root)
    (branches : List Expr) (span : Span)
    (hsub : Expr.alt branches span ∈ subexprs root)
    (hlarge : 20 < branches.length) :
    ∃ resources : LargeResources elementBytes heapCapacity
        (branches.map
          (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity)).length,
      RustInsertionSortNormalize.sortFront
          (recursiveEntryLarge smallElement elementBytes heapCapacity)
          (branches.map
            (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity)) =
        RustQuickSortRecursiveEntry.recursiveNormalEntry RustDebugFullOrder.exprString
          smallElement elementBytes heapCapacity
          (branches.map
            (normalizeWithRecursiveEntry smallElement elementBytes heapCapacity))
          resources.1 := by
  exact alt_sortFront_executes_recursiveEntry smallElement elementBytes heapCapacity root
    (capacityEnvelope_wholeExpressionResources elementBytes heapCapacity root henvelope)
    branches span hsub hlarge

end RegexRel.RustQuickSortRecursiveResourceEnvelope
