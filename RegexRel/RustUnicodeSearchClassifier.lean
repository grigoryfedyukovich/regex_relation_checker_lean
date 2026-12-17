module

public import RegexRel.RustUnicodeSearch
public import RegexRel.RustUnicodeClassifier

@[expose] public section

/-!
# Binary-search refinement through character formatting and candidate selection

The concrete queries use the unsigned, source-shaped binary-search loop and
unsigned run scan. Their classification, character spelling, complete canonical
key text, byte comparison, rank and selected candidate lists agree with the
independent expanded-boundary model. Unicode bounds follow from `Scalar` at the
character interface. No table-layout or output-equality hypotheses are exposed
by the concrete formatter and selection results.
-/

namespace RegexRel.RustUnicodeSearchClassifier

open RustUnicodeTables (Family familyTable)
open RustAstAdapter (Expr)

def binaryQuery (family : Family) (value : Nat) : Bool :=
  decide (RustUnicodeClassifier.minimum family ≤ value) &&
    RustUnicodeSearch.binaryLookup (familyTable family) (UInt32.ofNat value)

/-- The total Lean query definitions agree even outside the character range.
Execution safety and expanded-boundary semantics retain their range premises. -/
theorem binaryQuery_eq_compressedQuery (family : Family) (value : Nat) :
    binaryQuery family value = RustUnicodeClassifier.compressedQuery family value := by
  unfold binaryQuery RustUnicodeClassifier.compressedQuery
  rw [RustUnicodeSearch.concrete_binaryLookup_eq_partitionLookup]

theorem binaryQuery_eq_expandedQuery (family : Family) (value : Nat)
    (hvalue : value ≤ 0x10FFFF) :
    binaryQuery family value = RustUnicodeClassifier.expandedQuery family value := by
  rw [binaryQuery_eq_compressedQuery]
  exact RustUnicodeClassifier.compressedQuery_eq_expandedQuery family value hvalue

def binaryTables : RustUnicodeProperties.Tables where
  cf := binaryQuery .formatControl
  cnPlanes03 := binaryQuery .unassignedPlanes03
  defaultIgnorable := binaryQuery .defaultIgnorable
  graphemeExtend := binaryQuery .graphemeExtend

theorem tables_agreement (value : Nat) (hvalue : value ≤ 0x10FFFF) :
    RustUnicodeProperties.AgreementAt binaryTables RustUnicodeClassifier.expandedTables value := by
  constructor
  · intro _
    exact binaryQuery_eq_expandedQuery .formatControl value hvalue
  · intro _ _
    exact binaryQuery_eq_expandedQuery .unassignedPlanes03 value hvalue
  · intro _
    exact binaryQuery_eq_expandedQuery .defaultIgnorable value hvalue
  · intro _
    exact binaryQuery_eq_expandedQuery .graphemeExtend value hvalue

theorem compressed_tables_agreement (value : Nat) :
    RustUnicodeProperties.AgreementAt binaryTables RustUnicodeClassifier.compressedTables value := by
  constructor
  · intro _
    exact binaryQuery_eq_compressedQuery .formatControl value
  · intro _ _
    exact binaryQuery_eq_compressedQuery .unassignedPlanes03 value
  · intro _
    exact binaryQuery_eq_compressedQuery .defaultIgnorable value
  · intro _
    exact binaryQuery_eq_compressedQuery .graphemeExtend value

theorem classify_eq (value : Nat) (hvalue : value ≤ 0x10FFFF) :
    RustUnicodeProperties.classify binaryTables value =
      RustUnicodeProperties.classify RustUnicodeClassifier.expandedTables value :=
  RustUnicodeProperties.classify_eq_of_agreement _ _ value (tables_agreement value hvalue)

def binaryClassifier : RustDebugFormat.Classifier :=
  RustUnicodeProperties.classifier binaryTables

theorem classifiers_eq : binaryClassifier = RustUnicodeClassifier.expandedClassifier :=
  RustUnicodeProperties.classifier_eq_of_agreement _ _
    (fun value => tables_agreement value.val value.property.1)

def binaryPolicy : Scalar → Bool := RustUnicodeProperties.escapePolicy binaryTables

theorem policies_eq_compressed : binaryPolicy = RustUnicodeClassifier.compressedPolicy := by
  funext value
  exact RustUnicodeProperties.escapePolicy_eq_of_agreement _ _ value
    (compressed_tables_agreement value.val)

theorem policies_eq : binaryPolicy = RustUnicodeClassifier.expandedPolicy := by
  rw [policies_eq_compressed, RustUnicodeClassifier.policies_eq]

theorem character_format_eq (value : Scalar) :
    RustUnicodeProperties.formatChar binaryTables value =
      RustUnicodeProperties.formatChar RustUnicodeClassifier.expandedTables value :=
  RustUnicodeProperties.formatChar_eq_of_agreement _ _ value
    (tables_agreement value.val value.property.1)

theorem character_format_eq_encode (value : Scalar) :
    RustUnicodeProperties.formatChar binaryTables value =
      RustDebugChar.encode (binaryPolicy value) value :=
  RustUnicodeProperties.formatChar_eq_encode binaryTables value

theorem character_prefix_recovery (value : Scalar) (suffix : List Char) :
    RustDebugChar.parse
      (RustUnicodeProperties.formatChar binaryTables value ++ suffix) =
      some (value, suffix) :=
  RustUnicodeProperties.parse_formatChar_append binaryTables value suffix

theorem character_format_eq_iff (left right : Scalar) :
    RustUnicodeProperties.formatChar binaryTables left =
      RustUnicodeProperties.formatChar binaryTables right ↔ left = right := by
  constructor
  · exact RustUnicodeProperties.formatChar_eq_imp _ _
  · intro h
    subst right
    rfl

/-- Complete canonical-key text is preserved when binary search and byte scan
are replaced by direct expanded-boundary parity. -/
theorem text_eq (r : Expr) :
    RustDebugText.render binaryPolicy r =
      RustDebugText.render RustUnicodeClassifier.expandedPolicy r := by
  rw [policies_eq]

theorem byteKey_eq (r : Expr) :
    RustDebugOrder.byteKey binaryPolicy r =
      RustDebugOrder.byteKey RustUnicodeClassifier.expandedPolicy r := by
  rw [policies_eq]

theorem candidateCompare_eq (scoreCap : Nat) (left right : Expr) :
    RustDebugOrder.candidateCompare scoreCap binaryPolicy left right =
      RustDebugOrder.candidateCompare scoreCap RustUnicodeClassifier.expandedPolicy left right := by
  rw [policies_eq]

theorem rank_eq (scoreCap : Nat) (entries : List Expr) :
    RustDebugOrder.rank scoreCap binaryPolicy entries =
      RustDebugOrder.rank scoreCap RustUnicodeClassifier.expandedPolicy entries := by
  rw [policies_eq]

/-- Exact candidate-list equality; all concrete lookup obligations have been
proved and no formatter-output equality is supplied as a premise. -/
theorem select_eq (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    RustDebugOrder.select scoreCap binaryPolicy left right requested =
      RustDebugOrder.select scoreCap RustUnicodeClassifier.expandedPolicy left right requested := by
  rw [policies_eq]

theorem text_recovery (r : Expr) :
    RustDebugText.decode (RustDebugText.render binaryPolicy r) =
      some (RustSourceKey.key r) :=
  RustDebugText.decode_render binaryPolicy r

theorem byteKey_eq_iff_key_eq (left right : Expr) :
    RustDebugOrder.byteKey binaryPolicy left =
      RustDebugOrder.byteKey binaryPolicy right ↔
      RustSourceKey.key left = RustSourceKey.key right :=
  RustDebugOrder.byteKey_eq_iff_key_eq binaryPolicy left right

end RegexRel.RustUnicodeSearchClassifier
