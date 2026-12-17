module

public import RegexRel.RustUnicodeTables
public import RegexRel.RustUnicodeProperties
public import RegexRel.RustDebugOrder

@[expose] public section

/-!
# Concrete Unicode lookup equivalence through Debug keys

This module instantiates all four compressed property queries with the literal
Rust 1.99.1 tables. The packed-header partition and unsigned byte-loop model
agrees with direct parity on the expanded boundary list. The equality is then
transported through the seven character properties, character spelling,
complete canonical-key text, and score/key candidate selection.

The query bound is discharged by `Scalar` in the formatter results. Internal
generated lookup wrappers have non-ASCII debug preconditions; the public
character-property guards avoid those calls. No result here identifies Rust's
binary-search instruction trace or compiled derived formatter execution.
-/

namespace RegexRel.RustUnicodeClassifier

open RustUnicodeTables (Family familyTable decodedRuns partitionLookup)
open RustAstAdapter (Expr)

def minimum : Family → Nat
  | .formatControl => 0xAD
  | .unassignedPlanes03 => 0x378
  | .defaultIgnorable => 0xAD
  | .graphemeExtend => 0x300

def compressedQuery (family : Family) (value : Nat) : Bool :=
  decide (minimum family ≤ value) &&
    partitionLookup (familyTable family) (UInt32.ofNat value)

def expandedQuery (family : Family) (value : Nat) : Bool :=
  decide (minimum family ≤ value) &&
    decide (RustUnicodeLookup.crossedCount value
      (RustUnicodeDecompress.expandRuns 0 (decodedRuns (familyTable family))) % 2 = 1)

/-- Both query algorithms agree for every Unicode code point in range,
including surrogate integers; the character interface later restricts to scalars. -/
theorem compressedQuery_eq_expandedQuery (family : Family) (value : Nat)
    (hvalue : value ≤ 0x10FFFF) :
    compressedQuery family value = expandedQuery family value := by
  have hword : (UInt32.ofNat value).toNat = value :=
    UInt32.toNat_ofNat_of_lt' (by change value < 4294967296; omega)
  unfold compressedQuery expandedQuery
  rw [RustUnicodeTables.concrete_partitionLookup_eq_expanded family _
    (by rw [hword]; exact hvalue), hword]

def compressedTables : RustUnicodeProperties.Tables where
  cf := compressedQuery .formatControl
  cnPlanes03 := compressedQuery .unassignedPlanes03
  defaultIgnorable := compressedQuery .defaultIgnorable
  graphemeExtend := compressedQuery .graphemeExtend

def expandedTables : RustUnicodeProperties.Tables where
  cf := expandedQuery .formatControl
  cnPlanes03 := expandedQuery .unassignedPlanes03
  defaultIgnorable := expandedQuery .defaultIgnorable
  graphemeExtend := expandedQuery .graphemeExtend

/-- All table agreements needed by the public wrapper are now theorems;
callers do not supply a classification or formatter-equality hypothesis. -/
theorem tables_agreement (value : Nat) (hvalue : value ≤ 0x10FFFF) :
    RustUnicodeProperties.AgreementAt compressedTables expandedTables value := by
  constructor
  · intro _
    exact compressedQuery_eq_expandedQuery .formatControl value hvalue
  · intro _ _
    exact compressedQuery_eq_expandedQuery .unassignedPlanes03 value hvalue
  · intro _
    exact compressedQuery_eq_expandedQuery .defaultIgnorable value hvalue
  · intro _
    exact compressedQuery_eq_expandedQuery .graphemeExtend value hvalue

theorem classify_eq (value : Nat) (hvalue : value ≤ 0x10FFFF) :
    RustUnicodeProperties.classify compressedTables value =
      RustUnicodeProperties.classify expandedTables value :=
  RustUnicodeProperties.classify_eq_of_agreement _ _ value (tables_agreement value hvalue)

def compressedClassifier : RustDebugFormat.Classifier :=
  RustUnicodeProperties.classifier compressedTables

def expandedClassifier : RustDebugFormat.Classifier :=
  RustUnicodeProperties.classifier expandedTables

theorem classifiers_eq : compressedClassifier = expandedClassifier :=
  RustUnicodeProperties.classifier_eq_of_agreement _ _
    (fun value => tables_agreement value.val value.property.1)

def compressedPolicy : Scalar → Bool := RustUnicodeProperties.escapePolicy compressedTables

def expandedPolicy : Scalar → Bool := RustUnicodeProperties.escapePolicy expandedTables

theorem policies_eq : compressedPolicy = expandedPolicy := by
  funext value
  exact RustUnicodeProperties.escapePolicy_eq_of_agreement _ _ value
    (tables_agreement value.val value.property.1)

theorem character_format_eq (value : Scalar) :
    RustUnicodeProperties.formatChar compressedTables value =
      RustUnicodeProperties.formatChar expandedTables value :=
  RustUnicodeProperties.formatChar_eq_of_agreement _ _ value
    (tables_agreement value.val value.property.1)

theorem character_format_eq_encode (value : Scalar) :
    RustUnicodeProperties.formatChar compressedTables value =
      RustDebugChar.encode (compressedPolicy value) value :=
  RustUnicodeProperties.formatChar_eq_encode compressedTables value

theorem character_prefix_recovery (value : Scalar) (suffix : List Char) :
    RustDebugChar.parse
      (RustUnicodeProperties.formatChar compressedTables value ++ suffix) =
      some (value, suffix) :=
  RustUnicodeProperties.parse_formatChar_append compressedTables value suffix

theorem character_format_eq_iff (left right : Scalar) :
    RustUnicodeProperties.formatChar compressedTables left =
      RustUnicodeProperties.formatChar compressedTables right ↔ left = right := by
  constructor
  · exact RustUnicodeProperties.formatChar_eq_imp _ _
  · intro h
    subst right
    rfl

/-- Replacing compressed lookup by explicit boundary parity preserves the
complete canonical-key string, including every nested scalar spelling. -/
theorem text_eq (r : Expr) :
    RustDebugText.render compressedPolicy r =
      RustDebugText.render expandedPolicy r := by
  rw [policies_eq]

theorem byteKey_eq (r : Expr) :
    RustDebugOrder.byteKey compressedPolicy r =
      RustDebugOrder.byteKey expandedPolicy r := by
  rw [policies_eq]

theorem candidateCompare_eq (scoreCap : Nat) (left right : Expr) :
    RustDebugOrder.candidateCompare scoreCap compressedPolicy left right =
      RustDebugOrder.candidateCompare scoreCap expandedPolicy left right := by
  rw [policies_eq]

theorem rank_eq (scoreCap : Nat) (entries : List Expr) :
    RustDebugOrder.rank scoreCap compressedPolicy entries =
      RustDebugOrder.rank scoreCap expandedPolicy entries := by
  rw [policies_eq]

/-- Exact equality of bounded, root-filtered candidate lists. There is no
caller-supplied renderer equality or table-layout premise. -/
theorem select_eq (scoreCap : Nat) (left right : Expr) (requested : Nat) :
    RustDebugOrder.select scoreCap compressedPolicy left right requested =
      RustDebugOrder.select scoreCap expandedPolicy left right requested := by
  rw [policies_eq]

theorem text_recovery (r : Expr) :
    RustDebugText.decode (RustDebugText.render compressedPolicy r) =
      some (RustSourceKey.key r) :=
  RustDebugText.decode_render compressedPolicy r

theorem byteKey_eq_iff_key_eq (left right : Expr) :
    RustDebugOrder.byteKey compressedPolicy left =
      RustDebugOrder.byteKey compressedPolicy right ↔
      RustSourceKey.key left = RustSourceKey.key right :=
  RustDebugOrder.byteKey_eq_iff_key_eq compressedPolicy left right

end RegexRel.RustUnicodeClassifier
