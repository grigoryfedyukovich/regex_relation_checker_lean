module

public import RegexRel.RustDebugFullBridge
public import RegexRel.RustDebugFullDecode
public import RegexRel.RustUtf8Order
public import RegexRel.RustDebugDerivedIntegration

@[expose] public section

/-!
# The normalizer's full-expression Debug comparison

Fix04 orders alternatives by ordinary Debug text of complete `Expr` values,
including all source spans. The source-shaped formatter is used directly here;
unsigned UTF-8 comparison is related to Lean's string order. Recovery of the
full grammar makes this order antisymmetric on expressions themselves.
-/

namespace RegexRel.RustDebugFullOrder

open RustAstAdapter (Expr Span zeroSpan)

/-- Full `Expr` Debug output, retaining current and descendant spans. -/
def exprString (r : Expr) : String :=
  String.ofList (RustDebugDerived.exprChars RustDebugDerived.sourcePrimitives r)

/-- Bare `ExprKind` Debug output; only the current node's span is absent. -/
def kindString (r : Expr) : String :=
  String.ofList (RustDebugDerived.kindChars RustDebugDerived.sourcePrimitives r)

theorem kindString_eq_derived (r : Expr) :
    kindString r = RustDebugDerivedIntegration.kindString r := rfl

/-- The canonical key helper is recovered by recursively clearing spans first. -/
theorem kindString_key_eq_structuralKey (r : Expr) :
    kindString (RustSourceKey.key r) = RustDebugDerivedIntegration.structuralKey r := rfl

theorem exprString_eq_render (r : Expr) :
    exprString r = RustDebugText.renderAtoms RustUnicodeSearchClassifier.binaryPolicy
      (RustDebugFullAtoms.exprAtoms r) := by
  rw [exprString, RustDebugFullBridge.source_exprChars_eq_renderChars]
  rfl

theorem kindString_eq_render (r : Expr) :
    kindString r = RustDebugText.renderAtoms RustUnicodeSearchClassifier.binaryPolicy
      (RustDebugFullAtoms.atoms r) := by
  rw [kindString, RustDebugFullBridge.source_kindChars_eq_renderChars]
  rfl

/-- The source-shaped formatter is decoded back to the complete input. -/
@[simp] theorem decodeText_exprString (r : Expr) :
    RustDebugFullDecode.decodeText (exprString r) = some r := by
  rw [exprString_eq_render, RustDebugFullDecode.decodeText_renderAtoms]

@[simp] theorem decodeKindText_kindString (r : Expr) :
    RustDebugFullDecode.decodeKindText (kindString r) = some (r.withSpan zeroSpan) := by
  rw [kindString_eq_render, RustDebugFullDecode.decodeKindText_renderAtoms]

theorem exprString_injective : Function.Injective exprString := by
  intro left right h
  apply RustDebugFullDecode.exprAtoms_injective
  apply RustDebugText.renderAtoms_injective RustUnicodeSearchClassifier.binaryPolicy
  simpa only [exprString_eq_render] using h

theorem exprString_eq_iff (left right : Expr) :
    exprString left = exprString right ↔ left = right :=
  ⟨fun h => exprString_injective h, congrArg exprString⟩

theorem kindString_eq_iff_withSpan_eq (left right : Expr) :
    kindString left = kindString right ↔
      left.withSpan zeroSpan = right.withSpan zeroSpan := by
  rw [kindString_eq_render, kindString_eq_render, RustDebugText.renderAtoms_eq_iff,
    RustDebugFullDecode.atoms_eq_iff_withSpan_eq]

theorem kindString_eq_iff_sameKind (left right : Expr) :
    kindString left = kindString right ↔ left.sameKind right = true := by
  rw [kindString_eq_iff_withSpan_eq]
  simp only [Expr.sameKind, decide_eq_true_eq]

theorem sameKind_eq_decide_kindString (left right : Expr) :
    left.sameKind right = decide (kindString left = kindString right) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, kindString_eq_iff_sameKind]

@[simp] theorem kindString_withSpan (r : Expr) (span : Span) :
    kindString (r.withSpan span) = kindString r := by
  simp only [kindString, RustDebugDerived.kindChars_withSpan]

theorem kindString_equal_erase {left right : Expr}
    (h : kindString left = kindString right) : left.erase = right.erase :=
  Expr.sameKind_erase left right ((kindString_eq_iff_sameKind left right).mp h)

theorem kindString_equal_denote {left right : Expr}
    (h : kindString left = kindString right) : left.denote = right.denote :=
  Expr.sameKind_denote left right ((kindString_eq_iff_sameKind left right).mp h)

/-- The source string comparison, spelled out as unsigned UTF-8 bytes. -/
def compareExpr (left right : Expr) : Ordering :=
  RustUtf8Order.compareUtf8 (exprString left) (exprString right)

theorem compareExpr_eq_text (left right : Expr) :
    compareExpr left right = compare (exprString left) (exprString right) :=
  RustUtf8Order.compareUtf8_eq_compare _ _

theorem compareExpr_eq_bytes (left right : Expr) :
    compareExpr left right =
      compare (RustUtf8Order.bytes (exprString left))
        (RustUtf8Order.bytes (exprString right)) := rfl

theorem compareExpr_eq_iff (left right : Expr) :
    compareExpr left right = .eq ↔ left = right := by
  rw [compareExpr_eq_text, Std.compare_eq_eq_iff_eq, exprString_eq_iff]

@[simp] theorem compareExpr_self (r : Expr) : compareExpr r r = .eq :=
  (compareExpr_eq_iff r r).mpr rfl

/-- Non-strict comparison passed to the verified reference sort. -/
def le (left right : Expr) : Bool := (compareExpr left right).isLE

def Ordered (left right : Expr) : Prop := exprString left ≤ exprString right

theorem le_eq_decide (left right : Expr) :
    le left right = decide (exprString left ≤ exprString right) := by
  apply Bool.eq_iff_iff.mpr
  rw [le, compareExpr_eq_text]
  simpa only [decide_eq_true_eq, LinearOrder.compare_eq_compareOfLessAndEq] using
    (isLE_compareOfLessAndEq (α := String) _root_.le_antisymm not_le _root_.le_total
      (x := exprString left) (y := exprString right))

theorem le_iff (left right : Expr) : le left right = true ↔ Ordered left right := by
  simp only [le_eq_decide, decide_eq_true_eq, Ordered]

@[simp] theorem le_refl (r : Expr) : le r r = true := by
  simp only [le_eq_decide, le_rfl, decide_true]

theorem ordered_trans {a b c : Expr} (hab : Ordered a b) (hbc : Ordered b c) :
    Ordered a c := _root_.le_trans hab hbc

theorem ordered_total (a b : Expr) : Ordered a b ∨ Ordered b a :=
  _root_.le_total _ _

theorem ordered_antisymm {a b : Expr} (hab : Ordered a b) (hba : Ordered b a) :
    a = b := exprString_injective (_root_.le_antisymm hab hba)

theorem le_trans {a b c : Expr} (hab : le a b = true) (hbc : le b c = true) :
    le a c = true :=
  (le_iff a c).mpr (ordered_trans ((le_iff a b).mp hab) ((le_iff b c).mp hbc))

theorem le_total (a b : Expr) : le a b = true ∨ le b a = true := by
  simpa only [le_iff] using ordered_total a b

theorem le_antisymm {a b : Expr} (hab : le a b = true) (hba : le b a = true) :
    a = b := ordered_antisymm ((le_iff a b).mp hab) ((le_iff b a).mp hba)

/-- The concrete full-expression byte order agrees with the text predicate. -/
theorem le_eq_bytes (left right : Expr) :
    le left right = decide (RustUtf8Order.bytes (exprString left) ≤
      RustUtf8Order.bytes (exprString right)) := by
  simp only [RustUtf8Order.bytes_le_iff, le_eq_decide]

end RegexRel.RustDebugFullOrder
