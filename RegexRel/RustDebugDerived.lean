module

public import RegexRel.RustDebugBuilder
public import RegexRel.RustDebugDecimal
public import RegexRel.RustUnicodeSearchClassifier

@[expose] public section

/-!
# Independent ordinary derived Debug layouts

These functions follow the source constructor names, declaration order and
ordinary struct/tuple/list builders. They preserve every stored span, including
nested expressions. Their definitions do not call the typed-atom renderer.
The decimal and character leaves are explicit parameters, with source-oriented
primitive implementations related separately to the proved codecs.
-/

namespace RegexRel.RustDebugDerived

open RustAstAdapter
open RustDebugBuilder

structure Primitives where
  decimal : Nat → Chars
  character : Scalar → Chars

def codecPrimitives (policy : Scalar → Bool) : Primitives where
  decimal := RustDebugRadix.encodeDecimal
  character := fun value => RustDebugChar.encode (policy value) value

def sourcePrimitives : Primitives where
  decimal := RustDebugDecimal.format
  character := RustUnicodeProperties.formatChar RustUnicodeSearchClassifier.binaryTables

theorem sourcePrimitives_eq_codec :
    sourcePrimitives = codecPrimitives RustUnicodeSearchClassifier.binaryPolicy := by
  apply congrArg₂ Primitives.mk
  · funext value
    exact RustDebugDecimal.format_eq_encodeDecimal value
  · funext value
    exact RustUnicodeSearchClassifier.character_format_eq_encode value

def optionChars (ops : Primitives) : Option Nat → Chars
  | none => "None".toList
  | some value => tupleChars "Some".toList [ops.decimal value]

def spanChars (ops : Primitives) (span : Span) : Chars :=
  recordChars "Span".toList
    [("start".toList, ops.decimal span.start), ("end".toList, ops.decimal span.stop)]

def intervalChars (ops : Primitives) (interval : Interval) : Chars :=
  recordChars "Interval".toList
    [("start".toList, ops.decimal interval.lo), ("end".toList, ops.decimal interval.hi)]

def setChars (ops : Primitives) (intervals : List Interval) : Chars :=
  recordChars "CharSet".toList
    [("intervals".toList, listChars (intervals.map (intervalChars ops)))]

mutual
  def kindChars (ops : Primitives) : Expr → Chars
    | .empty _ => "Empty".toList
    | .literal value _ => tupleChars "Literal".toList [ops.character value]
    | .charSet set _ => tupleChars "CharSet".toList [setChars ops set.val]
    | .concat parts _ => tupleChars "Concat".toList [listChars (exprsChars ops parts)]
    | .alt branches _ => tupleChars "Alt".toList [listChars (exprsChars ops branches)]
    | .repeat body lo hi _ =>
        recordChars "Repeat".toList
          [("expr".toList, recordChars "Expr".toList
            [("kind".toList, kindChars ops body), ("span".toList, spanChars ops body.span)]),
           ("min".toList, ops.decimal lo), ("max".toList, optionChars ops hi)]
    | .anchorStart _ => "AnchorStart".toList
    | .anchorEnd _ => "AnchorEnd".toList
  termination_by r => sizeOf r
  decreasing_by all_goals simp_wf; all_goals omega

  def exprsChars (ops : Primitives) : List Expr → List Chars
    | [] => []
    | r :: rs =>
        recordChars "Expr".toList
          [("kind".toList, kindChars ops r), ("span".toList, spanChars ops r.span)] ::
            exprsChars ops rs
  termination_by rs => sizeOf rs
  decreasing_by all_goals simp_wf; all_goals omega
end

def exprChars (ops : Primitives) (r : Expr) : Chars :=
  recordChars "Expr".toList
    [("kind".toList, kindChars ops r), ("span".toList, spanChars ops r.span)]

theorem exprsChars_eq_map (ops : Primitives) (rs : List Expr) :
    exprsChars ops rs = rs.map (exprChars ops) := by
  induction rs with
  | nil => simp [exprsChars]
  | cons r rs ih => simp [exprsChars, exprChars, ih]

theorem kindChars_withSpan (ops : Primitives) (r : Expr) (span : Span) :
    kindChars ops (r.withSpan span) = kindChars ops r := by
  cases r <;> simp only [Expr.withSpan, kindChars]

@[simp] theorem exprChars_source_eq_codec (r : Expr) :
    exprChars sourcePrimitives r =
      exprChars (codecPrimitives RustUnicodeSearchClassifier.binaryPolicy) r := by
  rw [sourcePrimitives_eq_codec]

@[simp] theorem kindChars_source_eq_codec (r : Expr) :
    kindChars sourcePrimitives r =
      kindChars (codecPrimitives RustUnicodeSearchClassifier.binaryPolicy) r := by
  rw [sourcePrimitives_eq_codec]

end RegexRel.RustDebugDerived
