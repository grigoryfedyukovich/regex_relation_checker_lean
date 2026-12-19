module

public import RegexRel.MatchRelD2MirRepeatRefinement

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open MatchRelD2MirRepeat (ConstructorCalls ConstructorExact captured_repeat_exact)

structure CharsetCalls where
  singleton : Scalar → Option (List Interval)
  cloneSet : List Interval → Option (List Interval)

structure CharsetExact (sets : CharsetCalls) : Prop where
  singleton : ∀ scalar, sets.singleton scalar = some [⟨scalar.val, scalar.val⟩]
  cloneSet : ∀ ranges, sets.cloneSet ranges = some ranges

def modelCharsets : CharsetCalls := ⟨fun scalar => some [⟨scalar.val, scalar.val⟩], some⟩

theorem model_charsets_exact : CharsetExact modelCharsets :=
  ⟨fun _ => rfl, fun _ => rfl⟩

structure Control where
  concatEmptyEpsilon : Bool
  altEmptyNull : Bool
  anchorStartEpsilon : Bool
  literalScalarFromAst : Bool
  repeatLowerFromAst : Bool
  deriving DecidableEq

structure Calls where
  constructors : ConstructorCalls
  charsets : CharsetCalls
  reserve : Nat → Bool
  wordMax : Nat

mutual
  def Control.run (control : Control) (calls : Calls) : Expr → Option Reg
    | .empty _ | .anchorEnd _ => some calls.constructors.epsilon
    | .anchorStart _ =>
      some (if control.anchorStartEpsilon then calls.constructors.epsilon else calls.constructors.nullValue)
    | .literal scalar _ =>
      (calls.charsets.singleton (if control.literalScalarFromAst then scalar else RustDebugChar.ofChar 'a')).map
        calls.constructors.atom
    | .charSet set _ => (calls.charsets.cloneSet set.val).map calls.constructors.atom
    | .concat [] _ =>
      some (if control.concatEmptyEpsilon then calls.constructors.epsilon else calls.constructors.nullValue)
    | .concat (head :: rest) _ =>
      (control.collect calls (head :: rest)).map calls.constructors.concat
    | .alt [] _ =>
      some (if control.altEmptyNull then calls.constructors.nullValue else calls.constructors.epsilon)
    | .alt (head :: rest) _ =>
      (control.collect calls (head :: rest)).map calls.constructors.alternate
    | .repeat body lower upper _ => do
      let key ← control.run calls body
      MatchRelD2MirRepeatCaptured.captured.run calls.constructors calls.reserve calls.wordMax
        key (if control.repeatLowerFromAst then lower else 0) upper
  termination_by expression => sizeOf expression
  decreasing_by
    all_goals simp_wf
    all_goals omega

  def Control.collect (control : Control) (calls : Calls) : List Expr → Option (List Reg)
    | [] => some []
    | head :: rest => do
      let first ← control.run calls head
      let next ← control.collect calls rest
      some (first :: next)
  termination_by expressions => sizeOf expressions
  decreasing_by
    all_goals simp_wf
    omega
end

mutual
  /-- Only repeats visited in the input tree require a reservation. The
      constructor contracts account for successful lower allocations. -/
  def Reserved (reserve : Nat → Bool) (wordMax : Nat) : Expr → Prop
    | .concat parts _ | .alt parts _ => ReservedList reserve wordMax parts
    | .repeat body lower _ _ =>
      reserve (min wordMax (lower + 1)) = true ∧ Reserved reserve wordMax body
    | _ => True
  termination_by expression => sizeOf expression
  decreasing_by
    all_goals simp_wf
    all_goals omega

  def ReservedList (reserve : Nat → Bool) (wordMax : Nat) : List Expr → Prop
    | [] => True
    | head :: rest => Reserved reserve wordMax head ∧ ReservedList reserve wordMax rest
  termination_by expressions => sizeOf expressions
  decreasing_by
    all_goals simp_wf
    omega
end

theorem source_converter_exact (control : Control)
    (emptyConcat : control.concatEmptyEpsilon = true) (emptyAlt : control.altEmptyNull = true)
    (anchorStart : control.anchorStartEpsilon = true) (literal : control.literalScalarFromAst = true)
    (repeatLower : control.repeatLowerFromAst = true)
    (calls : Calls) (constructors : ConstructorExact calls.constructors)
    (charsets : CharsetExact calls.charsets) (expression : Expr)
    (reserved : Reserved calls.reserve calls.wordMax expression) :
    control.run calls expression = some (Reg.fromExpr expression) := by
  revert reserved
  induction expression using Expr.rec
      (motive_2 := fun expressions => ReservedList calls.reserve calls.wordMax expressions →
        control.collect calls expressions = some (expressions.map Reg.fromExpr)) with
  | empty _ | anchorEnd _ =>
    intro reserved
    simp [Control.run, Reg.fromExpr, constructors.epsilon]
  | anchorStart _ =>
    intro reserved
    simp [Control.run, Reg.fromExpr, anchorStart, constructors.epsilon]
  | literal scalar span =>
    intro reserved
    simp [Control.run, Reg.fromExpr, literal, charsets.singleton, constructors.atom]
  | charSet set span =>
    intro reserved
    simp [Control.run, Reg.fromExpr, charsets.cloneSet, constructors.atom]
  | concat parts span ih =>
    intro reserved
    have ready := ih (by simpa only [Reserved] using reserved)
    have children (key : Reg) (member : key ∈ parts.map Reg.fromExpr) : key.Normal := by
      obtain ⟨child, _, rfl⟩ := List.mem_map.mp member
      exact Reg.fromExpr_normal child
    cases parts with
    | nil => simp [Control.run, emptyConcat, Reg.fromExpr, Reg.mkConcat, Reg.flattenConcat, constructors.epsilon]
    | cons head rest => simp only [Control.run, ready, Option.map_some, constructors.concat _ children, Reg.fromExpr]
  | alt parts span ih =>
    intro reserved
    have ready := ih (by simpa only [Reserved] using reserved)
    have children (key : Reg) (member : key ∈ parts.map Reg.fromExpr) : key.Normal := by
      obtain ⟨child, _, rfl⟩ := List.mem_map.mp member
      exact Reg.fromExpr_normal child
    cases parts with
    | nil => simp [Control.run, emptyAlt, Reg.fromExpr, Reg.mkAlt, Reg.canonicalAlt,
        Reg.flattenAlt, constructors.nullValue]
    | cons head rest => simp only [Control.run, ready, Option.map_some, constructors.alternate _ children, Reg.fromExpr]
  | «repeat» body lower upper span ih =>
    intro reserved
    have ready : calls.reserve (min calls.wordMax (lower + 1)) = true ∧ Reserved calls.reserve calls.wordMax body := by
      simpa only [Reserved] using reserved
    simp [Control.run, ih ready.2, repeatLower, captured_repeat_exact _ constructors _ _
      (Reg.fromExpr body) (Reg.fromExpr_normal body), ready.1, Reg.fromExpr]
  | nil => simp [Control.collect]
  | cons head rest ihHead ihRest =>
    rename_i reserved
    have ready : Reserved calls.reserve calls.wordMax head ∧ ReservedList calls.reserve calls.wordMax rest := by
      simpa only [ReservedList] using reserved
    simp [Control.collect, ihHead ready.1, ihRest ready.2]

end RegexRel.MatchRelD2MirFromExpr
