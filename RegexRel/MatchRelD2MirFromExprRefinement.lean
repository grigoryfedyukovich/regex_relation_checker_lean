module

public import RegexRel.MatchRelD2MirFromExprCaptured
public import RegexRel.MatchRelA3CharsetConstructRefine
public import RegexRel.MatchRelD1MirConstructRefine

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open MatchRelD2MirRepeat (ConstructorCalls ConstructorExact modelConstructors)
open MatchRelD2MirFromExprCaptured (captured captured_dispatch emptyConcatChanged emptyAltChanged
  anchorChanged literalChanged minimumChanged)
open MatchRelD2MirRegLeaves (capturedStar captured_star_exact atom_exact)
open MatchRelA3Charset (pinnedSingleton pinnedInterval intervalBox pinnedVectorCalls
  pinned_singleton_exact pinned_empty_clone_and_test)
open MatchRelD1MirConstruct (concatImage capturedConstruct modeledAlt captured_concat_exact modeled_alt_exact)

def capturedConstructors : ConstructorCalls :=
  ⟨concatImage capturedConstruct, modeledAlt, capturedStar,
    MatchRelD2MirRegLeavesCaptured.atom.run id .null (fun ranges => (pinnedVectorCalls.emptyTest ranges).getD false),
    id, .eps, .null⟩

theorem captured_constructors_exact : ConstructorExact capturedConstructors := by
  refine ⟨fun parts _ => captured_concat_exact parts, fun parts _ => modeled_alt_exact parts,
    fun body _ => captured_star_exact body, ?_, fun _ => rfl, rfl, rfl⟩
  exact atom_exact MatchRelD2MirRegLeavesCaptured.atom MatchRelD2MirRegLeavesCaptured.captured_atom_drop
    id (fun _ => rfl) .null rfl _ (fun ranges => by rw [(pinned_empty_clone_and_test ranges).2.2]; rfl)

def capturedCharsets (address : UInt64) : CharsetCalls :=
  ⟨fun scalar => (pinnedSingleton.run pinnedInterval intervalBox id (some address) scalar scalar).toOption,
    pinnedVectorCalls.cloneSet⟩

theorem captured_charsets_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0) :
    CharsetExact (capturedCharsets address) := by
  refine ⟨?_, fun ranges => (pinned_empty_clone_and_test ranges).2.1⟩
  intro scalar
  change (pinnedSingleton.run pinnedInterval intervalBox id (some address) scalar scalar).toOption = _
  rw [pinned_singleton_exact scalar address aligned live id]
  rfl

def capturedFromExpr (address : UInt64) (reserve : Nat → Bool) (wordMax : Nat)
    (expression : Expr) : Option Reg :=
  captured.run ⟨capturedConstructors, capturedCharsets address, reserve, wordMax⟩ expression

theorem captured_from_expr_exact (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (reserve : Nat → Bool) (wordMax : Nat) (expression : Expr)
    (reserved : Reserved reserve wordMax expression) :
    capturedFromExpr address reserve wordMax expression = some (Reg.fromExpr expression) :=
  source_converter_exact captured captured_dispatch.1 captured_dispatch.2.1 captured_dispatch.2.2.1
    captured_dispatch.2.2.2.1 captured_dispatch.2.2.2.2 _ captured_constructors_exact
    (captured_charsets_exact address aligned live) expression reserved

/-- The executable converter hands both residual workers the same
    structural, normalized key and whole-string denotation as the AST
    model. The observed key is derived directly from the decoded converter. -/
theorem captured_from_expr_coherent (address : UInt64)
    (aligned : address &&& (intervalBox.alignment - 1) = 0) (live : address ≠ 0)
    (reserve : Nat → Bool) (wordMax : Nat) (expression : Expr)
    (reserved : Reserved reserve wordMax expression) :
    ∃! key, capturedFromExpr address reserve wordMax expression = some key ∧
      key.Normal ∧ key.denote = expression.denote := by
  let key := Reg.fromExpr expression
  have ran := captured_from_expr_exact address aligned live reserve wordMax expression reserved
  exact ⟨key, ⟨ran, Reg.fromExpr_normal expression, Reg.fromExpr_correct expression⟩,
    fun _ result => Option.some.inj (result.1.symm.trans ran)⟩

theorem captured_converter_mutations :
    let calls : Calls := ⟨modelConstructors, modelCharsets, fun _ => true, 64⟩
    let span : RustAstAdapter.Span := ⟨0, 3⟩
    let literal : Expr := .literal (RustDebugChar.ofChar '雪') span
    let body : Reg := .atom [⟨38634, 38634⟩]
    captured.run calls (.concat [] span) = some .eps ∧
      emptyConcatChanged.run calls (.concat [] span) = some .null ∧
      captured.run calls (.alt [] span) = some .null ∧
      emptyAltChanged.run calls (.alt [] span) = some .eps ∧
      captured.run calls (.anchorStart span) = some .eps ∧
      anchorChanged.run calls (.anchorStart span) = some .null ∧
      captured.run calls literal = some body ∧
      literalChanged.run calls literal = some (.atom [⟨97, 97⟩]) ∧
      captured.run calls (.repeat literal 1 none span) = some (.concat [body, .star body]) ∧
      minimumChanged.run calls (.repeat literal 1 none span) = some (.star body) := by
  decide +kernel

end RegexRel.MatchRelD2MirFromExpr
