module

public import RegexRel.MatchRelB2MirClassNative

@[expose] public section
namespace RegexRel.MatchRelB2MirFullParser

open ParserSites
open RegexSourceLanguage (Policy ordinary)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (sourceSpan)
open RustAstAdapter (Expr)

def literalNode (p : Policy) (s : String) (i : Nat) (c : Char) : Result Parsed :=
  match MatchRelB2MirLiteralCaptured.captured.run p c (sourceSpan s i (i + 1)) with
  | .ok expression => .ok ⟨expression, i + 1⟩
  | .error error => .error (decline .nonAlphabetLiteral error.span error.message .unicode)

theorem ordinary_nonmember (c : Char) (h : ordinary c = true) :
    c ∉ ['(', ')', '[', '.', '\\', '^', '$', '*', '+', '?', '{', '|'] := by
  simpa [ordinary] using h

theorem ordinary_leaf (p : Policy) (s : String) (i : Nat) (c : Char) (h : ordinary c = true) :
    literalNode p s i c = leafAt p s i c := by
  have excluded := ordinary_nonmember c h
  have noBracket : c ≠ '[' := by intro eq; subst c; exact excluded (by simp)
  have noEscape : c ≠ '\\' := by intro eq; subst c; exact excluded (by simp)
  have raw : RustParserRecursive.leafNode p s i c =
      if RegexSourceLanguage.acceptsChar p c then
        .ok ⟨.literal (RustDebugChar.ofChar c) (sourceSpan s i (i + 1)), i + 1⟩
      else .error ⟨.nonAlphabetLiteral, sourceSpan s i (i + 1)⟩ := by
    unfold RustParserRecursive.leafNode
    split <;> simp_all [ordinary]
  rw [literalNode, MatchRelB2MirLiteralRefine.captured_policy_literal, leafAt,
    ite_eq_right noBracket, ite_eq_right noEscape, raw]
  cases RegexSourceLanguage.acceptsChar p c <;> rfl

def atom (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  match nextChar input i with
  | some c => if ordinary c then literalNode p input i c else MatchRelB2MirClassRefine.atom p input inner i
  | none => MatchRelB2MirClassRefine.atom p input inner i

theorem atom_exact (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    atom p input inner i = MatchRelB2MirClassRefine.atom p input inner i := by
  unfold atom
  cases read : nextChar input i with
  | none => rfl
  | some c =>
    change (if ordinary c then literalNode p input i c else MatchRelB2MirClassRefine.atom p input inner i) = _
    by_cases plain : ordinary c = true
    · have notGroup : c ≠ '(' := by
        intro eq
        subst c
        exact ordinary_nonmember '(' plain (by simp)
      rw [ite_eq_left plain, ordinary_leaf p input i c plain, MatchRelB2MirClassRefine.atom_exact,
        MatchRelB2MirEscapeRefine.atom_exact, MatchRelB2MirAtomRefine.captured_atom_step, atomStep, read]
      split <;> simp_all
    · rw [ite_eq_right plain]

def layer (p : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer p input fuel
    let grammar := MatchRelB2MirGrammarCaptured.captured
    let count := MatchRelB2MirCountCaptured.captured
    ⟨atom p input prev.alt, MatchRelB2MirCountRefine.concatWith count grammar p input prev.leaf prev.cat,
      grammar.branches input prev.cat prev.branches, MatchRelB2MirGrammar.alternate input prev.cat prev.branches⟩

theorem layer_exact (p : Policy) (input : String) (fuel : Nat) :
    layer p input fuel = MatchRelB2MirClassRefine.layer p input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirClassRefine.layer, ih]
    dsimp only
    congr 1
    funext i
    exact atom_exact p input _ i

def fullAlt : MatchRelB2MirParse.Alt := fun p =>
  (layer p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem full_alt_exact : fullAlt = MatchRelB2MirClassRefine.classAlt := by
  funext p
  unfold fullAlt MatchRelB2MirClassRefine.classAlt
  rw [layer_exact]

def parse (p : Policy) (input : String) : Except MatchRelB2MirParse.Error Expr :=
  match MatchRelB2MirCaptured.captured.inner fullAlt p input with
  | .ok x => .ok x.expr
  | .error f => .error (MatchRelB2MirCaptured.captured.withDefaultHint (MatchRelB2MirWire.nativeError f))

theorem parse_exact (p : Policy) (input : String) :
    parse p input =
      match ParserSites.parse p input with
      | .ok x => .ok x.expr
      | .error f =>
        let location := MatchCLI.locationOf f.report
        .error ⟨MatchCLI.severity f.report, MatchCLI.messageOf f.report,
          ⟨location.start, location.stop⟩, some (MatchCLI.guidance f.report)⟩ := by
  have h := MatchRelB2MirClassRefine.full_wire_exact p input
  rw [parse, full_alt_exact]
  exact h.trans (MatchRelB2MirWire.public_parse_exact p input)


end RegexRel.MatchRelB2MirFullParser
