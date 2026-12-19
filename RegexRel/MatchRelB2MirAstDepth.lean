module

public import RegexRel.MatchRelB2MirSafetyCases

@[expose] public section
namespace RegexRel.MatchRelB2MirSafety

open RegexSourceLanguage (Policy Form Boundary interpret interpretList)
open RustParserRecursive (Parsed)
open RustAstAdapter (Expr Span)

def nestedConcat : Nat → Form
  | 0 => .raw 'a'
  | n + 1 => .concat [.group (nestedConcat n), .raw 'a']

def concatPattern (n : Nat) : String := String.ofList (nestedConcat n).spelling

def concatShape : Nat → Boundary
  | 0 => .plain
  | n + 1 => .concat [concatShape n, .plain]

def concatMeaning : Nat → PublicAst CharClass
  | 0 => .atom (literal 97)
  | n + 1 => .concat [concatMeaning n, .atom (literal 97)]

theorem concat_pattern_bytes (n : Nat) : (concatPattern n).utf8ByteSize = 3 * n + 1 := by
  unfold concatPattern
  rw [← RustParserStream.byte_width_exact]
  induction n with
  | zero => rw [nestedConcat, Form.spelling]; rfl
  | succ n ih =>
    simp only [nestedConcat, Form.spelling, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [byte_width_append, List.cons_append, RustParserStream.byteWidth, byte_width_append, ih]
    change 1 + (3 * n + 1 + 1) + 1 = _
    omega

private theorem concat_shape (n : Nat) : (nestedConcat n).boundary = concatShape n := by
  induction n with
  | zero => simp [nestedConcat, Form.boundary, concatShape]
  | succ n ih => simp [nestedConcat, Form.boundary, Form.boundaries, concatShape, ih]

private theorem shape_anchor_free (n : Nat) : (concatShape n).hasAnchor = false := by
  induction n with
  | zero => simp [concatShape, Boundary.hasAnchor]
  | succ n ih =>
    simp [concatShape, Boundary.hasAnchor, Boundary.hasAnchorList, ih]

private theorem shape_admitted (n : Nat) : (concatShape n).atRoot = true := by
  cases n with
  | zero => simp [concatShape, Boundary.atRoot]
  | succ n =>
    rw [concatShape, Boundary.atRoot]
    cases n <;>
      simp [concatShape, List.zipIdx_cons, Boundary.hasAnchor, Boundary.hasAnchorList, shape_anchor_free]

private theorem concat_meaning (p : Policy) (n : Nat) :
    interpret p (nestedConcat n) = .ok (concatMeaning n) := by
  have a : interpret p (.raw 'a') = .ok (.atom (literal 97)) := by
    have acceptedAscii : RegexSourceLanguage.acceptsChar p 'a' = true := by
      unfold RegexSourceLanguage.acceptsChar
      cases p.alphabet <;> decide
    simp [interpret, RegexSourceLanguage.resolveEscape, acceptedAscii, Except.map, RegexSourceLanguage.ordinary]
  induction n with
  | zero => exact a
  | succ n ih =>
    simp [nestedConcat, concatMeaning, interpret, interpretList, ih, a, Form.piece,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]

/-- A root-to-descendant path of concatenations. The source nested-anchor
    validator visits the first child before any sibling, and recursively
    retains one caller for each such node. -/
inductive FirstConcatPath : Expr → Nat → Prop where
  | root (expr : Expr) : FirstConcatPath expr 0
  | child (expr : Expr) (rest : List Expr) (span : Span) (n : Nat) :
      FirstConcatPath expr n → FirstConcatPath (.concat (expr :: rest) span) (n + 1)

private theorem path_from_boundary (expr : Expr) (n : Nat)
    (shape : RustParserSound.exprBoundary expr = concatShape n) : FirstConcatPath expr n := by
  induction n generalizing expr with
  | zero => exact .root expr
  | succ n ih =>
    cases expr <;> simp [RustParserSound.exprBoundary, concatShape] at shape
    rename_i parts span
    cases parts with
    | nil => simp at shape
    | cons first rest =>
      have firstShape := congrArg List.head? shape
      change some (RustParserSound.exprBoundary first) = some (concatShape n) at firstShape
      exact .child first rest span n (ih first (Option.some.inj firstShape))

theorem parser_produces_concat_path (p : Policy) (n : Nat) :
    ∃ out, MatchRelB2MirEndpoint.inner p (concatPattern n) = .ok out ∧ FirstConcatPath out.expr n := by
  let f := nestedConcat n
  let input := concatPattern n
  let meaning := concatMeaning n
  have expected := concat_meaning p n
  have spelled : f.spelling = input.toList := by simp [concatPattern, input, f]
  have admission : f.boundary.atRoot = true := by
    unfold f
    rw [concat_shape]
    exact shape_admitted n
  obtain ⟨out, whole, _, _, shape⟩ :=
    RustParserSound.interpreted_form_runs p input f meaning spelled expected
  obtain ⟨checked, valid, _, _⟩ :=
    RustParserSound.admitted_form_parses p input f meaning spelled admission expected
  have same : checked = out := by
    unfold RustParserAnchors.checkedWhole at valid
    rw [whole] at valid
    simp only [bind, Bind.bind, Except.bind] at valid
    split at valid
    · exact (Except.ok.inj valid).symm
    · cases valid
  subst checked
  refine ⟨out, ?_, path_from_boundary out.expr n (shape.trans (concat_shape n))⟩
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
    MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
    MatchRelB2MirParseRefine.captured_inner]
  exact (ParserSites.parse_ok ..).mpr valid

def constructedRepeat : Nat → Expr
  | 0 => .literal (RustDebugChar.ofChar 'a') ⟨0, 1⟩
  | n + 1 => .repeat (constructedRepeat n) 0 none ⟨0, 1⟩

inductive RepeatPath : Expr → Nat → Prop where
  | root (expr : Expr) : RepeatPath expr 0
  | child (expr : Expr) (lo : Nat) (hi : Option Nat) (span : Span) (n : Nat) :
      RepeatPath expr n → RepeatPath (.repeat expr lo hi span) (n + 1)

theorem public_repeat_depth (n : Nat) : RepeatPath (constructedRepeat n) n ∧
    RustNfaCompile.SourceAdmissible wordLimit (constructedRepeat n) := by
  induction n with
  | zero => exact ⟨.root _, by simp [RustNfaCompile.SourceAdmissible, constructedRepeat, RustNfaCompile.plan]⟩
  | succ n ih =>
    refine ⟨.child _ _ _ _ n ih.1, ?_⟩
    have prior := ih.2
    unfold RustNfaCompile.SourceAdmissible at prior ⊢
    simp [constructedRepeat, RustNfaCompile.plan, prior]


end RegexRel.MatchRelB2MirSafety
