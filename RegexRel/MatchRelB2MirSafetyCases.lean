module

public import RegexRel.MatchRelB2MirSafety

@[expose] public section
namespace RegexRel.MatchRelB2MirSafety

open RegexSourceLanguage (Policy Form interpret)
open RustParserRecursive (Parsed)
open RustParserStream (byteWidth)

def groups : Nat → Form
  | 0 => .raw 'a'
  | n + 1 => .group (groups n)

def starredGroups : Nat → Form
  | 0 => .raw 'a'
  | n + 1 => .repeat (.group (starredGroups n)) .star

def groupPattern (n : Nat) : String := String.ofList (groups n).spelling
def starPattern (n : Nat) : String := String.ofList (starredGroups n).spelling

def starMeaning : Nat → PublicAst CharClass
  | 0 => .atom (literal 97)
  | n + 1 => .repeat (starMeaning n) 0 none

theorem byte_width_append (xs ys : List Char) :
    byteWidth (xs ++ ys) = byteWidth xs + byteWidth ys := by
  induction xs with
  | nil => simp [byteWidth]
  | cons c rest ih => simp [byteWidth, ih, Nat.add_assoc]

theorem group_bytes (n : Nat) : (groupPattern n).utf8ByteSize = 2 * n + 1 := by
  unfold groupPattern
  rw [← RustParserStream.byte_width_exact]
  induction n with
  | zero => rw [groups, Form.spelling]; rfl
  | succ n ih =>
    rw [groups, Form.spelling]
    rw [List.cons_append, byteWidth, byte_width_append, ih]
    change 1 + (2 * n + 1 + 1) = _
    omega

theorem star_bytes (n : Nat) : (starPattern n).utf8ByteSize = 3 * n + 1 := by
  unfold starPattern
  rw [← RustParserStream.byte_width_exact]
  induction n with
  | zero => rw [starredGroups, Form.spelling]; rfl
  | succ n ih =>
    rw [starredGroups, Form.spelling, Form.spelling, RegexSourceLanguage.Quantifier.spelling]
    rw [byte_width_append, List.cons_append, byteWidth, byte_width_append, ih]
    change 1 + (3 * n + 1 + 1) + 1 = _
    omega

private theorem letter_meaning (p : Policy) : interpret p (.raw 'a') = .ok (.atom (literal 97)) := by
  have acceptedAscii : RegexSourceLanguage.acceptsChar p 'a' = true := by
    unfold RegexSourceLanguage.acceptsChar
    cases p.alphabet <;> decide
  simp [interpret, RegexSourceLanguage.resolveEscape, acceptedAscii, Except.map, RegexSourceLanguage.ordinary]

private theorem group_meaning (p : Policy) (n : Nat) :
    interpret p (groups n) = .ok (.atom (literal 97)) := by
  induction n with
  | zero => exact letter_meaning p
  | succ n ih => simpa [groups, interpret] using ih

private theorem star_meaning (p : Policy) (n : Nat) :
    interpret p (starredGroups n) = .ok (starMeaning n) := by
  induction n with
  | zero => exact letter_meaning p
  | succ n ih =>
    simp [starredGroups, starMeaning, interpret, ih, Form.atom, RegexSourceLanguage.Quantifier.bounds,
      bind, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]

private theorem group_boundary (n : Nat) : (groups n).boundary = .plain := by
  induction n with
  | zero => simp [groups, Form.boundary]
  | succ n ih => simpa [groups, Form.boundary] using ih

private theorem star_anchor_free (n : Nat) : (starredGroups n).boundary.hasAnchor = false := by
  induction n with
  | zero => simp [starredGroups, Form.boundary, RegexSourceLanguage.Boundary.hasAnchor]
  | succ n ih =>
    simp [starredGroups, Form.boundary, RegexSourceLanguage.Boundary.hasAnchor, ih]

private theorem star_boundary (n : Nat) : (starredGroups n).boundary.atRoot = true := by
  cases n with
  | zero => simp [starredGroups, Form.boundary, RegexSourceLanguage.Boundary.atRoot]
  | succ n =>
    simp [starredGroups, Form.boundary, RegexSourceLanguage.Boundary.atRoot, star_anchor_free]

theorem endpoint_accepts_form (p : Policy) (f : Form) (meaning : PublicAst CharClass)
    (boundary : f.boundary.atRoot = true) (interpreted : interpret p f = .ok meaning) :
    ∃ out, MatchRelB2MirEndpoint.inner p (String.ofList f.spelling) = .ok out := by
  obtain ⟨out, read, _, _⟩ := RustParserSound.admitted_form_parses p (String.ofList f.spelling)
    f meaning (by simp) boundary interpreted
  refine ⟨out, ?_⟩
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
    MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
    MatchRelB2MirParseRefine.captured_inner]
  exact (ParserSites.parse_ok ..).mpr read

theorem groups_admitted (p : Policy) (n : Nat) :
    ∃ out, MatchRelB2MirEndpoint.inner p (groupPattern n) = .ok out := by
  apply endpoint_accepts_form p (groups n) (.atom (literal 97))
  · rw [group_boundary]; rfl
  · exact group_meaning p n

theorem starred_groups_admitted (p : Policy) (n : Nat) :
    ∃ out, MatchRelB2MirEndpoint.inner p (starPattern n) = .ok out :=
  endpoint_accepts_form p (starredGroups n) (starMeaning n) (star_boundary n) (star_meaning p n)

/-- This is the literal opening-parenthesis prefix consumed by the live
    recursive chain, before the single central literal is reached. -/
theorem group_prefix (n : Nat) :
    (groups n).spelling.take n = List.replicate n '(' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [groups, Form.spelling]
    rw [List.cons_append, List.take_succ_cons, List.replicate_succ, ← ih]
    rw [List.take_append_of_le_length]
    have length : ((groups n).spelling.take n).length = n := by rw [ih, List.length_replicate]
    rw [List.length_take] at length
    omega

theorem star_prefix (n : Nat) :
    (starredGroups n).spelling.take n = List.replicate n '(' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [starredGroups, Form.spelling, Form.spelling, RegexSourceLanguage.Quantifier.spelling]
    rw [List.cons_append, List.cons_append, List.take_succ_cons, List.replicate_succ, ← ih]
    have length : n ≤ (starredGroups n).spelling.length := by
      have found : ((starredGroups n).spelling.take n).length = n := by rw [ih, List.length_replicate]
      rw [List.length_take] at found
      omega
    rw [List.take_append_of_le_length, List.take_append_of_le_length]
    all_goals simp [length]
    omega

def largestPolicy : Policy := ⟨.ascii, false, wordLimit, wordLimit⟩

def repeatBounds (input : String) : Option (Nat × Option Nat) :=
  match MatchRelB2MirEndpoint.inner largestPolicy input with
  | .ok ⟨.repeat _ low high _, _⟩ => some (low, high)
  | _ => none

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem maximal_decimal_case :
    repeatBounds "a{18446744073709551615}" = some (wordLimit, some wordLimit) ∧
    repeatBounds "a{18446744073709551616}" = none := by
  cbv

def flatForm (n : Nat) : Form := .concat (List.replicate (n + 2) (.raw 'a'))
def flatPattern (n : Nat) : String := String.ofList (flatForm n).spelling

private theorem raw_spelling (n : Nat) :
    (List.replicate n (Form.raw 'a')).flatMap Form.spelling = List.replicate n 'a' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, ih, Form.spelling]
    rfl

private theorem raw_width (n : Nat) : byteWidth (List.replicate n 'a') = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, byteWidth, ih]; change 1 + n = n + 1; omega

private theorem raw_boundary (n : Nat) :
    Form.boundaries (List.replicate n (.raw 'a')) = List.replicate n .plain := by
  induction n with
  | zero => simp [Form.boundaries]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, Form.boundaries, ih]
    simp [Form.boundary]

private theorem raw_list_meaning (p : Policy) (n : Nat) :
    RegexSourceLanguage.interpretList p (List.replicate n (.raw 'a')) =
      .ok (List.replicate n (.atom (literal 97))) := by
  induction n with
  | zero => simp [RegexSourceLanguage.interpretList, pure, Except.pure]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, RegexSourceLanguage.interpretList, letter_meaning p, ih]
    rfl

theorem flat_sizes (n : Nat) :
    (flatPattern n).utf8ByteSize = n + 2 ∧ (flatPattern n).toList.length = n + 2 := by
  unfold flatPattern flatForm
  rw [Form.spelling, raw_spelling, ← RustParserStream.byte_width_exact, raw_width]
  simp

private theorem flat_boundary (n : Nat) :
    (flatForm n).boundary = .concat (List.replicate (n + 2) .plain) := by
  rw [flatForm, Form.boundary, raw_boundary]

private theorem concat_plain_boundary (n : Nat) :
    (RegexSourceLanguage.Boundary.concat (List.replicate n .plain)).atRoot = true := by
  unfold RegexSourceLanguage.Boundary.atRoot
  apply List.all_eq_true.mpr
  rintro ⟨part, index⟩ member
  have each := List.fst_mem_of_mem_zipIdx member
  have plain : part = .plain := (List.mem_replicate.mp each).2
  simp [plain, RegexSourceLanguage.Boundary.hasAnchor]

private theorem flat_meaning (p : Policy) (n : Nat) :
    interpret p (flatForm n) = .ok (.concat (List.replicate (n + 2) (.atom (literal 97)))) := by
  simp [flatForm, interpret, Form.piece, raw_list_meaning, bind, Bind.bind, Except.bind,
    pure, Pure.pure, Except.pure]

theorem flat_ast (p : Policy) (n : Nat) :
    ∃ (out : Parsed) (parts : List RustAstAdapter.Expr) (span : RustAstAdapter.Span),
      MatchRelB2MirEndpoint.inner p (flatPattern n) = .ok out ∧
      out.expr = .concat parts span ∧ parts.length = n + 2 := by
  let resolved := PublicAst.concat (List.replicate (n + 2) (.atom (literal 97)))
  obtain ⟨out, whole, _, _, shape⟩ := RustParserSound.interpreted_form_runs p (flatPattern n)
    (flatForm n) resolved (by simp [flatPattern]) (flat_meaning p n)
  have boundary : (flatForm n).boundary.atRoot = true := by
    rw [flat_boundary]
    exact concat_plain_boundary _
  obtain ⟨checked, valid, _, _⟩ := RustParserSound.admitted_form_parses p (flatPattern n)
    (flatForm n) resolved (by simp [flatPattern]) boundary (flat_meaning p n)
  have same : checked = out := by
    unfold RustParserAnchors.checkedWhole at valid
    rw [whole] at valid
    simp only [bind, Bind.bind, Except.bind] at valid
    split at valid
    · exact (Except.ok.inj valid).symm
    · cases valid
  subst checked
  have endpoint : MatchRelB2MirEndpoint.inner p (flatPattern n) = .ok out := by
    rw [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
      MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
      MatchRelB2MirParseRefine.captured_inner]
    exact (ParserSites.parse_ok ..).mpr valid
  rw [flat_boundary] at shape
  cases e : out.expr <;> simp [e, RustParserSound.exprBoundary] at shape
  rename_i parts span
  have length : parts.length = n + 2 := by
    simpa only [List.length_map, List.length_replicate] using congrArg List.length shape
  exact ⟨out, parts, span, endpoint, e, length⟩

/-- Logical successful parse, valid byte slice and representable char-index
    layout can still require a concatenation Vec longer than its target
    layout permits. All sizes here are arithmetic, with no allocation. -/
theorem ast_layout_counterexample (p : Policy) :
    let n := sliceLimit / 48 - 1
    let input := flatPattern n
    input.utf8ByteSize ≤ sliceLimit ∧ charIndexLayout input 16 ∧
      ∃ out parts span, MatchRelB2MirEndpoint.inner p input = .ok out ∧
        out.expr = .concat parts span ∧ sliceLimit < parts.length * 48 := by
  dsimp only
  have sizes := flat_sizes (sliceLimit / 48 - 1)
  refine ⟨sizes.1.trans_le (by decide), ?_, ?_⟩
  · unfold charIndexLayout
    rw [sizes.2]
    decide
  · obtain ⟨out, parts, span, okay, kind, count⟩ := flat_ast p (sliceLimit / 48 - 1)
    refine ⟨out, parts, span, okay, kind, ?_⟩
    rw [count]
    decide



end RegexRel.MatchRelB2MirSafety
