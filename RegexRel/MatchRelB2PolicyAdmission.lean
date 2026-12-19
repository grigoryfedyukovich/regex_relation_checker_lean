module

public import RegexRel.MatchRelB2GrammarAgreement
public import RegexRel.MatchRelB2MirEndpoint
public import RegexRel.RustParserComplete

@[expose] public section
namespace RegexRel.MatchRelB2PolicyAdmission

open RegexSourceLanguage (Policy Form Quantifier ClassToken ClassItem
  TextAdmission PatternLanguage interpret interpretList)
open RustParserRecursive (Parsed)

def clamp (p : Policy) : Policy := { p with maxRepeat := min p.maxRepeat p.wordMax }

private theorem decimal_width (p : Policy) (input : List Char) (n : Nat)
    (parsed : RegexSourceLanguage.decimal p input = .ok n) : n ≤ p.wordMax := by
  unfold RegexSourceLanguage.decimal at parsed
  split at parsed
  · contradiction
  · dsimp only at parsed
    split at parsed
    · cases (Except.ok.inj parsed)
      assumption
    · contradiction

private theorem enforce_clamp (p : Policy) (lo : Nat) (hi : Option Nat)
    (minFits : lo ≤ p.wordMax) (maxFits : ∀ n, hi = some n → n ≤ p.wordMax) :
    RegexSourceLanguage.enforceRepeat (clamp p) lo hi =
      RegexSourceLanguage.enforceRepeat p lo hi := by
  cases hi with
  | none => simp [RegexSourceLanguage.enforceRepeat, clamp, Nat.le_min, minFits]
  | some upper =>
    have upperFits := maxFits upper rfl
    simp [RegexSourceLanguage.enforceRepeat, clamp, Nat.le_min, upperFits]

theorem quantifier_clamp (p : Policy) (q : Quantifier) : q.bounds (clamp p) = q.bounds p := by
  have numeral : ∀ digits, RegexSourceLanguage.decimal (clamp p) digits =
      RegexSourceLanguage.decimal p digits := fun _ => rfl
  cases q with
  | star | plus | optional => rfl
  | exact digits =>
    rw [Quantifier.bounds, Quantifier.bounds, numeral]
    cases scanned : RegexSourceLanguage.decimal p digits with
    | error _ => rfl
    | ok n =>
      simp only [bind, Bind.bind, Except.bind]
      exact enforce_clamp p n (some n) (decimal_width p digits n scanned)
        (fun k h => by cases h; exact decimal_width p digits n scanned)
  | atLeast digits =>
    rw [Quantifier.bounds, Quantifier.bounds, numeral]
    cases scanned : RegexSourceLanguage.decimal p digits with
    | error _ => rfl
    | ok n =>
      simp only [bind, Bind.bind, Except.bind]
      exact enforce_clamp p n none (decimal_width p digits n scanned) (by simp)
  | between digits higher =>
    rw [Quantifier.bounds, Quantifier.bounds, numeral]
    cases scanned : RegexSourceLanguage.decimal p digits with
    | error _ => rfl
    | ok n =>
      simp only [bind, Bind.bind, Except.bind, numeral]
      cases limit : RegexSourceLanguage.decimal p higher with
      | error _ => rfl
      | ok m =>
        exact enforce_clamp p n (some m) (decimal_width p digits n scanned)
          (fun k h => by cases h; exact decimal_width p higher m limit)

private theorem token_clamp (p : Policy) (first : Bool) (token : ClassToken) :
    token.meaning (clamp p) first = token.meaning p first := by
  cases token <;> rfl

private theorem item_clamp (p : Policy) (first : Bool) (item : ClassItem) :
    item.meaning (clamp p) first = item.meaning p first := by
  cases item <;> simp only [ClassItem.meaning, token_clamp]

private theorem items_clamp (p : Policy) (first : Bool) (items : List ClassItem) :
    RegexSourceLanguage.classItems (clamp p) first items =
      RegexSourceLanguage.classItems p first items := by
  induction items generalizing first with
  | nil => rfl
  | cons firstItem remaining ih =>
    rw [RegexSourceLanguage.classItems.eq_def (clamp p) first (firstItem :: remaining),
      RegexSourceLanguage.classItems.eq_def p first (firstItem :: remaining)]
    simp only [item_clamp, ih]

private theorem bracket_clamp (p : Policy) (negated : Bool) (items : List ClassItem) :
    RegexSourceLanguage.bracket (clamp p) negated items = RegexSourceLanguage.bracket p negated items := by
  simp only [RegexSourceLanguage.bracket, items_clamp]

private theorem resolve_clamp (p : Policy) (atom : RegexSourceLanguage.Escape) :
    RegexSourceLanguage.resolveEscape (clamp p) atom = RegexSourceLanguage.resolveEscape p atom := by
  cases atom <;> rfl

/-- The decimal parser checks word width before the configured repetition
    limit. Clamping an oversized nominal limit therefore cannot change the
    interpretation of any independently specified form. -/
theorem interpret_clamp (p : Policy) (form : Form) : interpret (clamp p) form = interpret p form := by
  induction form using Form.rec
    (motive_2 := fun forms => interpretList (clamp p) forms = interpretList p forms) with
  | raw value => simp only [interpret, resolve_clamp]
  | escaped code => simp only [interpret, resolve_clamp]
  | dot => rw [interpret, interpret]; rfl
  | bracket negated items => simp only [interpret, bracket_clamp]
  | startAnchor | endAnchor => simp only [interpret]
  | group body ih => simpa only [interpret] using ih
  | «repeat» body q ih => simp only [interpret, ih, quantifier_clamp]
  | concat parts ih => simp only [interpret, ih]
  | alt branches ih => simp only [interpret, ih]
  | nil => simp only [interpretList]
  | cons first rest ih more => simp only [interpretList, ih, more]

theorem admission_clamp (p : Policy) (text : List Char) :
    TextAdmission (clamp p) text ↔ TextAdmission p text := by
  simp only [TextAdmission, RegexSourceLanguage.SyntaxAdmission, interpret_clamp]

theorem pattern_language_clamp (p : Policy) (text : List Char) :
    PatternLanguage (clamp p) text = PatternLanguage p text := by
  simp only [PatternLanguage, interpret_clamp]
  rfl

/-- This concerns existence of a successful result. It uses the independent
    grammar theorem in both directions and imposes no typed Config contract. -/
theorem executable_admission_clamp (p : Policy) (input : String) :
    (∃ tree, MatchRelB2MirEndpoint.inner (clamp p) input = .ok tree) ↔
      ∃ tree, MatchRelB2MirEndpoint.inner p input = .ok tree := by
  have transport (q : Policy) :
      (∃ tree, MatchRelB2MirEndpoint.inner q input = .ok tree) ↔ TextAdmission q input.toList := by
    simp only [MatchRelB2MirEndpoint.inner_exact, MatchRelB2MirClassRefine.class_alt_exact,
      MatchRelB2MirEscapeRefine.escape_alt_exact, MatchRelB2MirCountRefine.combined_alt_exact,
      MatchRelB2MirParseRefine.captured_inner, ParserSites.parse_ok]
    exact (RustParserComplete.admitted_iff_success q input).symm
  exact (transport (clamp p)).trans ((admission_clamp p input.toList).trans (transport p).symm)

def zeroWord : Policy := ⟨.ascii, false, 0, 0⟩

def repeatedAtom : RustAstAdapter.Expr :=
  .repeat (.literal (RustDebugChar.ofChar 'a') ⟨0, 1⟩) 1 none ⟨0, 2⟩

/- Simple postfixes use unit bounds even in the abstract zero-word
    policy. The positive-word precondition of compilation is substantive. -/
set_option maxRecDepth 12000 in
theorem zero_word_parser_control :
    MatchRelB2MirEndpoint.inner zeroWord "a+" = .ok ⟨repeatedAtom, 2⟩ ∧
    ¬ RustNfaCompile.SourceAdmissible zeroWord.wordMax repeatedAtom := by
  refine ⟨?_, ?_⟩
  · cbv
  · simp [zeroWord, repeatedAtom, RustNfaCompile.SourceAdmissible, RustNfaCompile.plan]

theorem refused_language_empty (p : Policy) (text : List Char)
    (refused : ¬ TextAdmission p text) : PatternLanguage p text = (∅ : Set (List Scalar)) := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro word ⟨form, resolved, spells, root, interpreted, _⟩
  exact refused ⟨form, spells, root, resolved, interpreted⟩

/- Syntax admission does not assert the existence of a matching subject.
   The union of a shorthand and its complement covers the alphabet, so
   negating that union yields a successfully parsed empty class. -/
set_option maxRecDepth 20000 in
theorem admitted_empty_language :
    let p : Policy := ⟨.ascii, false, 2, 255⟩
    let pattern := "[^\\d\\D]"
    TextAdmission p pattern.toList ∧ PatternLanguage p pattern.toList = (∅ : Set (List Scalar)) := by
  dsimp only
  let e : RustAstAdapter.Expr := .charSet RustAstAdapter.emptySet ⟨0, 7⟩
  have ran : ParserSites.parse ⟨.ascii, false, 2, 255⟩ "[^\\d\\D]" = .ok ⟨e, 7⟩ := by
    cbv
    simp [e, RustAstAdapter.emptySet, RustCharsetNormalize.lexOrder, RustCharsetNormalize.pushMerged,
      RustCharsetNormalize.saturatingSuccessor, RustCharsetIntersection.intersect,
      RustCharsetIntersection.emit, RustCharsetIntersection.common, RustCharsetUnion.selected,
      RustCharsetSubtract.scan, RustCharsetSubtract.remainder]
  refine ⟨(ParserSites.admitted ..).mpr ⟨_, ran⟩, ?_⟩
  rw [← MatchRelB2.parsed_denotation_without_width _ _ _ ran, RustParserAnchors.erasure_denotes]
  ext word
  simp [e, RustAstAdapter.Expr.denote, RustAstAdapter.emptySet]


end RegexRel.MatchRelB2PolicyAdmission
