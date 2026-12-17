module

public import RegexRel.RustDebugChar

@[expose] public section

/-!
# Rust 1.99.1 character Debug branches

This module factors the source control flow of `Debug for char` and
`char::escape_debug_ext` into explicit character-property inputs. The actual
formatter fixes grapheme escaping and single-quote escaping to true, and
double-quote escaping to false. The six special cases below therefore have
the same priority as the source, followed by its ASCII/halfwidth fast path.

The seven property inputs are deliberately not identified with a Unicode
table implementation here. In particular, the source's compressed skip-search
tables and compiled formatter execution remain separate obligations. The
universal refinement below assumes no equality between formatters: it proves
the branch model equal to the already verified scalar codec.
-/

namespace RegexRel.RustDebugFormat

/-- Results of the seven property queries used by Rust 1.99.1 character Debug.
The input may be any record; no consistency premise is needed for recovery. -/
structure Properties where
  isControl : Bool
  isPrivateUse : Bool
  isWhitespace : Bool
  isGraphemeExtender : Bool
  isDefaultIgnorable : Bool
  isFormatControl : Bool
  isAssigned : Bool
  deriving DecidableEq

/-- The residual Rust branch after special escapes and the fast path. -/
def residualEscape (properties : Properties) : Bool :=
  properties.isControl || properties.isPrivateUse || properties.isWhitespace ||
    properties.isGraphemeExtender || properties.isDefaultIgnorable ||
    properties.isFormatControl || !properties.isAssigned

abbrev Classifier := Scalar → Properties

def policy (classifier : Classifier) (value : Scalar) : Bool :=
  residualEscape (classifier value)

/-- The source branch order, specialized to `Debug for char`'s fixed flags.
The ASCII double quote takes the fast path and is not backslash-escaped. -/
def escapeBody (properties : Properties) (value : Scalar) : List Char :=
  if value.val = 39 then ['\\', '\''] else
  if value.val = 92 then ['\\', '\\'] else
  if value.val = 10 then ['\\', 'n'] else
  if value.val = 9 then ['\\', 't'] else
  if value.val = 13 then ['\\', 'r'] else
  if value.val = 0 then ['\\', '0'] else
  if RustDebugChar.fastPrintable value.val then [RustDebugChar.toChar value] else
  if residualEscape properties then
    ['\\', 'u', '{'] ++ RustDebugRadix.encodeHex value.val ++ ['}']
  else [RustDebugChar.toChar value]

def formatChar (properties : Properties) (value : Scalar) : List Char :=
  ['\''] ++ escapeBody properties value ++ ['\'']

theorem residualEscape_eq_false (properties : Properties) :
    residualEscape properties = false ↔
      properties.isControl = false ∧ properties.isPrivateUse = false ∧
      properties.isWhitespace = false ∧ properties.isGraphemeExtender = false ∧
      properties.isDefaultIgnorable = false ∧ properties.isFormatControl = false ∧
      properties.isAssigned = true := by
  simp [residualEscape, Bool.or_eq_false_iff, and_assoc]

/-- A proof for all valid Unicode scalars and all property-query results.
The source and codec test special cases in different orders. -/
theorem formatChar_eq_encode (properties : Properties) (value : Scalar) :
    formatChar properties value =
      RustDebugChar.encode (residualEscape properties) value := by
  by_cases h39 : value.val = 39
  · simp [formatChar, escapeBody, RustDebugChar.encode, RustDebugChar.shortEscape, h39]
  by_cases h92 : value.val = 92
  · simp [formatChar, escapeBody, RustDebugChar.encode, RustDebugChar.shortEscape, h92]
  by_cases h10 : value.val = 10
  · simp [formatChar, escapeBody, RustDebugChar.encode, RustDebugChar.shortEscape, h10]
  by_cases h9 : value.val = 9
  · simp [formatChar, escapeBody, RustDebugChar.encode, RustDebugChar.shortEscape, h9]
  by_cases h13 : value.val = 13
  · simp [formatChar, escapeBody, RustDebugChar.encode, RustDebugChar.shortEscape, h13]
  by_cases h0 : value.val = 0
  · simp [formatChar, escapeBody, RustDebugChar.encode, RustDebugChar.shortEscape, h0]
  simp only [formatChar, escapeBody, h39, h92, h10, h9, h13, h0, ite_false,
    RustDebugChar.encode, RustDebugChar.shortEscape]
  split
  · rfl
  · split <;> simp [List.append_assoc]

@[simp] theorem parse_formatChar_append (properties : Properties) (value : Scalar)
    (suffix : List Char) :
    RustDebugChar.parse (formatChar properties value ++ suffix) = some (value, suffix) := by
  rw [formatChar_eq_encode]
  exact RustDebugChar.parse_encode_append _ _ _

@[simp] theorem decode_formatChar (properties : Properties) (value : Scalar) :
    RustDebugChar.decode (formatChar properties value) = some value := by
  rw [formatChar_eq_encode]
  exact RustDebugChar.decode_encode _ _

theorem formatChar_eq_imp (leftProperties rightProperties : Properties)
    {left right : Scalar}
    (h : formatChar leftProperties left = formatChar rightProperties right) : left = right := by
  have hdecode := congrArg RustDebugChar.decode h
  simpa only [decode_formatChar, Option.some.injEq] using hdecode

theorem formatChar_injective (classifier : Classifier) :
    Function.Injective (fun value => formatChar (classifier value) value) := by
  intro left right h
  exact formatChar_eq_imp (classifier left) (classifier right) h

theorem formatChar_eq_iff (classifier : Classifier) (left right : Scalar) :
    formatChar (classifier left) left = formatChar (classifier right) right ↔ left = right :=
  (formatChar_injective classifier).eq_iff

theorem formatChar_eq_of_residual_eq (leftProperties rightProperties : Properties)
    (value : Scalar) (h : residualEscape leftProperties = residualEscape rightProperties) :
    formatChar leftProperties value = formatChar rightProperties value := by
  simp only [formatChar_eq_encode, h]

/-- A selected short escape has priority over every property and fast-path bit. -/
theorem formatChar_short (properties : Properties) (value : Scalar) (letter : Char)
    (h : RustDebugChar.shortEscape value.val = some letter) :
    formatChar properties value = ['\'', '\\', letter, '\''] := by
  simp only [formatChar_eq_encode, RustDebugChar.encode, h]

theorem formatChar_fast (properties : Properties) (value : Scalar)
    (hshort : RustDebugChar.shortEscape value.val = none)
    (hfast : RustDebugChar.fastPrintable value.val = true) :
    formatChar properties value = ['\'', RustDebugChar.toChar value, '\''] := by
  simp only [formatChar_eq_encode, RustDebugChar.encode, hshort, hfast, ite_true]

theorem formatChar_unicode (properties : Properties) (value : Scalar)
    (hshort : RustDebugChar.shortEscape value.val = none)
    (hfast : RustDebugChar.fastPrintable value.val = false)
    (hescape : residualEscape properties = true) :
    formatChar properties value =
      ['\'', '\\', 'u', '{'] ++ RustDebugRadix.encodeHex value.val ++ ['}', '\''] := by
  simp only [formatChar_eq_encode, RustDebugChar.encode, hshort, hfast, hescape,
    Bool.false_eq_true, ite_false, ite_true]

theorem formatChar_direct (properties : Properties) (value : Scalar)
    (hshort : RustDebugChar.shortEscape value.val = none)
    (hescape : residualEscape properties = false) :
    formatChar properties value = ['\'', RustDebugChar.toChar value, '\''] := by
  simp only [formatChar_eq_encode, RustDebugChar.encode, hshort, hescape,
    Bool.false_eq_true, ite_false]
  split <;> rfl

/-- Special or fast-path characters are independent of the Unicode classifier. -/
theorem formatChar_fixed_independent (leftProperties rightProperties : Properties)
    (value : Scalar)
    (h : RustDebugChar.shortEscape value.val ≠ none ∨
      RustDebugChar.fastPrintable value.val = true) :
    formatChar leftProperties value = formatChar rightProperties value := by
  cases hshort : RustDebugChar.shortEscape value.val with
  | some letter => simp only [formatChar_short _ _ _ hshort]
  | none =>
      have hfast : RustDebugChar.fastPrintable value.val = true := by
        rcases h with h | h
        · exact False.elim (h hshort)
        · exact h
      simp only [formatChar_fast _ _ hshort hfast]

theorem formatChar_policy (classifier : Classifier) (value : Scalar) :
    formatChar (classifier value) value = RustDebugChar.encode (policy classifier value) value :=
  formatChar_eq_encode (classifier value) value

end RegexRel.RustDebugFormat
