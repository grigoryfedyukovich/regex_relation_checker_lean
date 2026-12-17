module

public import RegexRel.Alphabet

@[expose] public section

/-!
# The structural token grammar of ordinary Rust Debug keys

The fixed words, punctuation, field names and field order below follow the
derived Debug implementations of `ExprKind`, `Expr`, `Span`, `CharSet` and
`Interval` in the bound Rust source. Tokens carry only individual natural
number or decoded character values. An expression, child list or interval
vector is never an atomic payload.

This is the structural layer after lexical analysis. Decimal conversion,
quoted-character escapes, whitespace and actual Rust string comparison are
separate obligations. The raw interval grammar does not establish interval
admissibility or machine-word bounds.
-/

namespace RegexRel.RustDebugTokens

inductive Word where
  | Empty | Literal | CharSet | Concat | Alt | Repeat | AnchorStart | AnchorEnd
  | Expr | kind | span | Span | start | endField | intervals | Interval
  | expr | min | max | None | Some
  deriving DecidableEq, Repr

inductive Punct where
  | lParen | rParen | lBrace | rBrace | lBracket | rBracket | colon | comma
  deriving DecidableEq, Repr

/-- Primitive lexical payloads are decoded values, not hidden tree syntax. -/
inductive Token where
  | word (value : Word)
  | punct (value : Punct)
  | number (value : Nat)
  | character (value : Nat)
  deriving DecidableEq, Repr

/-- Exact fixed spellings. In particular, Rust uses `end`, although the Lean
source adapter names its corresponding fields `stop` and `hi`. -/
def Word.spelling : Word → String
  | .Empty => "Empty"
  | .Literal => "Literal"
  | .CharSet => "CharSet"
  | .Concat => "Concat"
  | .Alt => "Alt"
  | .Repeat => "Repeat"
  | .AnchorStart => "AnchorStart"
  | .AnchorEnd => "AnchorEnd"
  | .Expr => "Expr"
  | .kind => "kind"
  | .span => "span"
  | .Span => "Span"
  | .start => "start"
  | .endField => "end"
  | .intervals => "intervals"
  | .Interval => "Interval"
  | .expr => "expr"
  | .min => "min"
  | .max => "max"
  | .None => "None"
  | .Some => "Some"

def Punct.spelling : Punct → String
  | .lParen => "("
  | .rParen => ")"
  | .lBrace => "{"
  | .rBrace => "}"
  | .lBracket => "["
  | .rBracket => "]"
  | .colon => ":"
  | .comma => ","

/-- Distinct fixed Rust keywords have distinct complete spellings. This does
not yet identify the result of lexing a concatenated formatter string. -/
theorem Word.spelling_injective : Function.Injective Word.spelling := by
  intro a b h
  cases a <;> cases b <;> simp_all [Word.spelling]

theorem Punct.spelling_injective : Function.Injective Punct.spelling := by
  intro a b h
  cases a <;> cases b <;> simp_all [Punct.spelling]

theorem word_punct_spelling_ne (word : Word) (punct : Punct) :
    word.spelling ≠ punct.spelling := by
  cases word <;> cases punct <;> simp [Word.spelling, Punct.spelling]

/-- Consume exactly a fixed token prefix, preserving the arbitrary suffix. -/
def readPrefix : List Token → List Token → Option (List Token)
  | [], input => some input
  | _ :: _, [] => none
  | expected :: leading, actual :: input =>
      if expected = actual then readPrefix leading input else none

@[simp] theorem readPrefix_append (leading suffix : List Token) :
    readPrefix leading (leading ++ suffix) = some suffix := by
  induction leading with
  | nil => rfl
  | cons first rest ih => simp [readPrefix, ih]

theorem readPrefix_eq_some_iff (leading input suffix : List Token) :
    readPrefix leading input = some suffix ↔ input = leading ++ suffix := by
  induction leading generalizing input with
  | nil => simp [readPrefix]
  | cons expected leading ih =>
      cases input with
      | nil => simp [readPrefix]
      | cons actual input =>
          by_cases h : expected = actual
          · subst actual
            simp [readPrefix, ih]
          · simp [readPrefix, h, Ne.symm h]

theorem readPrefix_remaining_length (leading input suffix : List Token)
    (h : readPrefix leading input = some suffix) :
    input.length = leading.length + suffix.length := by
  rw [(readPrefix_eq_some_iff leading input suffix).mp h, List.length_append]

def encodeOption : Option Nat → List Token
  | none => [.word .None]
  | some n => [.word .Some, .punct .lParen, .number n, .punct .rParen]

def decodeOption : List Token → Option (Option Nat × List Token)
  | .word .None :: rest => some (none, rest)
  | .word .Some :: .punct .lParen :: .number n :: .punct .rParen :: rest =>
      some (some n, rest)
  | _ => none

@[simp] theorem decodeOption_encodeOption (value : Option Nat) (suffix : List Token) :
    decodeOption (encodeOption value ++ suffix) = some (value, suffix) := by
  cases value <;> rfl

def encodeInterval (interval : Interval) : List Token :=
  [.word .Interval, .punct .lBrace, .word .start, .punct .colon,
    .number interval.lo, .punct .comma, .word .endField, .punct .colon,
    .number interval.hi, .punct .rBrace]

def decodeInterval : List Token → Option (Interval × List Token)
  | .word .Interval :: .punct .lBrace :: .word .start :: .punct .colon ::
      .number lo :: .punct .comma :: .word .endField :: .punct .colon ::
      .number hi :: .punct .rBrace :: rest => some (⟨lo, hi⟩, rest)
  | _ => none

@[simp] theorem decodeInterval_encodeInterval (interval : Interval) (suffix : List Token) :
    decodeInterval (encodeInterval interval ++ suffix) = some (interval, suffix) := by
  cases interval
  rfl

/-- After the first interval, each further item has a comma and the vector
ends in one right bracket. This grammar does not accept a trailing comma. -/
def encodeIntervalsTail : List Interval → List Token
  | [] => [.punct .rBracket]
  | interval :: rest => .punct .comma :: encodeInterval interval ++ encodeIntervalsTail rest

def decodeIntervalsTail : List Token → Option (List Interval × List Token)
  | .punct .rBracket :: rest => some ([], rest)
  | .punct .comma :: .word .Interval :: .punct .lBrace ::
      .word .start :: .punct .colon :: .number lo :: .punct .comma ::
      .word .endField :: .punct .colon :: .number hi :: .punct .rBrace :: input =>
      match decodeIntervalsTail input with
      | none => none
      | some (intervals, rest) => some (⟨lo, hi⟩ :: intervals, rest)
  | _ => none

@[simp] theorem decodeIntervalsTail_encodeIntervalsTail
    (intervals : List Interval) (suffix : List Token) :
    decodeIntervalsTail (encodeIntervalsTail intervals ++ suffix) = some (intervals, suffix) := by
  induction intervals with
  | nil => rfl
  | cons interval intervals ih =>
      cases interval
      simp [encodeIntervalsTail, encodeInterval, decodeIntervalsTail, ih]

def encodeIntervals : List Interval → List Token
  | [] => [.punct .lBracket, .punct .rBracket]
  | interval :: rest => .punct .lBracket :: encodeInterval interval ++ encodeIntervalsTail rest

def decodeIntervals : List Token → Option (List Interval × List Token)
  | .punct .lBracket :: .punct .rBracket :: rest => some ([], rest)
  | .punct .lBracket :: .word .Interval :: .punct .lBrace ::
      .word .start :: .punct .colon :: .number lo :: .punct .comma ::
      .word .endField :: .punct .colon :: .number hi :: .punct .rBrace :: input =>
      match decodeIntervalsTail input with
      | none => none
      | some (intervals, rest) => some (⟨lo, hi⟩ :: intervals, rest)
  | _ => none

@[simp] theorem decodeIntervals_encodeIntervals
    (intervals : List Interval) (suffix : List Token) :
    decodeIntervals (encodeIntervals intervals ++ suffix) = some (intervals, suffix) := by
  cases intervals with
  | nil => rfl
  | cons interval intervals =>
      cases interval
      simp [encodeIntervals, encodeInterval, decodeIntervals]

/-- The inner `CharSet { intervals: [...] }`, excluding the enclosing
`ExprKind::CharSet(...)` tuple-variant punctuation. -/
def encodeSet (intervals : List Interval) : List Token :=
  [.word .CharSet, .punct .lBrace, .word .intervals, .punct .colon] ++
    encodeIntervals intervals ++ [.punct .rBrace]

def decodeSet : List Token → Option (List Interval × List Token)
  | .word .CharSet :: .punct .lBrace :: .word .intervals :: .punct .colon :: input => do
      let (intervals, rest) ← decodeIntervals input
      let rest ← readPrefix [.punct .rBrace] rest
      pure (intervals, rest)
  | _ => none

@[simp] theorem decodeSet_encodeSet (intervals : List Interval) (suffix : List Token) :
    decodeSet (encodeSet intervals ++ suffix) = some (intervals, suffix) := by
  simp [encodeSet, decodeSet, List.append_assoc, readPrefix]

/-- Canonical child metadata: `Span { start: 0, end: 0 }`. -/
def zeroSpanTokens : List Token :=
  [.word .Span, .punct .lBrace, .word .start, .punct .colon, .number 0,
    .punct .comma, .word .endField, .punct .colon, .number 0, .punct .rBrace]

/-- Nested values are full Expr structures even though the root key is a kind. -/
def exprPrefix : List Token := [.word .Expr, .punct .lBrace, .word .kind, .punct .colon]

def exprTail : List Token :=
  [.punct .comma, .word .span, .punct .colon] ++ zeroSpanTokens ++ [.punct .rBrace]

theorem readPrefix_exprTail (suffix : List Token) :
    readPrefix exprTail (exprTail ++ suffix) = some suffix := readPrefix_append _ _

end RegexRel.RustDebugTokens
