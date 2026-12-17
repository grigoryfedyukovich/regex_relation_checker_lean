module

public import RegexRel.RustDebugChar

@[expose] public section

/-!
# Whole Debug lexical atoms

Each atom is supplied with its own boundary. Decimal numbers and quoted scalar
characters use the concrete codecs; the remaining words and punctuation use
the exact Stage 28 spellings. Decoding a list of separately bounded strings
recovers the structural token stream. This is not yet a lexer for their joined
text, and it does not assume that arbitrary concatenation preserves boundaries.
-/

namespace RegexRel.RustDebugAtoms

open RustDebugTokens

inductive Atom where
  | word (value : Word)
  | punct (value : Punct)
  | number (value : Nat)
  | character (value : Scalar)
  deriving DecidableEq

def toToken : Atom → Token
  | .word value => .word value
  | .punct value => .punct value
  | .number value => .number value
  | .character value => .character value.val

def checkToken : Token → Option Atom
  | .word value => some (.word value)
  | .punct value => some (.punct value)
  | .number value => some (.number value)
  | .character value => (RustDebugRestore.scalar? value).map Atom.character

@[simp] theorem checkToken_toToken (atom : Atom) :
    checkToken (toToken atom) = some atom := by
  cases atom <;> simp [checkToken, toToken]

theorem toToken_injective : Function.Injective toToken := by
  intro left right h
  have hchecked := congrArg checkToken h
  simpa only [checkToken_toToken, Option.some.injEq] using hchecked

def decodeFixed : String → Option Atom
  | "Empty" => some (.word .Empty)
  | "Literal" => some (.word .Literal)
  | "CharSet" => some (.word .CharSet)
  | "Concat" => some (.word .Concat)
  | "Alt" => some (.word .Alt)
  | "Repeat" => some (.word .Repeat)
  | "AnchorStart" => some (.word .AnchorStart)
  | "AnchorEnd" => some (.word .AnchorEnd)
  | "Expr" => some (.word .Expr)
  | "kind" => some (.word .kind)
  | "span" => some (.word .span)
  | "Span" => some (.word .Span)
  | "start" => some (.word .start)
  | "end" => some (.word .endField)
  | "intervals" => some (.word .intervals)
  | "Interval" => some (.word .Interval)
  | "expr" => some (.word .expr)
  | "min" => some (.word .min)
  | "max" => some (.word .max)
  | "None" => some (.word .None)
  | "Some" => some (.word .Some)
  | "(" => some (.punct .lParen)
  | ")" => some (.punct .rParen)
  | "{" => some (.punct .lBrace)
  | "}" => some (.punct .rBrace)
  | "[" => some (.punct .lBracket)
  | "]" => some (.punct .rBracket)
  | ":" => some (.punct .colon)
  | "," => some (.punct .comma)
  | _ => none

def encode (policy : Scalar → Bool) : Atom → List Char
  | .word value => value.spelling.toList
  | .punct value => value.spelling.toList
  | .number value => RustDebugRadix.encodeDecimal value
  | .character value => RustDebugChar.encode (policy value) value

/-- Consume a whole atom. Whitespace around an atom is not silently removed. -/
def decode (input : List Char) : Option Atom :=
  if input.head? = some '\'' then
    (RustDebugChar.decode input).map Atom.character
  else if input.head?.map Char.isDigit = some true then
    (RustDebugRadix.decodeDecimal input).map Atom.number
  else decodeFixed (String.ofList input)

private theorem decode_word (value : Word) :
    decode value.spelling.toList = some (.word value) := by
  cases value <;> simp [decode, decodeFixed, Word.spelling]

private theorem decode_punct (value : Punct) :
    decode value.spelling.toList = some (.punct value) := by
  cases value <;> simp [decode, decodeFixed, Punct.spelling]

private theorem decode_number (value : Nat) :
    decode (RustDebugRadix.encodeDecimal value) = some (.number value) := by
  obtain ⟨c, rest, heq, hdigit⟩ := RustDebugRadix.encodeDecimal_first_digit value
  have hquote : c ≠ '\'' := by
    intro h
    subst c
    simp at hdigit
  have hread := RustDebugRadix.decodeDecimal_encodeDecimal value
  rw [heq] at hread
  simp [decode, heq, hquote, hdigit, hread]

private theorem decode_character (policy : Bool) (value : Scalar) :
    decode (RustDebugChar.encode policy value) = some (.character value) := by
  simp [decode]

@[simp] theorem decode_encode (policy : Scalar → Bool) (atom : Atom) :
    decode (encode policy atom) = some atom := by
  cases atom with
  | word value => exact decode_word value
  | punct value => exact decode_punct value
  | number value => exact decode_number value
  | character value => exact decode_character (policy value) value

def render (policy : Scalar → Bool) (atom : Atom) : String :=
  String.ofList (encode policy atom)

def decodeString (input : String) : Option Atom := decode input.toList

@[simp] theorem decodeString_render (policy : Scalar → Bool) (atom : Atom) :
    decodeString (render policy atom) = some atom := by
  simp [decodeString, render]

/-- Equal spellings recover equal atoms even when the residual Unicode choices
on the two sides differ. -/
theorem render_eq_imp (leftPolicy rightPolicy : Scalar → Bool) {left right : Atom}
    (h : render leftPolicy left = render rightPolicy right) : left = right := by
  have hdecoded := congrArg decodeString h
  simpa only [decodeString_render, Option.some.injEq] using hdecoded

theorem render_injective (policy : Scalar → Bool) : Function.Injective (render policy) :=
  fun _ _ h => render_eq_imp policy policy h

theorem render_eq_iff (policy : Scalar → Bool) (left right : Atom) :
    render policy left = render policy right ↔ left = right :=
  ⟨fun h => render_injective policy h, congrArg (render policy)⟩

/-- The list retains the boundary of every lexeme. -/
def renderMany (policy : Scalar → Bool) (atoms : List Atom) : List String :=
  atoms.map (render policy)

def decodeMany : List String → Option (List Atom)
  | [] => some []
  | input :: rest => do
      let atom ← decodeString input
      let atoms ← decodeMany rest
      pure (atom :: atoms)

@[simp] theorem decodeMany_renderMany (policy : Scalar → Bool) (atoms : List Atom) :
    decodeMany (renderMany policy atoms) = some atoms := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
      change ((decodeString (render policy atom)).bind fun head =>
        (decodeMany (renderMany policy atoms)).bind fun tail =>
          some (head :: tail)) = some (atom :: atoms)
      simp only [decodeString_render, ih, Option.bind_some]

theorem renderMany_eq_imp (leftPolicy rightPolicy : Scalar → Bool)
    {left right : List Atom}
    (h : renderMany leftPolicy left = renderMany rightPolicy right) : left = right := by
  have hdecoded := congrArg decodeMany h
  simpa only [decodeMany_renderMany, Option.some.injEq] using hdecoded

theorem renderMany_injective (policy : Scalar → Bool) :
    Function.Injective (renderMany policy) :=
  fun _ _ h => renderMany_eq_imp policy policy h

theorem renderMany_eq_iff (policy : Scalar → Bool) (left right : List Atom) :
    renderMany policy left = renderMany policy right ↔ left = right :=
  ⟨fun h => renderMany_injective policy h, congrArg (renderMany policy)⟩

def decodeStructural (input : List String) : Option (List Token) :=
  (decodeMany input).map (List.map toToken)

@[simp] theorem decodeStructural_renderMany (policy : Scalar → Bool) (atoms : List Atom) :
    decodeStructural (renderMany policy atoms) = some (atoms.map toToken) := by
  simp [decodeStructural]

end RegexRel.RustDebugAtoms
