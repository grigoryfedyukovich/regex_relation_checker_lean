module

public import RegexRel.RustDebugAtoms

@[expose] public section

/-!
# A concrete lexer for joined Debug text

The lexer reads characters directly. It skips ASCII space, tab, line feed and
carriage return between atoms, scans maximal ASCII-letter words, recognizes
the fixed punctuation, and uses the proved numeric and quoted-scalar prefix
readers. No list of pre-separated lexemes is supplied to the lexer.

The prefix laws make the word and number boundary conditions explicit.
The character policy remains the arbitrary residual policy from Stage 29.
-/

namespace RegexRel.RustDebugLexer

open RustDebugTokens RustDebugAtoms

def isSpace (c : Char) : Bool :=
  decide (c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r')

def skipSpaces : List Char → List Char
  | [] => []
  | c :: rest => if isSpace c then skipSpaces rest else c :: rest

@[simp] theorem skipSpaces_nil : skipSpaces [] = [] := rfl

@[simp] theorem skipSpaces_space (input : List Char) :
    skipSpaces (' ' :: input) = skipSpaces input := rfl

theorem skipSpaces_idempotent (input : List Char) :
    skipSpaces (skipSpaces input) = skipSpaces input := by
  induction input with
  | nil => rfl
  | cons c rest ih =>
      cases h : isSpace c <;> simp [skipSpaces, h, ih]

theorem skipSpaces_append_whitespace (whitespace input : List Char)
    (hspace : whitespace.all isSpace = true) :
    skipSpaces (whitespace ++ input) = skipSpaces input := by
  revert hspace
  induction whitespace with
  | nil => intro _; rfl
  | cons c rest ih =>
      intro hspace
      simp only [List.all_cons, Bool.and_eq_true] at hspace
      simp [skipSpaces, hspace.1, ih hspace.2]

def StopsLetters : List Char → Prop
  | [] => True
  | c :: _ => c.isAlpha = false

def scanLetters : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
      if c.isAlpha then
        let (letters, suffix) := scanLetters rest
        (c :: letters, suffix)
      else ([], c :: rest)

theorem scanLetters_stops (suffix : List Char) (hstop : StopsLetters suffix) :
    scanLetters suffix = ([], suffix) := by
  cases suffix with
  | nil => rfl
  | cons c rest =>
      change c.isAlpha = false at hstop
      simp [scanLetters, hstop]

theorem scanLetters_append (letters suffix : List Char)
    (hletters : letters.all Char.isAlpha = true) (hstop : StopsLetters suffix) :
    scanLetters (letters ++ suffix) = (letters, suffix) := by
  revert hletters
  induction letters with
  | nil => intro _; exact scanLetters_stops suffix hstop
  | cons c rest ih =>
      intro hletters
      simp only [List.all_cons, Bool.and_eq_true] at hletters
      simp [scanLetters, hletters.1, ih hletters.2]

theorem word_spelling_letters (word : Word) :
    word.spelling.toList.all Char.isAlpha = true := by
  cases word <;> decide

theorem decodeFixed_word (word : Word) :
    decodeFixed word.spelling = some (.word word) := by
  cases word <;> decide

def readWord (input : List Char) : Option (Word × List Char) :=
  let (letters, suffix) := scanLetters input
  match decodeFixed (String.ofList letters) with
  | some (.word word) => some (word, suffix)
  | _ => none

theorem readWord_spelling (word : Word) (suffix : List Char)
    (hstop : StopsLetters suffix) :
    readWord (word.spelling.toList ++ suffix) = some (word, suffix) := by
  simp only [readWord, scanLetters_append _ _ (word_spelling_letters word) hstop,
    String.ofList_toList, decodeFixed_word]

def punctuation : Char → Option Punct
  | '(' => some .lParen
  | ')' => some .rParen
  | '{' => some .lBrace
  | '}' => some .rBrace
  | '[' => some .lBracket
  | ']' => some .rBracket
  | ':' => some .colon
  | ',' => some .comma
  | _ => none

def readAtom (input : List Char) : Option (Atom × List Char) :=
  if input.head? = some '\'' then
    (RustDebugChar.parse input).map (fun result => (.character result.1, result.2))
  else if input.head?.map Char.isDigit = some true then
    (RustDebugRadix.readDecimal input).map (fun result => (.number result.1, result.2))
  else
    match input with
    | [] => none
    | c :: suffix =>
        match punctuation c with
        | some value => some (.punct value, suffix)
        | none => (readWord input).map (fun result => (.word result.1, result.2))

def Boundary : Atom → List Char → Prop
  | .word _, suffix => StopsLetters suffix
  | .number _, suffix => RustDebugRadix.StopsDigits 10 suffix
  | _, _ => True

@[simp] theorem boundary_nil (atom : Atom) : Boundary atom [] := by
  cases atom <;> exact True.intro

theorem boundary_space (atom : Atom) (suffix : List Char) :
    Boundary atom (' ' :: suffix) := by
  cases atom <;> first | rfl | exact True.intro

theorem boundary_punct (atom : Atom) (policy : Scalar → Bool)
    (punct : Punct) (suffix : List Char) :
    Boundary atom (encode policy (.punct punct) ++ suffix) := by
  cases atom <;> cases punct <;> first | rfl | exact True.intro

theorem boundary_character (atom : Atom) (policy : Scalar → Bool)
    (value : Scalar) (suffix : List Char) :
    Boundary atom (encode policy (.character value) ++ suffix) := by
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp
    (RustDebugChar.encode_head (policy value) value)
  simp only [encode, hrest, List.cons_append]
  cases atom <;> first | rfl | exact True.intro

theorem readAtom_word (word : Word) (suffix : List Char)
    (hstop : StopsLetters suffix) :
    readAtom (word.spelling.toList ++ suffix) = some (.word word, suffix) := by
  have hmap := congrArg (Option.map (fun result : Word × List Char =>
    (Atom.word result.1, result.2))) (readWord_spelling word suffix hstop)
  cases word <;> simpa [readAtom, Word.spelling, punctuation] using hmap

theorem readAtom_punct (punct : Punct) (suffix : List Char) :
    readAtom (punct.spelling.toList ++ suffix) = some (.punct punct, suffix) := by
  cases punct <;> rfl

theorem readAtom_number (value : Nat) (suffix : List Char)
    (hstop : RustDebugRadix.StopsDigits 10 suffix) :
    readAtom (RustDebugRadix.encodeDecimal value ++ suffix) =
      some (.number value, suffix) := by
  obtain ⟨c, rest, heq, hdigit⟩ := RustDebugRadix.encodeDecimal_first_digit value
  have hquote : c ≠ '\'' := by
    intro h
    subst c
    simp at hdigit
  have hread := RustDebugRadix.readDecimal_encodeDecimal value suffix hstop
  rw [heq] at hread
  simp only [List.cons_append] at hread
  simp [readAtom, heq, hquote, hdigit, hread]

theorem readAtom_character (policy : Bool) (value : Scalar) (suffix : List Char) :
    readAtom (RustDebugChar.encode policy value ++ suffix) =
      some (.character value, suffix) := by
  simp [readAtom, List.head?_append]

theorem readAtom_encode_append (policy : Scalar → Bool) (atom : Atom)
    (suffix : List Char) (hboundary : Boundary atom suffix) :
    readAtom (encode policy atom ++ suffix) = some (atom, suffix) := by
  cases atom with
  | word word => exact readAtom_word word suffix hboundary
  | punct punct => exact readAtom_punct punct suffix
  | number value => exact readAtom_number value suffix hboundary
  | character value => exact readAtom_character (policy value) value suffix

theorem encode_ne_nil (policy : Scalar → Bool) (atom : Atom) :
    encode policy atom ≠ [] := by
  cases atom with
  | word word => cases word <;> simp [encode, Word.spelling]
  | punct punct => cases punct <;> simp [encode, Punct.spelling]
  | number value => exact RustDebugRadix.encodeDecimal_ne_nil value
  | character value => exact RustDebugChar.encode_ne_nil (policy value) value

theorem encode_length_pos (policy : Scalar → Bool) (atom : Atom) :
    0 < (encode policy atom).length := by
  have hne := encode_ne_nil policy atom
  cases h : encode policy atom with
  | nil => exact False.elim (hne h)
  | cons c rest => simp

theorem skipSpaces_encode_append (policy : Scalar → Bool) (atom : Atom)
    (suffix : List Char) :
    skipSpaces (encode policy atom ++ suffix) = encode policy atom ++ suffix := by
  cases atom with
  | word word => cases word <;> rfl
  | punct punct => cases punct <;> rfl
  | number value =>
      obtain ⟨c, rest, heq, hdigit⟩ := RustDebugRadix.encodeDecimal_first_digit value
      have hspace : c ≠ ' ' := by intro h; subst c; simp at hdigit
      have htab : c ≠ '\t' := by intro h; subst c; simp at hdigit
      have hlf : c ≠ '\n' := by intro h; subst c; simp at hdigit
      have hcr : c ≠ '\r' := by intro h; subst c; simp at hdigit
      simp [encode, heq, skipSpaces, isSpace, hspace, htab, hlf, hcr]
  | character value =>
      obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp
        (RustDebugChar.encode_head (policy value) value)
      simp [encode, hrest, skipSpaces, isSpace]

/-- Fuel bounds the number of emitted atoms; whitespace uses no atom fuel. -/
def lexFuel : Nat → List Char → Option (List Atom)
  | 0, input => if (skipSpaces input).isEmpty then some [] else none
  | fuel + 1, input =>
      let input := skipSpaces input
      if input.isEmpty then some []
      else (readAtom input).bind fun result =>
        (lexFuel fuel result.2).map (List.cons result.1)

@[simp] theorem lexFuel_nil (fuel : Nat) : lexFuel fuel [] = some [] := by
  cases fuel <;> rfl

theorem lexFuel_whitespace_append (fuel : Nat) (whitespace input : List Char)
    (hspace : whitespace.all isSpace = true) :
    lexFuel fuel (whitespace ++ input) = lexFuel fuel input := by
  cases fuel <;> simp only [lexFuel, skipSpaces_append_whitespace _ _ hspace]

@[simp] theorem lexFuel_space (fuel : Nat) (input : List Char) :
    lexFuel fuel (' ' :: input) = lexFuel fuel input := by
  cases fuel <;> rfl

theorem lexFuel_encode_append (fuel : Nat) (policy : Scalar → Bool) (atom : Atom)
    (suffix : List Char) (hboundary : Boundary atom suffix) :
    lexFuel (fuel + 1) (encode policy atom ++ suffix) =
      (lexFuel fuel suffix).map (List.cons atom) := by
  have hne : (encode policy atom ++ suffix).isEmpty = false := by
    have h := encode_ne_nil policy atom
    cases heq : encode policy atom with
    | nil => exact False.elim (h heq)
    | cons c rest => rfl
  change (if (skipSpaces (encode policy atom ++ suffix)).isEmpty then some []
    else (readAtom (skipSpaces (encode policy atom ++ suffix))).bind fun result =>
      (lexFuel fuel result.2).map (List.cons result.1)) = _
  rw [skipSpaces_encode_append]
  simp only [hne, Bool.false_eq_true, ite_false,
    readAtom_encode_append policy atom suffix hboundary, Option.bind_some]

def decodeCharList (input : List Char) : Option (List Atom) :=
  lexFuel input.length input

def decode (input : List Char) : Option (List Atom) := decodeCharList input

def decodeString (input : String) : Option (List Atom) := decodeCharList input.toList

end RegexRel.RustDebugLexer
