module

public import RegexRel.RustParserStream
public import RegexRel.RustCharsetAlphabet

@[expose] public section

namespace RegexRel.RustParserLeaves

open RegexSourceLanguage (Policy Diagnostic Escape acceptsChar escape ClassToken)
open RustAstAdapter (Span)
open RustParserStream (Entry peek sourceSpan)

structure Failure where
  reason : Diagnostic
  span : Span
  deriving DecidableEq

structure ReadLeaf where
  lexical : Escape
  span : Span
  next : Nat

def literal (policy : Policy) (value : Char) (span : Span) (next : Nat) : Except Failure ReadLeaf :=
  if acceptsChar policy value then .ok ⟨.literal value, span, next⟩
  else .error ⟨.nonAlphabetLiteral, span⟩

/-- The slash was consumed by the caller. The next index is the escape
letter's scalar position, and the diagnostic starts at the prior byte boundary. -/
def parseEscape (policy : Policy) (insideClass : Bool) (input : String) (cursor : Nat) :
    Except Failure ReadLeaf :=
  match peek input cursor with
  | none => .error ⟨.trailingBackslash, sourceSpan input (cursor - 1) cursor⟩
  | some entry =>
    let span := sourceSpan input (cursor - 1) (cursor + 1)
    match escape insideClass entry.character with
    | .error reason => .error ⟨reason, span⟩
    | .ok (.literal value) => literal policy value span (cursor + 1)
    | .ok (.charSet set) => .ok ⟨.charSet set, span, cursor + 1⟩

def parseClassAtom (policy : Policy) (first : Bool) (input : String) (classStart cursor : Nat) :
    Except Failure ReadLeaf :=
  match peek input cursor with
  | none => .error ⟨.unterminatedClass, sourceSpan input classStart cursor⟩
  | some entry =>
    let span := sourceSpan input cursor (cursor + 1)
    if entry.character = ']' ∧ first = true then .ok ⟨.literal ']', span, cursor + 1⟩
    else if entry.character = '\\' then parseEscape policy true input (cursor + 1)
    else literal policy entry.character span (cursor + 1)

def ReadLeaf.language (policy : Policy) (leaf : ReadLeaf) : Language Scalar :=
  match leaf.lexical with
  | .literal ch => {word | word = [RustDebugChar.ofChar ch]}
  | .charSet set => {word | ∃ ch, set.test policy.alphabet ch = true ∧ word = [ch]}

theorem literal_contract (policy : Policy) (value : Char) (span : Span) (next : Nat) :
    (acceptsChar policy value = true →
      literal policy value span next = .ok ⟨.literal value, span, next⟩) ∧
    (acceptsChar policy value = false →
      literal policy value span next = .error ⟨.nonAlphabetLiteral, span⟩) := by
  exact ⟨fun admitted => by simp [literal, admitted], fun refused => by simp [literal, refused]⟩

theorem escape_trailing_span (policy : Policy) (insideClass : Bool) (input : String) (cursor : Nat)
    (exhausted : input.toList.length ≤ cursor) :
    parseEscape policy insideClass input cursor =
      .error ⟨.trailingBackslash, sourceSpan input (cursor - 1) cursor⟩ := by
  simp [parseEscape, (RustParserStream.end_of_input input cursor).mpr exhausted]

theorem escape_dispatch (policy : Policy) (insideClass : Bool) (input : String) (cursor : Nat)
    (entry : Entry) (read : peek input cursor = some entry) :
    let span := sourceSpan input (cursor - 1) (cursor + 1)
    parseEscape policy insideClass input cursor =
      match escape insideClass entry.character with
      | .error reason => .error ⟨reason, span⟩
      | .ok (.literal value) => literal policy value span (cursor + 1)
      | .ok (.charSet set) => .ok ⟨.charSet set, span, cursor + 1⟩ := by
  simp [parseEscape, read]

theorem slash_class_atom (policy : Policy) (first : Bool) (input : String) (classStart cursor : Nat)
    (entry : Entry) (read : peek input cursor = some entry) (slash : entry.character = '\\') :
    parseClassAtom policy first input classStart cursor = parseEscape policy true input (cursor + 1) := by
  simp [parseClassAtom, read, slash]

theorem plain_class_atom (policy : Policy) (first : Bool) (input : String) (classStart cursor : Nat)
    (entry : Entry) (read : peek input cursor = some entry) (plain : entry.character ≠ '\\')
    (allowed : entry.character ≠ ']' ∨ first = true) :
    parseClassAtom policy first input classStart cursor =
      match ClassToken.meaning policy first (.raw entry.character) with
      | .ok result => .ok ⟨result, sourceSpan input cursor (cursor + 1), cursor + 1⟩
      | .error reason => .error ⟨reason, sourceSpan input cursor (cursor + 1)⟩ := by
  simp only [parseClassAtom, read, ClassToken.meaning, ite_eq_right plain]
  by_cases close : entry.character = ']'
  · have leading := allowed.resolve_left (by simp [close])
    have asciiClosed : acceptsChar policy ']' = true := by
      cases mode : policy.alphabet <;> simp [acceptsChar, mode, Alphabet.admits, RustDebugChar.ofChar]
    simp [close, leading, asciiClosed]
  · simp [close, literal]
    cases acceptsChar policy entry.character <;> rfl

theorem emitted_set_semantics (policy : Policy) (input : String) (cursor : Nat) (insideClass : Bool)
    (entry : Entry) (set : CharClass) (read : peek input cursor = some entry)
    (classified : escape insideClass entry.character = .ok (.charSet set))
    (fits : RustCharsetAlphabet.Encodable set) :
    parseEscape policy insideClass input cursor =
      .ok ⟨.charSet set, sourceSpan input (cursor - 1) (cursor + 1), cursor + 1⟩ ∧
    ∀ letter, RustIntervals.test (RustCharsetAlphabet.encodeClass policy.alphabet set) letter =
      set.test policy.alphabet letter := by
  exact ⟨by simp [parseEscape, read, classified],
    (RustCharsetAlphabet.encode_class_correct policy.alphabet set fits).2.2⟩

theorem escape_set_fits (insideClass : Bool) (ch : Char) (set : CharClass)
    (classified : escape insideClass ch = .ok (.charSet set)) : RustCharsetAlphabet.Encodable set := by
  have digitRoom : RustCharsetAlphabet.Encodable digit := by
    simp [RustCharsetAlphabet.Encodable, digit, RustCharsetPrimitives.u32Max]
  have wordRoom : RustCharsetAlphabet.Encodable wordClass := by
    simp [RustCharsetAlphabet.Encodable, wordClass, digit, RegexRel.literal, RustCharsetPrimitives.u32Max]
  have spaceRoom : RustCharsetAlphabet.Encodable spaceClass := by
    simp [RustCharsetAlphabet.Encodable, spaceClass, RegexRel.literal, RustCharsetPrimitives.u32Max]
  unfold escape at classified
  split at classified
  · exact (Escape.charSet.inj (Except.ok.inj classified)) ▸ digitRoom
  · exact (Escape.charSet.inj (Except.ok.inj classified)) ▸ digitRoom
  · exact (Escape.charSet.inj (Except.ok.inj classified)) ▸ wordRoom
  · exact (Escape.charSet.inj (Except.ok.inj classified)) ▸ wordRoom
  · exact (Escape.charSet.inj (Except.ok.inj classified)) ▸ spaceRoom
  · exact (Escape.charSet.inj (Except.ok.inj classified)) ▸ spaceRoom
  · simp at classified
  · simp at classified
  · simp at classified
  · simp at classified
  · split at classified <;> simp at classified
  · split at classified
    · simp at classified
    · split at classified
      · simp at classified
      · split at classified <;> simp at classified

theorem parsed_escape_set_fits (policy : Policy) (insideClass : Bool) (input : String) (cursor : Nat)
    (set : CharClass) (span : Span) (next : Nat)
    (ran : parseEscape policy insideClass input cursor = .ok ⟨.charSet set, span, next⟩) :
    RustCharsetAlphabet.Encodable set := by
  unfold parseEscape at ran
  split at ran
  · contradiction
  next entry peeked =>
    cases classified : escape insideClass entry.character with
    | error reason => simp [classified] at ran
    | ok result =>
      cases result with
      | literal value =>
        simp only [classified, literal] at ran
        split at ran <;> simp at ran
      | charSet result =>
        simp [classified, ReadLeaf.mk.injEq] at ran
        obtain ⟨rfl, _, _⟩ := ran
        exact escape_set_fits insideClass entry.character result classified

theorem contextual_backspace (policy : Policy) (input : String) (cursor : Nat) (entry : Entry)
    (read : peek input cursor = some entry) (letter : entry.character = 'b') :
    parseEscape policy true input cursor =
      .ok ⟨.literal (Char.ofNat 8), sourceSpan input (cursor - 1) (cursor + 1), cursor + 1⟩ ∧
    parseEscape policy false input cursor =
      .error ⟨.assertion, sourceSpan input (cursor - 1) (cursor + 1)⟩ := by
  have backspace : acceptsChar policy (Char.ofNat 8) = true := by
    cases mode : policy.alphabet <;> simp [acceptsChar, mode, Alphabet.admits, RustDebugChar.ofChar]
  simp [parseEscape, read, letter, escape, literal, backspace]

theorem escape_policy_examples :
    escape false 'n' = .ok (.literal '\n') ∧ escape false 'r' = .ok (.literal '\r') ∧
    escape false 't' = .ok (.literal '\t') ∧ escape false '0' = .ok (.literal (Char.ofNat 0)) ∧
    escape false '*' = .ok (.literal '*') ∧ escape false '8' = .error .backreference ∧
    escape false 'p' = .error .unknownEscape ∧ escape false 'A' = .error .assertion ∧
    escape false 'd' = .ok (.charSet digit) ∧ escape false 'W' = .ok (.charSet (.complement wordClass)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem leaf_parser_contracts (policy : Policy) (input : String) (cursor : Nat) (insideClass : Bool)
    (leaf : ReadLeaf) (ran : parseEscape policy insideClass input cursor = .ok leaf) :
    leaf.next = cursor + 1 ∧ leaf.span = sourceSpan input (cursor - 1) leaf.next ∧
      leaf.span.start ≤ leaf.span.stop ∧ leaf.span.stop ≤ input.utf8ByteSize ∧
      (⟨leaf.span.start⟩ : String.Pos.Raw).IsValid input ∧ (⟨leaf.span.stop⟩ : String.Pos.Raw).IsValid input := by
  unfold parseEscape at ran
  split at ran
  · contradiction
  next entry read =>
    have split : cursor - 1 ≤ cursor + 1 := by omega
    have valid := RustParserStream.span_valid input (cursor - 1) (cursor + 1) split
    split at ran
    · contradiction
    · unfold literal at ran
      split at ran
      · obtain rfl := (Except.ok.inj ran).symm
        exact ⟨rfl, rfl, valid⟩
      · contradiction
    · obtain rfl := (Except.ok.inj ran).symm
      exact ⟨rfl, rfl, valid⟩

end RegexRel.RustParserLeaves
