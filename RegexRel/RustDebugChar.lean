module

public import RegexRel.RustDebugRadix
public import RegexRel.RustDebugRestore
public import Init.Data.Char.Lemmas

@[expose] public section

/-!
# Quoted character recovery

The short escapes and fixed printable branches follow Rust character Debug.
For all other scalars, the encoder takes an explicit choice between direct
text and a lowercase hexadecimal Unicode escape. Recovery and collision
freedom hold for every choice; identifying Rust's Unicode classification
policy is a separate obligation.
-/

namespace RegexRel.RustDebugChar

open RustDebugRadix
open RustDebugRestore (scalar?)

theorem isScalar_iff_validChar (value : Nat) :
    IsScalar value ↔ value.isValidChar := by
  unfold IsScalar Nat.isValidChar
  omega

def toChar (value : Scalar) : Char :=
  Char.ofNatAux value.val ((isScalar_iff_validChar value.val).mp value.property)

def ofChar (value : Char) : Scalar :=
  ⟨value.toNat, (isScalar_iff_validChar value.toNat).mpr value.valid⟩

@[simp] theorem toChar_toNat (value : Scalar) : (toChar value).toNat = value.val := rfl

@[simp] theorem ofChar_toChar (value : Scalar) : ofChar (toChar value) = value := by
  apply Subtype.ext
  rfl

@[simp] theorem toChar_ofChar (value : Char) : toChar (ofChar value) = value := by
  apply Char.toNat_inj.mp
  rfl

theorem toChar_eq_iff (value : Scalar) (character : Char) :
    toChar value = character ↔ value.val = character.toNat := by
  rw [← Char.toNat_inj, toChar_toNat]

@[simp] theorem scalar?_ofChar (value : Char) :
    scalar? value.toNat = some (ofChar value) :=
  RustDebugRestore.scalar?_value (ofChar value)

def shortEscape (value : Nat) : Option Char :=
  if value = 0 then some '0' else
  if value = 9 then some 't' else
  if value = 10 then some 'n' else
  if value = 13 then some 'r' else
  if value = 39 then some '\'' else
  if value = 92 then some '\\' else none

def fastPrintable (value : Nat) : Bool :=
  decide ((0x20 ≤ value ∧ value ≤ 0x7E) ∨ value = 0xFF9E ∨ value = 0xFF9F)

def encode (escapeUnicode : Bool) (value : Scalar) : List Char :=
  match shortEscape value.val with
  | some letter => ['\'', '\\', letter, '\'']
  | none =>
      if fastPrintable value.val then ['\'', toChar value, '\'']
      else if escapeUnicode then
        ['\'', '\\', 'u', '{'] ++ encodeHex value.val ++ ['}', '\'']
      else ['\'', toChar value, '\'']

/-- Prefix recovery preserves all characters following the closing quote. -/
def parseRaw : List Char → Option (Nat × List Char)
  | '\'' :: '\\' :: '0' :: '\'' :: suffix => some (0, suffix)
  | '\'' :: '\\' :: 't' :: '\'' :: suffix => some (9, suffix)
  | '\'' :: '\\' :: 'n' :: '\'' :: suffix => some (10, suffix)
  | '\'' :: '\\' :: 'r' :: '\'' :: suffix => some (13, suffix)
  | '\'' :: '\\' :: '\'' :: '\'' :: suffix => some (39, suffix)
  | '\'' :: '\\' :: '\\' :: '\'' :: suffix => some (92, suffix)
  | '\'' :: '\\' :: 'u' :: '{' :: input => do
      let (value, rest) ← readHex input
      match rest with
      | '}' :: '\'' :: suffix => some (value, suffix)
      | _ => none
  | '\'' :: value :: '\'' :: suffix =>
      if value = '\\' ∨ value = '\'' then none else some (value.toNat, suffix)
  | _ => none

theorem parseRaw_direct (value : Char) (suffix : List Char)
    (hslash : value ≠ '\\') (hquote : value ≠ '\'') :
    parseRaw (['\'', value, '\''] ++ suffix) = some (value.toNat, suffix) := by
  simp [parseRaw, hslash, hquote]

theorem parseRaw_unicode (value : Nat) (suffix : List Char) :
    parseRaw (['\'', '\\', 'u', '{'] ++ encodeHex value ++ ['}', '\''] ++ suffix) =
      some (value, suffix) := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, parseRaw]
  rw [readHex_encode_delimited value '}' ('\'' :: suffix) (by rfl)]
  rfl

theorem parseRaw_encode_append (escapeUnicode : Bool) (value : Scalar)
    (suffix : List Char) :
    parseRaw (encode escapeUnicode value ++ suffix) = some (value.val, suffix) := by
  by_cases h0 : value.val = 0
  · simp [encode, shortEscape, h0, parseRaw]
  by_cases h9 : value.val = 9
  · simp [encode, shortEscape, h9, parseRaw]
  by_cases h10 : value.val = 10
  · simp [encode, shortEscape, h10, parseRaw]
  by_cases h13 : value.val = 13
  · simp [encode, shortEscape, h13, parseRaw]
  by_cases h39 : value.val = 39
  · simp [encode, shortEscape, h39, parseRaw]
  by_cases h92 : value.val = 92
  · simp [encode, shortEscape, h92, parseRaw]
  have hshort : shortEscape value.val = none := by
    simp [shortEscape, h0, h9, h10, h13, h39, h92]
  have hslash : toChar value ≠ '\\' := by
    intro h
    apply h92
    calc
      value.val = (toChar value).toNat := (toChar_toNat value).symm
      _ = '\\'.toNat := congrArg Char.toNat h
      _ = 92 := by decide
  have hquote : toChar value ≠ '\'' := by
    intro h
    apply h39
    calc
      value.val = (toChar value).toNat := (toChar_toNat value).symm
      _ = '\''.toNat := congrArg Char.toNat h
      _ = 39 := by decide
  simp only [encode, hshort]
  split
  · simpa only [toChar_toNat] using parseRaw_direct (toChar value) suffix hslash hquote
  · cases escapeUnicode with
    | false =>
        simpa only [Bool.false_eq_true, ite_false, toChar_toNat] using
          parseRaw_direct (toChar value) suffix hslash hquote
    | true =>
        simpa only [ite_true] using parseRaw_unicode value.val suffix

def parse (input : List Char) : Option (Scalar × List Char) := do
  let (value, suffix) ← parseRaw input
  let value ← scalar? value
  pure (value, suffix)

@[simp] theorem parse_encode_append (escapeUnicode : Bool) (value : Scalar)
    (suffix : List Char) :
    parse (encode escapeUnicode value ++ suffix) = some (value, suffix) := by
  simp [parse, parseRaw_encode_append]

@[simp] theorem parse_encode (escapeUnicode : Bool) (value : Scalar) :
    parse (encode escapeUnicode value) = some (value, []) := by
  simpa only [List.append_nil] using parse_encode_append escapeUnicode value []

theorem parse_unicode (value : Nat) (suffix : List Char) :
    parse (['\'', '\\', 'u', '{'] ++ encodeHex value ++ ['}', '\''] ++ suffix) =
      (scalar? value).map (fun value => (value, suffix)) := by
  simp only [parse, parseRaw_unicode]
  change (scalar? value).bind (fun value => some (value, suffix)) =
    (scalar? value).map (fun value => (value, suffix))
  cases scalar? value <;> rfl

theorem parse_unicode_none_iff (value : Nat) (suffix : List Char) :
    parse (['\'', '\\', 'u', '{'] ++ encodeHex value ++ ['}', '\''] ++ suffix) = none ↔
      ¬ IsScalar value := by
  rw [parse_unicode]
  simp [RustDebugRestore.scalar?_none_iff]

def decode (input : List Char) : Option Scalar := do
  let (value, suffix) ← parse input
  if suffix.isEmpty then some value else none

theorem decode_encode_append (escapeUnicode : Bool) (value : Scalar)
    (suffix : List Char) :
    decode (encode escapeUnicode value ++ suffix) =
      if suffix.isEmpty then some value else none := by
  simp [decode]

@[simp] theorem decode_encode (escapeUnicode : Bool) (value : Scalar) :
    decode (encode escapeUnicode value) = some value := by
  simp [decode]

theorem decode_encode_nonempty_suffix (escapeUnicode : Bool) (value : Scalar)
    (suffix : List Char) (hne : suffix ≠ []) :
    decode (encode escapeUnicode value ++ suffix) = none := by
  simp [decode_encode_append, hne]

theorem encode_eq_imp (leftPolicy rightPolicy : Bool) {left right : Scalar}
    (h : encode leftPolicy left = encode rightPolicy right) : left = right := by
  have hdecoded := congrArg decode h
  simpa only [decode_encode, Option.some.injEq] using hdecoded

theorem encode_injective (policy : Bool) : Function.Injective (encode policy) := by
  intro left right h
  exact encode_eq_imp policy policy h

theorem encode_eq_iff (policy : Bool) (left right : Scalar) :
    encode policy left = encode policy right ↔ left = right :=
  (encode_injective policy).eq_iff

@[simp] theorem encode_head (policy : Bool) (value : Scalar) :
    (encode policy value).head? = some '\'' := by
  unfold encode
  split
  · rfl
  · split
    · rfl
    · cases policy <;> rfl

theorem encode_ne_nil (policy : Bool) (value : Scalar) : encode policy value ≠ [] := by
  intro h
  have hhead := encode_head policy value
  rw [h] at hhead
  cases hhead

end RegexRel.RustDebugChar
