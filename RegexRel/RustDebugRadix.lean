module

public import RegexRel.Alphabet
public import Init.Data.Nat.ToString
import all Init.Data.Repr

@[expose] public section

/-!
# Decimal and lowercase hexadecimal lexical recovery

The encoders use the concrete digit lists underlying Lean's natural-number
representation.  The readers check their input, reject an empty numeral, and
accept leading zeroes.  Prefix recovery requires an explicit nondigit boundary:
adjacent digits belong to the same numeral.
-/

namespace RegexRel.RustDebugRadix

def digitValue : Char → Option Nat
  | '0' => some 0
  | '1' => some 1
  | '2' => some 2
  | '3' => some 3
  | '4' => some 4
  | '5' => some 5
  | '6' => some 6
  | '7' => some 7
  | '8' => some 8
  | '9' => some 9
  | 'a' => some 10
  | 'b' => some 11
  | 'c' => some 12
  | 'd' => some 13
  | 'e' => some 14
  | 'f' => some 15
  | _ => none

def digit? (base : Nat) (c : Char) : Option Nat := do
  let value ← digitValue c
  if value < base then some value else none

def readAll (base : Nat) : Nat → List Char → Option Nat
  | value, [] => some value
  | value, c :: rest => do
      let digit ← digit? base c
      readAll base (base * value + digit) rest

def decodeDigits (base : Nat) : List Char → Option Nat
  | [] => none
  | c :: rest => readAll base 0 (c :: rest)

def encodeDecimal (value : Nat) : List Char := Nat.toDigits 10 value
def encodeHex (value : Nat) : List Char := Nat.toDigits 16 value
def decodeDecimal : List Char → Option Nat := decodeDigits 10
def decodeHex : List Char → Option Nat := decodeDigits 16

def decimalString (value : Nat) : String := String.ofList (encodeDecimal value)
def hexString (value : Nat) : String := String.ofList (encodeHex value)
def decodeDecimalString (input : String) : Option Nat := decodeDecimal input.toList
def decodeHexString (input : String) : Option Nat := decodeHex input.toList

def scanDigits (base : Nat) : Nat → List Char → Nat × List Char
  | value, [] => (value, [])
  | value, c :: rest =>
      match digit? base c with
      | none => (value, c :: rest)
      | some digit => scanDigits base (base * value + digit) rest

def readDigits (base : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest => (digit? base c).map (fun digit => scanDigits base digit rest)

def StopsDigits (base : Nat) : List Char → Prop
  | [] => True
  | c :: _ => digit? base c = none

def readDecimal : List Char → Option (Nat × List Char) := readDigits 10
def readHex : List Char → Option (Nat × List Char) := readDigits 16

theorem digit?_digitChar {base value : Nat} (hvalue : value < base)
    (hbase : base ≤ 16) : digit? base (Nat.digitChar value) = some value := by
  match value with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [Nat.digitChar, digit?, digitValue, hvalue]
  | _ + 16 => omega

theorem readAll_append (base initial : Nat) (left right : List Char) :
    readAll base initial (left ++ right) =
      (readAll base initial left).bind (fun value => readAll base value right) := by
  induction left generalizing initial with
  | nil => simp [readAll]
  | cons c rest ih => simp [readAll, ih, Option.bind_assoc]

theorem readAll_toDigits {base : Nat} (hbase : 1 < base) (hle : base ≤ 16)
    (value : Nat) : readAll base 0 (Nat.toDigits base value) = some value := by
  induction value using Nat.base_induction base hbase with
  | single value hvalue =>
      simp [Nat.toDigits_of_lt_base hvalue, readAll, digit?_digitChar hvalue hle]
  | digit value digit hdigit hvalue ih =>
      rw [← Nat.toDigits_append_toDigits hbase hvalue hdigit,
        readAll_append, ih, Nat.toDigits_of_lt_base hdigit]
      simp [readAll, digit?_digitChar hdigit hle]

theorem decodeDigits_toDigits {base : Nat} (hbase : 1 < base) (hle : base ≤ 16)
    (value : Nat) : decodeDigits base (Nat.toDigits base value) = some value := by
  cases h : Nat.toDigits base value with
  | nil => exact False.elim (Nat.toDigits_ne_nil h)
  | cons c rest =>
      simpa [decodeDigits, h] using readAll_toDigits hbase hle value

@[simp] theorem decodeDecimal_encodeDecimal (value : Nat) :
    decodeDecimal (encodeDecimal value) = some value :=
  decodeDigits_toDigits (by decide) (by decide) value

@[simp] theorem decodeHex_encodeHex (value : Nat) :
    decodeHex (encodeHex value) = some value :=
  decodeDigits_toDigits (by decide) (by decide) value

theorem encodeDecimal_ne_nil (value : Nat) : encodeDecimal value ≠ [] :=
  Nat.toDigits_ne_nil

theorem encodeHex_ne_nil (value : Nat) : encodeHex value ≠ [] :=
  Nat.toDigits_ne_nil

theorem encodeDecimal_injective : Function.Injective encodeDecimal := by
  intro left right h
  have hdecoded := congrArg decodeDecimal h
  simpa using hdecoded

theorem encodeHex_injective : Function.Injective encodeHex := by
  intro left right h
  have hdecoded := congrArg decodeHex h
  simpa using hdecoded

@[simp] theorem decodeDecimalString_decimalString (value : Nat) :
    decodeDecimalString (decimalString value) = some value := by
  simp [decodeDecimalString, decimalString]

@[simp] theorem decodeHexString_hexString (value : Nat) :
    decodeHexString (hexString value) = some value := by
  simp [decodeHexString, hexString]

theorem decimalString_eq_repr (value : Nat) : decimalString value = value.repr :=
  Nat.repr_eq_ofList_toDigits.symm

theorem decimalString_injective : Function.Injective decimalString := by
  intro left right h
  have hdecoded := congrArg decodeDecimalString h
  simpa using hdecoded

theorem hexString_injective : Function.Injective hexString := by
  intro left right h
  have hdecoded := congrArg decodeHexString h
  simpa using hdecoded

theorem scanDigits_append_of_readAll (base initial : Nat) (left : List Char)
    (value : Nat) (suffix : List Char)
    (hread : readAll base initial left = some value) :
    scanDigits base initial (left ++ suffix) = scanDigits base value suffix := by
  induction left generalizing initial with
  | nil =>
      have hvalue : initial = value := by simpa [readAll] using hread
      simp [hvalue]
  | cons c rest ih =>
      cases hdigit : digit? base c with
      | none => simp [readAll, hdigit] at hread
      | some digit =>
          have hrest : readAll base (base * initial + digit) rest = some value := by
            simpa [readAll, hdigit] using hread
          simpa [scanDigits, hdigit] using ih (initial := base * initial + digit) hrest

theorem scanDigits_stops (base value : Nat) (suffix : List Char)
    (hstop : StopsDigits base suffix) : scanDigits base value suffix = (value, suffix) := by
  cases suffix with
  | nil => rfl
  | cons c rest =>
      change digit? base c = none at hstop
      simp [scanDigits, hstop]

theorem readDigits_append_of_readAll (base : Nat) (left : List Char)
    (value : Nat) (suffix : List Char) (hne : left ≠ [])
    (hread : readAll base 0 left = some value) (hstop : StopsDigits base suffix) :
    readDigits base (left ++ suffix) = some (value, suffix) := by
  cases left with
  | nil => exact False.elim (hne rfl)
  | cons c rest =>
      cases hdigit : digit? base c with
      | none => simp [readAll, hdigit] at hread
      | some digit =>
          have hrest : readAll base digit rest = some value := by
            simpa [readAll, hdigit] using hread
          simp only [List.cons_append, readDigits, hdigit, Option.map_some]
          rw [scanDigits_append_of_readAll base digit rest value suffix hrest,
            scanDigits_stops base value suffix hstop]

theorem readDigits_toDigits {base : Nat} (hbase : 1 < base) (hle : base ≤ 16)
    (value : Nat) (suffix : List Char) (hstop : StopsDigits base suffix) :
    readDigits base (Nat.toDigits base value ++ suffix) = some (value, suffix) :=
  readDigits_append_of_readAll base (Nat.toDigits base value) value suffix
    Nat.toDigits_ne_nil (readAll_toDigits hbase hle value) hstop

theorem readDecimal_encodeDecimal (value : Nat) (suffix : List Char)
    (hstop : StopsDigits 10 suffix) :
    readDecimal (encodeDecimal value ++ suffix) = some (value, suffix) :=
  readDigits_toDigits (by decide) (by decide) value suffix hstop

theorem readHex_encodeHex (value : Nat) (suffix : List Char)
    (hstop : StopsDigits 16 suffix) :
    readHex (encodeHex value ++ suffix) = some (value, suffix) :=
  readDigits_toDigits (by decide) (by decide) value suffix hstop

theorem readDecimal_encode_delimited (value : Nat) (delimiter : Char) (suffix : List Char)
    (hdelimiter : digit? 10 delimiter = none) :
    readDecimal (encodeDecimal value ++ delimiter :: suffix) =
      some (value, delimiter :: suffix) :=
  readDecimal_encodeDecimal value (delimiter :: suffix) hdelimiter

theorem readHex_encode_delimited (value : Nat) (delimiter : Char) (suffix : List Char)
    (hdelimiter : digit? 16 delimiter = none) :
    readHex (encodeHex value ++ delimiter :: suffix) =
      some (value, delimiter :: suffix) :=
  readHex_encodeHex value (delimiter :: suffix) hdelimiter

theorem readAll_accepted (base initial : Nat) (input : List Char) (value : Nat)
    (hread : readAll base initial input = some value) :
    ∀ c ∈ input, ∃ digit, digit? base c = some digit := by
  induction input generalizing initial with
  | nil => simp
  | cons c rest ih =>
      cases hdigit : digit? base c with
      | none => simp [readAll, hdigit] at hread
      | some digit =>
          have hrest : readAll base (base * initial + digit) rest = some value := by
            simpa [readAll, hdigit] using hread
          intro character hmem
          rcases List.mem_cons.mp hmem with hhead | htail
          · subst character
            exact ⟨digit, hdigit⟩
          · exact ih (initial := base * initial + digit) hrest character htail

theorem digit?_mem_toDigits {base value : Nat} (hbase : 1 < base) (hle : base ≤ 16)
    {c : Char} (hmem : c ∈ Nat.toDigits base value) :
    ∃ digit, digit? base c = some digit :=
  readAll_accepted base 0 (Nat.toDigits base value) value
    (readAll_toDigits hbase hle value) c hmem

theorem not_mem_toDigits_of_digit?_none {base value : Nat} (hbase : 1 < base)
    (hle : base ≤ 16) {c : Char} (hnone : digit? base c = none) :
    c ∉ Nat.toDigits base value := by
  intro hmem
  obtain ⟨digit, hdigit⟩ := digit?_mem_toDigits hbase hle hmem
  rw [hnone] at hdigit
  cases hdigit

theorem encodeHex_mem_digit {value : Nat} {c : Char} (hmem : c ∈ encodeHex value) :
    ∃ digit, digit? 16 c = some digit :=
  digit?_mem_toDigits (by decide) (by decide) hmem

theorem encodeHex_no_closeBrace (value : Nat) : '}' ∉ encodeHex value :=
  not_mem_toDigits_of_digit?_none (by decide) (by decide) (by rfl)

theorem encodeDecimal_mem_isDigit {value : Nat} {c : Char}
    (hmem : c ∈ encodeDecimal value) : c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem

theorem encodeDecimal_head_isDigit {value : Nat} {c : Char} {rest : List Char}
    (h : encodeDecimal value = c :: rest) : c.isDigit = true := by
  apply encodeDecimal_mem_isDigit (value := value)
  simp [h]

theorem encodeDecimal_first_digit (value : Nat) :
    ∃ c rest, encodeDecimal value = c :: rest ∧ c.isDigit = true := by
  cases h : encodeDecimal value with
  | nil => exact False.elim (encodeDecimal_ne_nil value h)
  | cons c rest => exact ⟨c, rest, rfl, encodeDecimal_head_isDigit h⟩

theorem encodeHex_length_le_six {value : Nat} (hvalue : value ≤ 0x10FFFF) :
    (encodeHex value).length ≤ 6 := by
  apply (Nat.length_toDigits_le_iff (b := 16) (by decide) (by decide)).2
  omega

end RegexRel.RustDebugRadix
