module

public import RegexRel.RustDebugFormat
public import Init.Data.Nat.Bitwise
public import Init.Data.UInt.Bitwise

@[expose] public section

/-!
# Source-shaped Unicode property wrappers

The range tests in this module follow Rust 1.99.1's `core/char/methods.rs`.
The four compressed property queries remain explicit, so their algorithmic
refinement can be proved independently and then substituted. Guarded agreement
only requests equality at arguments that the corresponding Rust wrapper uses.

The whitespace map below follows the installed Unicode 17 source. Its packed
lookup is proved equal to an independent interval characterization; the proof
does not enumerate all Unicode scalars.
-/

namespace RegexRel.RustUnicodeProperties

/-- The four compressed Unicode table queries used by character Debug. -/
structure Tables where
  cf : Nat → Bool
  cnPlanes03 : Nat → Bool
  defaultIgnorable : Nat → Bool
  graphemeExtend : Nat → Bool

/-- Literal `WHITESPACE_MAP` bytes from Rust 1.99.1 / Unicode 17.0.0.
The first bit is the low-byte plane-zero map; the second is the U+20xx map. -/
def whitespaceMap : List Nat := [
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 4096 in
theorem whitespaceMap_length : whitespaceMap.length = 256 := by decide

set_option maxRecDepth 4096 in
/-- This certificate checks only the 256 literal map positions. -/
theorem whitespaceMap_lowBit_certificate :
    ∀ index : Fin 256,
      decide ((whitespaceMap.getD index.val 0 &&& 1) ≠ 0) =
        decide (index.val = 0x85 ∨ index.val = 0xA0) := by decide

set_option maxRecDepth 4096 in
theorem whitespaceMap_highBit_certificate :
    ∀ index : Fin 256,
      decide ((whitespaceMap.getD index.val 0 &&& 2) ≠ 0) =
        decide (index.val ≤ 10 ∨ index.val = 0x28 ∨ index.val = 0x29 ∨
          index.val = 0x2F ∨ index.val = 0x5F) := by decide

theorem whitespaceMap_lowBit {index : Nat} (h : index < 256) :
    decide ((whitespaceMap.getD index 0 &&& 1) ≠ 0) =
      decide (index = 0x85 ∨ index = 0xA0) :=
  whitespaceMap_lowBit_certificate ⟨index, h⟩

theorem whitespaceMap_highBit {index : Nat} (h : index < 256) :
    decide ((whitespaceMap.getD index 0 &&& 2) ≠ 0) =
      decide (index ≤ 10 ∨ index = 0x28 ∨ index = 0x29 ∨
        index = 0x2F ∨ index = 0x5F) :=
  whitespaceMap_highBit_certificate ⟨index, h⟩

/-- Arithmetic view of the source's packed map lookup. -/
def whiteSpaceLookupArithmetic (value : Nat) : Bool :=
  match value / 256 with
  | 0 => decide ((whitespaceMap.getD (value % 256) 0 &&& 1) ≠ 0)
  | 22 => decide (value = 0x1680)
  | 32 => decide ((whitespaceMap.getD (value % 256) 0 &&& 2) ≠ 0)
  | 48 => decide (value = 0x3000)
  | _ => false

/-- The source bit shift and low-byte mask, interpreted on unsigned values.
As in Rust, ASCII whitespace is handled by the outer wrapper, not this map. -/
def whiteSpaceLookup (value : Nat) : Bool :=
  match value >>> 8 with
  | 0 => decide ((whitespaceMap.getD (value &&& 0xFF) 0 &&& 1) ≠ 0)
  | 22 => decide (value = 0x1680)
  | 32 => decide ((whitespaceMap.getD (value &&& 0xFF) 0 &&& 2) ≠ 0)
  | 48 => decide (value = 0x3000)
  | _ => false

theorem whiteSpaceLookup_eq_arithmetic (value : Nat) :
    whiteSpaceLookup value = whiteSpaceLookupArithmetic value := by
  have hshift : value >>> 8 = value / 256 := by
    simpa using Nat.shiftRight_eq_div_pow value 8
  have hmask : value &&& 0xFF = value % 256 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod value 8
  simp only [whiteSpaceLookup, whiteSpaceLookupArithmetic, hshift, hmask]

/-- Independent non-ASCII whitespace meaning, expressed as code-point ranges. -/
def whiteSpaceSpec (value : Nat) : Bool :=
  decide (value = 0x85 ∨ value = 0xA0 ∨ value = 0x1680 ∨
    (0x2000 ≤ value ∧ value ≤ 0x200A) ∨ value = 0x2028 ∨ value = 0x2029 ∨
    value = 0x202F ∨ value = 0x205F ∨ value = 0x3000)

/-- All natural-number queries, using two finite byte certificates and
symbolic quotient/remainder arithmetic rather than scalar enumeration. -/
theorem whiteSpaceLookupArithmetic_eq_spec (value : Nat) :
    whiteSpaceLookupArithmetic value = whiteSpaceSpec value := by
  by_cases h0 : value / 256 = 0
  · simp only [whiteSpaceLookupArithmetic, h0]
    rw [whitespaceMap_lowBit (Nat.mod_lt _ (by decide))]
    apply Bool.eq_iff_iff.mpr
    simp [whiteSpaceSpec]
    omega
  by_cases h22 : value / 256 = 22
  · simp only [whiteSpaceLookupArithmetic, h22]
    apply Bool.eq_iff_iff.mpr
    simp [whiteSpaceSpec]
    omega
  by_cases h32 : value / 256 = 32
  · simp only [whiteSpaceLookupArithmetic, h32]
    rw [whitespaceMap_highBit (Nat.mod_lt _ (by decide))]
    apply Bool.eq_iff_iff.mpr
    simp [whiteSpaceSpec]
    omega
  by_cases h48 : value / 256 = 48
  · simp only [whiteSpaceLookupArithmetic, h48]
    apply Bool.eq_iff_iff.mpr
    simp [whiteSpaceSpec]
    omega
  have hlookup : whiteSpaceLookupArithmetic value = false := by
    simp [whiteSpaceLookupArithmetic]
  rw [hlookup]
  apply Bool.eq_iff_iff.mpr
  simp [whiteSpaceSpec]
  omega

theorem whiteSpaceLookup_eq_spec (value : Nat) :
    whiteSpaceLookup value = whiteSpaceSpec value := by
  rw [whiteSpaceLookup_eq_arithmetic, whiteSpaceLookupArithmetic_eq_spec]

def isWhitespace (value : Nat) : Bool :=
  if value = 0x20 ∨ (9 ≤ value ∧ value ≤ 13) then true else
  if value ≤ 0x84 then false else
  whiteSpaceLookup value

def whitespaceSpec (value : Nat) : Bool :=
  decide ((9 ≤ value ∧ value ≤ 13) ∨ value = 0x20 ∨
    value = 0x85 ∨ value = 0xA0 ∨ value = 0x1680 ∨
    (0x2000 ≤ value ∧ value ≤ 0x200A) ∨ value = 0x2028 ∨ value = 0x2029 ∨
    value = 0x202F ∨ value = 0x205F ∨ value = 0x3000)

theorem isWhitespace_eq_spec (value : Nat) :
    isWhitespace value = whitespaceSpec value := by
  unfold isWhitespace
  rw [whiteSpaceLookup_eq_spec]
  split
  · apply Bool.eq_iff_iff.mpr
    simp [whitespaceSpec]
    omega
  · split
    · apply Bool.eq_iff_iff.mpr
      simp [whitespaceSpec]
      omega
    · apply Bool.eq_iff_iff.mpr
      simp [whitespaceSpec, whiteSpaceSpec]
      omega

set_option maxRecDepth 4096 in
theorem whitespaceMap_byte_bounds :
    ∀ value ∈ whitespaceMap, value < 256 := by decide

def whitespaceByteMap : List UInt8 := whitespaceMap.map UInt8.ofNat

theorem whitespaceByteMap_getD (index : Nat) :
    (whitespaceByteMap.getD index 0).toNat = whitespaceMap.getD index 0 := by
  cases hentry : whitespaceMap[index]? with
  | none => simp [whitespaceByteMap, List.getD_eq_getElem?_getD, hentry]
  | some value =>
      simp only [whitespaceByteMap, List.getD_eq_getElem?_getD,
        List.getElem?_map, hentry, Option.map_some, Option.getD_some]
      exact UInt8.toNat_ofNat_of_lt'
        (whitespaceMap_byte_bounds value (List.mem_of_getElem? hentry))

/-- The source `c as usize & 0xff` index, valid on both supported word sizes. -/
def whitespaceWordIndex (value : UInt32) : Nat :=
  ((USize.ofNat value.toNat) &&& (0xFF : USize)).toNat

theorem whitespaceWordIndex_eq (value : UInt32) :
    whitespaceWordIndex value = value.toNat % 256 := by
  have hcast : (USize.ofNat value.toNat).toNat = value.toNat :=
    USize.toNat_ofNat_of_lt_32 (UInt32.toNat_lt value)
  have hmask : (0xFF : USize).toNat = 0xFF := by simp
  simp only [whitespaceWordIndex, USize.toNat_and, hcast, hmask]
  simpa using Nat.and_two_pow_sub_one_eq_mod value.toNat 8

theorem whitespaceWordIndex_lt (value : UInt32) :
    whitespaceWordIndex value < whitespaceByteMap.length := by
  rw [whitespaceWordIndex_eq]
  simp only [whitespaceByteMap, List.length_map, whitespaceMap_length]
  exact Nat.mod_lt _ (by decide)

/-- Packed lookup using actual unsigned shifts, masks, casts and byte tests.
List access models the fixed array's indexed value; the preceding theorem
establishes that the source index is always in bounds. -/
def whiteSpaceLookupWord (value : UInt32) : Bool :=
  match (value >>> (8 : UInt32)).toNat with
  | 0 => decide ((whitespaceByteMap.getD (whitespaceWordIndex value) 0 &&& (1 : UInt8)) ≠ 0)
  | 22 => decide (value = (0x1680 : UInt32))
  | 32 => decide ((whitespaceByteMap.getD (whitespaceWordIndex value) 0 &&& (2 : UInt8)) ≠ 0)
  | 48 => decide (value = (0x3000 : UInt32))
  | _ => false

theorem whiteSpaceLookupWord_eq (value : UInt32) :
    whiteSpaceLookupWord value = whiteSpaceLookup value.toNat := by
  have hshift : (value >>> (8 : UInt32)).toNat = value.toNat / 256 := by
    simp only [UInt32.toNat_shiftRight, UInt32.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  rw [whiteSpaceLookup_eq_arithmetic]
  simp only [whiteSpaceLookupWord, whiteSpaceLookupArithmetic, hshift,
    ne_eq, ← UInt8.toNat_inj, UInt8.toNat_and, whitespaceByteMap_getD,
    whitespaceWordIndex_eq, UInt8.toNat_ofNat,
    ← UInt32.toNat_inj, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]

def isWhitespaceWord (value : UInt32) : Bool :=
  if value = (0x20 : UInt32) ∨ ((9 : UInt32) ≤ value ∧ value ≤ (13 : UInt32)) then true else
  if value ≤ (0x84 : UInt32) then false else
  whiteSpaceLookupWord value

theorem isWhitespaceWord_eq (value : UInt32) :
    isWhitespaceWord value = isWhitespace value.toNat := by
  simp only [isWhitespaceWord, isWhitespace, whiteSpaceLookupWord_eq,
    ← UInt32.toNat_inj, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]

theorem isWhitespaceWord_eq_spec (value : UInt32) :
    isWhitespaceWord value = whitespaceSpec value.toNat := by
  rw [isWhitespaceWord_eq, isWhitespace_eq_spec]

def isControl (value : Nat) : Bool :=
  decide (value ≤ 0x1F ∨ (0x7F ≤ value ∧ value ≤ 0x9F))

def isPrivateUse (value : Nat) : Bool :=
  decide ((0xE000 ≤ value ∧ value ≤ 0xF8FF) ∨
    (0xF0000 ≤ value ∧ value ≤ 0xFFFFD) ∨
    (0x100000 ≤ value ∧ value ≤ 0x10FFFD))

def isFormatControl (tables : Tables) (value : Nat) : Bool :=
  decide (0xAC < value) && tables.cf value

def isDefaultIgnorable (tables : Tables) (value : Nat) : Bool :=
  decide (0xAC < value) && tables.defaultIgnorable value

def isGraphemeExtender (tables : Tables) (value : Nat) : Bool :=
  decide (0x2FF < value) && tables.graphemeExtend value

/-- The source's explicitly assigned ranges in planes four and above. -/
def highAssigned (value : Nat) : Bool :=
  decide (value = 0xE0001 ∨
    (0xE0020 ≤ value ∧ value ≤ 0xE007F) ∨
    (0xE0100 ≤ value ∧ value ≤ 0xE01EF) ∨
    (0xF0000 ≤ value ∧ value ≤ 0xFFFFD) ∨
    (0x100000 ≤ value ∧ value ≤ 0x10FFFD))

def isAssigned (tables : Tables) (value : Nat) : Bool :=
  if value ≤ 0x377 then true else
  if value ≤ 0x3FFFD then !(tables.cnPlanes03 value) else
  highAssigned value

theorem isControl_eq_true_iff (value : Nat) :
    isControl value = true ↔
      value ≤ 0x1F ∨ (0x7F ≤ value ∧ value ≤ 0x9F) := by
  simp [isControl]

theorem isPrivateUse_eq_true_iff (value : Nat) :
    isPrivateUse value = true ↔
      (0xE000 ≤ value ∧ value ≤ 0xF8FF) ∨
      (0xF0000 ≤ value ∧ value ≤ 0xFFFFD) ∨
      (0x100000 ≤ value ∧ value ≤ 0x10FFFD) := by
  simp [isPrivateUse]

theorem highAssigned_eq_true_iff (value : Nat) :
    highAssigned value = true ↔
      value = 0xE0001 ∨
      (0xE0020 ≤ value ∧ value ≤ 0xE007F) ∨
      (0xE0100 ≤ value ∧ value ≤ 0xE01EF) ∨
      (0xF0000 ≤ value ∧ value ≤ 0xFFFFD) ∨
      (0x100000 ≤ value ∧ value ≤ 0x10FFFD) := by
  simp [highAssigned]

theorem isFormatControl_eq_true_iff (tables : Tables) (value : Nat) :
    isFormatControl tables value = true ↔
      0xAC < value ∧ tables.cf value = true := by
  simp [isFormatControl]

theorem isDefaultIgnorable_eq_true_iff (tables : Tables) (value : Nat) :
    isDefaultIgnorable tables value = true ↔
      0xAC < value ∧ tables.defaultIgnorable value = true := by
  simp [isDefaultIgnorable]

theorem isGraphemeExtender_eq_true_iff (tables : Tables) (value : Nat) :
    isGraphemeExtender tables value = true ↔
      0x2FF < value ∧ tables.graphemeExtend value = true := by
  simp [isGraphemeExtender]

theorem isFormatControl_below_guard (tables : Tables) {value : Nat}
    (h : value ≤ 0xAC) : isFormatControl tables value = false := by
  simp [isFormatControl, Nat.not_lt.mpr h]

theorem isDefaultIgnorable_below_guard (tables : Tables) {value : Nat}
    (h : value ≤ 0xAC) : isDefaultIgnorable tables value = false := by
  simp [isDefaultIgnorable, Nat.not_lt.mpr h]

theorem isGraphemeExtender_below_guard (tables : Tables) {value : Nat}
    (h : value ≤ 0x2FF) : isGraphemeExtender tables value = false := by
  simp [isGraphemeExtender, Nat.not_lt.mpr h]

theorem isAssigned_low (tables : Tables) {value : Nat}
    (h : value ≤ 0x377) : isAssigned tables value = true := by
  simp [isAssigned, h]

theorem isAssigned_middle (tables : Tables) {value : Nat}
    (hlo : 0x377 < value) (hhi : value ≤ 0x3FFFD) :
    isAssigned tables value = !(tables.cnPlanes03 value) := by
  simp [isAssigned, Nat.not_le.mpr hlo, hhi]

theorem isAssigned_high (tables : Tables) {value : Nat}
    (h : 0x3FFFD < value) :
    isAssigned tables value = highAssigned value := by
  have hlo : ¬ value ≤ 0x377 := by omega
  simp [isAssigned, hlo, Nat.not_le.mpr h]

theorem isAssigned_eq_true_iff (tables : Tables) (value : Nat) :
    isAssigned tables value = true ↔
      value ≤ 0x377 ∨
      (0x378 ≤ value ∧ value ≤ 0x3FFFD ∧ tables.cnPlanes03 value = false) ∨
      highAssigned value = true := by
  by_cases hlo : value ≤ 0x377
  · simp [isAssigned, hlo]
  by_cases hhi : value ≤ 0x3FFFD
  · have hmin : 0x378 ≤ value := by omega
    have hhigh : highAssigned value = false := by
      simp only [highAssigned, decide_eq_false_iff_not]
      omega
    simp [isAssigned, hlo, hhi, hmin, hhigh]
  · have hmin : 0x378 ≤ value := by omega
    simp [isAssigned, hlo, hhi, hmin]

/-- Each of the final two code points of a high plane is unassigned. -/
theorem isAssigned_high_plane_end (tables : Tables) (plane : Nat)
    (hplane : 4 ≤ plane) (tail : Nat) (htail : tail = 0xFFFE ∨ tail = 0xFFFF) :
    isAssigned tables (plane * 0x10000 + tail) = false := by
  rw [isAssigned_high tables (by omega)]
  simp only [highAssigned, decide_eq_false_iff_not]
  omega

/-- Exactly the table agreements needed at this query. Values behind a false
guard, or outside the middle assignment branch, are deliberately unrestricted. -/
structure AgreementAt (left right : Tables) (value : Nat) : Prop where
  cf : 0xAC < value → left.cf value = right.cf value
  cnPlanes03 : 0x377 < value → value ≤ 0x3FFFD →
    left.cnPlanes03 value = right.cnPlanes03 value
  defaultIgnorable : 0xAC < value →
    left.defaultIgnorable value = right.defaultIgnorable value
  graphemeExtend : 0x2FF < value → left.graphemeExtend value = right.graphemeExtend value

def classify (tables : Tables) (value : Nat) : RustDebugFormat.Properties where
  isControl := isControl value
  isPrivateUse := isPrivateUse value
  isWhitespace := isWhitespace value
  isGraphemeExtender := isGraphemeExtender tables value
  isDefaultIgnorable := isDefaultIgnorable tables value
  isFormatControl := isFormatControl tables value
  isAssigned := isAssigned tables value

def classifier (tables : Tables) : RustDebugFormat.Classifier :=
  fun value => classify tables value.val

def escapePolicy (tables : Tables) (value : Scalar) : Bool :=
  RustDebugFormat.policy (classifier tables) value

def formatChar (tables : Tables) (value : Scalar) : List Char :=
  RustDebugFormat.formatChar (classifier tables value) value

/-- Compressed-query refinement composes through the actual wrapper guards. -/
theorem classify_eq_of_agreement (left right : Tables) (value : Nat)
    (h : AgreementAt left right value) : classify left value = classify right value := by
  have hcf : isFormatControl left value = isFormatControl right value := by
    by_cases hg : 0xAC < value
    · simp [isFormatControl, hg, h.cf hg]
    · simp [isFormatControl, hg]
  have hdi : isDefaultIgnorable left value = isDefaultIgnorable right value := by
    by_cases hg : 0xAC < value
    · simp [isDefaultIgnorable, hg, h.defaultIgnorable hg]
    · simp [isDefaultIgnorable, hg]
  have hge : isGraphemeExtender left value = isGraphemeExtender right value := by
    by_cases hg : 0x2FF < value
    · simp [isGraphemeExtender, hg, h.graphemeExtend hg]
    · simp [isGraphemeExtender, hg]
  have hcn : isAssigned left value = isAssigned right value := by
    by_cases hlo : value ≤ 0x377
    · simp [isAssigned, hlo]
    by_cases hhi : value ≤ 0x3FFFD
    · simp [isAssigned, hlo, hhi, h.cnPlanes03 (by omega) hhi]
    · simp [isAssigned, hlo, hhi]
  simp only [classify, hcf, hdi, hge, hcn]

theorem classifier_eq_of_agreement (left right : Tables)
    (h : ∀ value : Scalar, AgreementAt left right value.val) :
    classifier left = classifier right := by
  funext value
  exact classify_eq_of_agreement left right value.val (h value)

theorem escapePolicy_eq_of_agreement (left right : Tables) (value : Scalar)
    (h : AgreementAt left right value.val) :
    escapePolicy left value = escapePolicy right value := by
  unfold escapePolicy RustDebugFormat.policy classifier
  rw [classify_eq_of_agreement left right value.val h]

theorem formatChar_eq_of_agreement (left right : Tables) (value : Scalar)
    (h : AgreementAt left right value.val) :
    formatChar left value = formatChar right value := by
  unfold formatChar classifier
  rw [classify_eq_of_agreement left right value.val h]

theorem formatChar_eq_encode (tables : Tables) (value : Scalar) :
    formatChar tables value = RustDebugChar.encode (escapePolicy tables value) value :=
  RustDebugFormat.formatChar_policy (classifier tables) value

theorem parse_formatChar_append (tables : Tables) (value : Scalar) (suffix : List Char) :
    RustDebugChar.parse (formatChar tables value ++ suffix) = some (value, suffix) :=
  RustDebugFormat.parse_formatChar_append (classifier tables value) value suffix

theorem formatChar_eq_imp (left right : Tables) {a b : Scalar}
    (h : formatChar left a = formatChar right b) : a = b :=
  RustDebugFormat.formatChar_eq_imp (classifier left a) (classifier right b) h

/-- Every private-use scalar takes the Unicode escape branch, independently
of all four compressed query implementations. -/
theorem formatChar_privateUse (tables : Tables) (value : Scalar)
    (h : isPrivateUse value.val = true) :
    formatChar tables value =
      ['\'', '\\', 'u', '{'] ++ RustDebugRadix.encodeHex value.val ++ ['}', '\''] := by
  have hp := (isPrivateUse_eq_true_iff value.val).mp h
  have hshort : RustDebugChar.shortEscape value.val = none := by
    simp [RustDebugChar.shortEscape,
      show value.val ≠ 0 by omega, show value.val ≠ 9 by omega,
      show value.val ≠ 10 by omega, show value.val ≠ 13 by omega,
      show value.val ≠ 39 by omega, show value.val ≠ 92 by omega]
  have hfast : RustDebugChar.fastPrintable value.val = false := by
    simp only [RustDebugChar.fastPrintable, decide_eq_false_iff_not]
    omega
  have hescape : RustDebugFormat.residualEscape (classifier tables value) = true := by
    simp [RustDebugFormat.residualEscape, classifier, classify, h]
  exact RustDebugFormat.formatChar_unicode (classifier tables value) value hshort hfast hescape

end RegexRel.RustUnicodeProperties
