module

public import RegexRel.RustDebugRadix
public import Init.Data.UInt.Lemmas
public import Init.Data.UInt.Bitwise
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000

/-!
# Rust's unsigned decimal formatting arithmetic

This models the ordinary, non-`optimize_for_size` unsigned `_fmt_inner` in the
installed Rust 1.99.1 `core/fmt/num.rs`.  The source writes four digits backwards
while the remainder exceeds 999, then an optional digit pair, then an optional
last digit.  `loop` records the initialized suffix in forward output order.

The literal digit-pair table, division/remainder arithmetic, last-digit mask,
zero case and output are proved here.  Buffer pointers, `MaybeUninit`, compiler
lowering, allocation and formatter padding remain separate source boundaries.
-/

namespace RegexRel.RustDebugDecimal

open RustDebugRadix

/-- Rust's complete `DECIMAL_PAIRS` byte table, represented as ASCII characters. -/
def decimalPairs : List Char :=
[
  '0', '0', '0', '1', '0', '2', '0', '3', '0', '4', '0', '5', '0', '6', '0', '7', '0', '8', '0', '9',
  '1', '0', '1', '1', '1', '2', '1', '3', '1', '4', '1', '5', '1', '6', '1', '7', '1', '8', '1', '9',
  '2', '0', '2', '1', '2', '2', '2', '3', '2', '4', '2', '5', '2', '6', '2', '7', '2', '8', '2', '9',
  '3', '0', '3', '1', '3', '2', '3', '3', '3', '4', '3', '5', '3', '6', '3', '7', '3', '8', '3', '9',
  '4', '0', '4', '1', '4', '2', '4', '3', '4', '4', '4', '5', '4', '6', '4', '7', '4', '8', '4', '9',
  '5', '0', '5', '1', '5', '2', '5', '3', '5', '4', '5', '5', '5', '6', '5', '7', '5', '8', '5', '9',
  '6', '0', '6', '1', '6', '2', '6', '3', '6', '4', '6', '5', '6', '6', '6', '7', '6', '8', '6', '9',
  '7', '0', '7', '1', '7', '2', '7', '3', '7', '4', '7', '5', '7', '6', '7', '7', '7', '8', '7', '9',
  '8', '0', '8', '1', '8', '2', '8', '3', '8', '4', '8', '5', '8', '6', '8', '7', '8', '8', '8', '9',
  '9', '0', '9', '1', '9', '2', '9', '3', '9', '4', '9', '5', '9', '6', '9', '7', '9', '8', '9', '9'
  ]

theorem decimalPairs_length : decimalPairs.length = 200 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem decimalPairs_certificate :
    ∀ value : Fin 100,
      decimalPairs.getD (2 * value.val) '?' = Nat.digitChar (value.val / 10) ∧
      decimalPairs.getD (2 * value.val + 1) '?' = Nat.digitChar (value.val % 10) := by
  decide

theorem decimalPairs_lookup {value : Nat} (h : value < 100) :
    decimalPairs.getD (2 * value) '?' = Nat.digitChar (value / 10) ∧
    decimalPairs.getD (2 * value + 1) '?' = Nat.digitChar (value % 10) :=
  decimalPairs_certificate ⟨value, h⟩

theorem decimalPairs_indices {value : Nat} (h : value < 100) :
    2 * value < decimalPairs.length ∧ 2 * value + 1 < decimalPairs.length := by
  rw [decimalPairs_length]
  omega

def pair (value : Nat) : List Char :=
  [decimalPairs.getD (2 * value) '?', decimalPairs.getD (2 * value + 1) '?']

theorem pair_eq_digits {value : Nat} (h : value < 100) :
    pair value = [Nat.digitChar (value / 10), Nat.digitChar (value % 10)] := by
  simp only [pair, (decimalPairs_lookup h).1, (decimalPairs_lookup h).2]

@[simp] theorem pair_length (value : Nat) : (pair value).length = 2 := rfl

def quad (value : Nat) : List Char := pair (value / 100) ++ pair (value % 100)

@[simp] theorem quad_length (value : Nat) : (quad value).length = 4 := by
  simp [quad]

theorem quad_eq_digits {value : Nat} (h : value < 10000) :
    quad value = [Nat.digitChar (value / 1000),
      Nat.digitChar (value / 100 % 10), Nat.digitChar (value / 10 % 10),
      Nat.digitChar (value % 10)] := by
  rw [quad, pair_eq_digits (by omega : value / 100 < 100),
    pair_eq_digits (Nat.mod_lt value (by decide : 0 < 100))]
  have h₁ : value / 100 / 10 = value / 1000 := by omega
  have h₂ : value % 100 / 10 = value / 10 % 10 := by omega
  have h₃ : value % 100 % 10 = value % 10 := by omega
  simp [h₁, h₂, h₃]

/-- The source's last digit is the second character of pair `remain & 15`. -/
def finalDigit (remain : Nat) : Char :=
  decimalPairs.getD (2 * (remain &&& 15) + 1) '?'

theorem finalDigit_eq_digitChar {remain : Nat} (h : remain < 10) :
    finalDigit remain = Nat.digitChar remain := by
  have hm : remain &&& 15 = remain := by
    simpa using Nat.and_two_pow_sub_one_of_lt_two_pow (n := 4) (by omega : remain < 2 ^ 4)
  rw [finalDigit, hm, (decimalPairs_lookup (by omega : remain < 100)).2,
    Nat.mod_eq_of_lt h]

/-- The pair and final digit after the four-digit loop has stopped. -/
def finish (forceZero : Bool) (remain : Nat) : List Char :=
  let rest := if 9 < remain then remain / 100 else remain
  let digits := if 9 < remain then pair (remain % 100) else []
  (if rest ≠ 0 ∨ forceZero = true then [finalDigit rest] else []) ++ digits

/-- Zero contributes no leading digit to an already initialized suffix. -/
def significant (value : Nat) : List Char :=
  if value = 0 then [] else encodeDecimal value

theorem finish_false_eq_significant {remain : Nat} (h : remain < 1000) :
    finish false remain = significant remain := by
  by_cases hzero : remain = 0
  · subst remain
    decide
  by_cases hsmall : remain < 10
  · simp [finish, significant, hzero, show ¬ 9 < remain by omega,
      finalDigit_eq_digitChar hsmall, encodeDecimal, Nat.toDigits_of_lt_base hsmall]
  by_cases hpair : remain < 100
  · have hdiv : remain / 100 = 0 := by omega
    have hlast : remain / 10 < 10 := by omega
    rw [finish, ite_eq_left (by omega : 9 < remain), ite_eq_left (by omega : 9 < remain)]
    simp only [hdiv, ne_eq, not_true_eq_false, Bool.false_eq_true, or_self, ite_false,
      List.nil_append, Nat.mod_eq_of_lt hpair]
    rw [pair_eq_digits hpair, significant, ite_eq_right hzero, encodeDecimal,
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ remain),
      Nat.toDigits_of_lt_base hlast]
    rfl
  · have hrest : remain / 100 < 10 := by omega
    have hrestnz : remain / 100 ≠ 0 := by omega
    have h₁ : remain / 10 / 10 = remain / 100 := by omega
    have h₂ : remain % 100 / 10 = remain / 10 % 10 := by omega
    have h₃ : remain % 100 % 10 = remain % 10 := by omega
    simp only [finish, ite_eq_left (by omega : 9 < remain), hrestnz, ne_eq,
      not_false_eq_true, true_or, ite_true]
    rw [finalDigit_eq_digitChar hrest,
      pair_eq_digits (Nat.mod_lt remain (by decide : 0 < 100)),
      significant, ite_eq_right hzero, encodeDecimal,
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ remain),
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ remain / 10)]
    rw [h₁, Nat.toDigits_of_lt_base hrest]
    simp [h₂, h₃]

theorem finish_zero : finish true 0 = ['0'] := by decide

/-- Exactly the decimal decomposition required by the source's `> 999` loop. -/
theorem encodeDecimal_quad {value : Nat} (h : 999 < value) :
    encodeDecimal value = significant (value / 10000) ++ quad (value % 10000) := by
  rw [quad_eq_digits (Nat.mod_lt value (by decide : 0 < 10000))]
  have h₁ : value / 10 / 10 = value / 100 := by omega
  have h₂ : value / 100 / 10 = value / 1000 := by omega
  have h₃ : value / 1000 / 10 = value / 10000 := by omega
  by_cases hsmall : value < 10000
  · have hdiv : value / 10000 = 0 := by omega
    simp only [hdiv, significant, Nat.mod_eq_of_lt hsmall]
    rw [encodeDecimal,
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value),
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value / 10),
      h₁, Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value / 100),
      h₂, Nat.toDigits_of_lt_base (by omega : value / 1000 < 10)]
    rfl
  · have hnz : value / 10000 ≠ 0 := by omega
    rw [significant, ite_eq_right hnz, encodeDecimal, encodeDecimal,
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value),
      Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value / 10),
      h₁, Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value / 100),
      h₂, Nat.toDigits_of_base_le (by decide) (by omega : 10 ≤ value / 1000), h₃]
    have hd₃ : value % 10000 / 1000 = value / 1000 % 10 := by omega
    have hd₂ : value % 10000 / 100 % 10 = value / 100 % 10 := by omega
    have hd₁ : value % 10000 / 10 % 10 = value / 10 % 10 := by omega
    have hd₀ : value % 10000 % 10 = value % 10 := by omega
    simp [hd₃, hd₂, hd₁, hd₀, List.append_assoc]

/-- Pure initialized-suffix state of Rust's backwards decimal buffer writer. -/
def loop (forceZero : Bool) (remain : Nat) (suffix : List Char) : List Char :=
  if 999 < remain then
    loop forceZero (remain / 10000) (quad (remain % 10000) ++ suffix)
  else finish forceZero remain ++ suffix
termination_by remain
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem loop_false_eq (remain : Nat) (suffix : List Char) :
    loop false remain suffix = significant remain ++ suffix := by
  induction remain using Nat.strong_induction_on generalizing suffix with
  | ind remain ih =>
      rw [loop]
      split
      next hlarge =>
        rw [ih (remain / 10000) (Nat.div_lt_self (by omega) (by decide)),
          ← List.append_assoc, ← encodeDecimal_quad hlarge,
          significant, ite_eq_right (by omega : remain ≠ 0)]
      next hsmall => rw [finish_false_eq_significant (by omega)]

/-- Source arithmetic for unsigned numbers whose type has more than one byte. -/
def format (value : Nat) : List Char := loop (value == 0) value []

theorem format_eq_encodeDecimal (value : Nat) : format value = encodeDecimal value := by
  by_cases hzero : value = 0
  · subst value
    simp [format, loop, finish_zero, encodeDecimal, Nat.toDigits_zero]
  · rw [format, beq_eq_false_iff_ne.mpr hzero, loop_false_eq]
    simp [significant, hzero]

theorem format_ne_nil (value : Nat) : format value ≠ [] := by
  rw [format_eq_encodeDecimal]
  exact encodeDecimal_ne_nil value

theorem format_length_le {value digits : Nat} (hpositive : 0 < digits)
    (hbound : value < 10 ^ digits) : (format value).length ≤ digits := by
  rw [format_eq_encodeDecimal]
  exact (Nat.length_toDigits_le_iff (by decide) hpositive).2 hbound

theorem format_length_pos (value : Nat) : 0 < (format value).length := by
  rw [format_eq_encodeDecimal]
  exact Nat.length_toDigits_pos

/-- A pending four-character write fits whenever the complete output fits. -/
theorem loop_quad_capacity {remain capacity : Nat} {suffix : List Char}
    (hlarge : 999 < remain) (hfits : (loop false remain suffix).length ≤ capacity) :
    4 ≤ capacity - suffix.length := by
  rw [loop_false_eq, significant, ite_eq_right (by omega : remain ≠ 0),
    encodeDecimal_quad hlarge] at hfits
  simp only [List.length_append, quad_length] at hfits
  omega

/-- The optional two-character write has the corresponding cursor bound. -/
theorem finish_pair_capacity {remain capacity : Nat} {suffix : List Char}
    (hpair : 9 < remain) (hfits : (finish false remain ++ suffix).length ≤ capacity) :
    2 ≤ capacity - suffix.length := by
  simp only [finish, ite_eq_left hpair, List.length_append, pair_length] at hfits
  omega

/-- Bounds for each element of a pending backwards write of known length. -/
theorem write_window {capacity suffixLength count index : Nat}
    (hfits : count + suffixLength ≤ capacity) (hindex : index < count) :
    capacity - suffixLength - count + index < capacity ∧
    capacity - suffixLength - count + count = capacity - suffixLength := by
  omega


/-- Native UInt32 division and remainder used for the source's digit-pair indices. -/
def quadUInt32 (value : UInt32) : List Char :=
  pair (value / 100).toNat ++ pair (value % 100).toNat

theorem quadUInt32_eq (value : UInt32) : quadUInt32 value = quad value.toNat := by
  simp [quadUInt32, quad]

/-- The source tail, retaining native UInt32 comparison, division and bit mask. -/
def finishUInt32 (forceZero : Bool) (remain : UInt32) : List Char :=
  let rest := if (9 : UInt32) < remain then remain / 100 else remain
  let digits := if (9 : UInt32) < remain then pair (remain % 100).toNat else []
  (if rest ≠ 0 ∨ forceZero = true then
    [decimalPairs.getD (2 * (rest &&& 15).toNat + 1) '?'] else []) ++ digits

theorem finishUInt32_eq (forceZero : Bool) (remain : UInt32) :
    finishUInt32 forceZero remain = finish forceZero remain.toNat := by
  by_cases h : 9 < remain.toNat
  · have hw : (9 : UInt32) < remain := by simpa [UInt32.lt_iff_toNat_lt] using h
    simp [finishUInt32, finish, finalDigit, h, hw, ← UInt32.toNat_inj]
  · have hw : ¬ (9 : UInt32) < remain := by simpa [UInt32.lt_iff_toNat_lt] using h
    simp [finishUInt32, finish, finalDigit, h, hw, ← UInt32.toNat_inj]

/-- Native UInt32 arithmetic; the list records the backwards buffer's initialized suffix. -/
def loopUInt32 (forceZero : Bool) (remain : UInt32) (suffix : List Char) : List Char :=
  if (999 : UInt32) < remain then
    loopUInt32 forceZero (remain / 10000) (quadUInt32 (remain % 10000) ++ suffix)
  else finishUInt32 forceZero remain ++ suffix
termination_by remain.toNat
decreasing_by
  have hpositive : 0 < remain.toNat := by
    have hlarge : 999 < remain.toNat := by
      simpa [UInt32.lt_iff_toNat_lt] using ‹(999 : UInt32) < remain›
    omega
  simpa using Nat.div_lt_self hpositive (by decide : 1 < 10000)

theorem loopUInt32_eq (forceZero : Bool) (remain : UInt32) (suffix : List Char) :
    loopUInt32 forceZero remain suffix = loop forceZero remain.toNat suffix := by
  induction hmeasure : remain.toNat using Nat.strong_induction_on generalizing remain suffix with
  | ind measure ih =>
      subst measure
      rw [loopUInt32, loop]
      by_cases hlarge : 999 < remain.toNat
      · have hword : (999 : UInt32) < remain := by
          simpa [UInt32.lt_iff_toNat_lt] using hlarge
        rw [ite_eq_left hword, ite_eq_left hlarge]
        rw [ih (remain / 10000).toNat (by
          simp only [UInt32.toNat_div]
          simp only [show (10000 : UInt32).toNat = 10000 by decide]
          exact Nat.div_lt_self (by omega) (by decide))
          (remain / 10000) _ rfl]
        simp [quadUInt32_eq]
      · have hword : ¬ (999 : UInt32) < remain := by
          simpa [UInt32.lt_iff_toNat_lt] using hlarge
        simp [hword, hlarge, finishUInt32_eq]

def formatUInt32 (value : UInt32) : List Char :=
  loopUInt32 (value.toNat == 0) value []

theorem formatUInt32_eq_format (value : UInt32) :
    formatUInt32 value = format value.toNat := by
  simp [formatUInt32, format, loopUInt32_eq]

theorem formatUInt32_eq_encodeDecimal (value : UInt32) :
    formatUInt32 value = encodeDecimal value.toNat := by
  rw [formatUInt32_eq_format, format_eq_encodeDecimal]


/-- Native UInt64 division and remainder used for the source's digit-pair indices. -/
def quadUInt64 (value : UInt64) : List Char :=
  pair (value / 100).toNat ++ pair (value % 100).toNat

theorem quadUInt64_eq (value : UInt64) : quadUInt64 value = quad value.toNat := by
  simp [quadUInt64, quad]

/-- The source tail, retaining native UInt64 comparison, division and bit mask. -/
def finishUInt64 (forceZero : Bool) (remain : UInt64) : List Char :=
  let rest := if (9 : UInt64) < remain then remain / 100 else remain
  let digits := if (9 : UInt64) < remain then pair (remain % 100).toNat else []
  (if rest ≠ 0 ∨ forceZero = true then
    [decimalPairs.getD (2 * (rest &&& 15).toNat + 1) '?'] else []) ++ digits

theorem finishUInt64_eq (forceZero : Bool) (remain : UInt64) :
    finishUInt64 forceZero remain = finish forceZero remain.toNat := by
  by_cases h : 9 < remain.toNat
  · have hw : (9 : UInt64) < remain := by simpa [UInt64.lt_iff_toNat_lt] using h
    simp [finishUInt64, finish, finalDigit, h, hw, ← UInt64.toNat_inj]
  · have hw : ¬ (9 : UInt64) < remain := by simpa [UInt64.lt_iff_toNat_lt] using h
    simp [finishUInt64, finish, finalDigit, h, hw, ← UInt64.toNat_inj]

/-- Native UInt64 arithmetic; the list records the backwards buffer's initialized suffix. -/
def loopUInt64 (forceZero : Bool) (remain : UInt64) (suffix : List Char) : List Char :=
  if (999 : UInt64) < remain then
    loopUInt64 forceZero (remain / 10000) (quadUInt64 (remain % 10000) ++ suffix)
  else finishUInt64 forceZero remain ++ suffix
termination_by remain.toNat
decreasing_by
  have hpositive : 0 < remain.toNat := by
    have hlarge : 999 < remain.toNat := by
      simpa [UInt64.lt_iff_toNat_lt] using ‹(999 : UInt64) < remain›
    omega
  simpa using Nat.div_lt_self hpositive (by decide : 1 < 10000)

theorem loopUInt64_eq (forceZero : Bool) (remain : UInt64) (suffix : List Char) :
    loopUInt64 forceZero remain suffix = loop forceZero remain.toNat suffix := by
  induction hmeasure : remain.toNat using Nat.strong_induction_on generalizing remain suffix with
  | ind measure ih =>
      subst measure
      rw [loopUInt64, loop]
      by_cases hlarge : 999 < remain.toNat
      · have hword : (999 : UInt64) < remain := by
          simpa [UInt64.lt_iff_toNat_lt] using hlarge
        rw [ite_eq_left hword, ite_eq_left hlarge]
        rw [ih (remain / 10000).toNat (by
          simp only [UInt64.toNat_div]
          simp only [show (10000 : UInt64).toNat = 10000 by decide]
          exact Nat.div_lt_self (by omega) (by decide))
          (remain / 10000) _ rfl]
        simp [quadUInt64_eq]
      · have hword : ¬ (999 : UInt64) < remain := by
          simpa [UInt64.lt_iff_toNat_lt] using hlarge
        simp [hword, hlarge, finishUInt64_eq]

def formatUInt64 (value : UInt64) : List Char :=
  loopUInt64 (value.toNat == 0) value []

theorem formatUInt64_eq_format (value : UInt64) :
    formatUInt64 value = format value.toNat := by
  simp [formatUInt64, format, loopUInt64_eq]

theorem formatUInt64_eq_encodeDecimal (value : UInt64) :
    formatUInt64 value = encodeDecimal value.toNat := by
  rw [formatUInt64_eq_format, format_eq_encodeDecimal]


/-- Native USize division and remainder used for the source's digit-pair indices. -/
def quadUSize (value : USize) : List Char :=
  pair (value / 100).toNat ++ pair (value % 100).toNat

theorem quadUSize_eq (value : USize) : quadUSize value = quad value.toNat := by
  simp [quadUSize, quad]

/-- The source tail, retaining native USize comparison, division and bit mask. -/
def finishUSize (forceZero : Bool) (remain : USize) : List Char :=
  let rest := if (9 : USize) < remain then remain / 100 else remain
  let digits := if (9 : USize) < remain then pair (remain % 100).toNat else []
  (if rest ≠ 0 ∨ forceZero = true then
    [decimalPairs.getD (2 * (rest &&& 15).toNat + 1) '?'] else []) ++ digits

theorem finishUSize_eq (forceZero : Bool) (remain : USize) :
    finishUSize forceZero remain = finish forceZero remain.toNat := by
  by_cases h : 9 < remain.toNat
  · have hw : (9 : USize) < remain := by simpa [USize.lt_iff_toNat_lt] using h
    simp [finishUSize, finish, finalDigit, h, hw, ← USize.toNat_inj]
  · have hw : ¬ (9 : USize) < remain := by simpa [USize.lt_iff_toNat_lt] using h
    simp [finishUSize, finish, finalDigit, h, hw, ← USize.toNat_inj]

/-- Native USize arithmetic; the list records the backwards buffer's initialized suffix. -/
def loopUSize (forceZero : Bool) (remain : USize) (suffix : List Char) : List Char :=
  if (999 : USize) < remain then
    loopUSize forceZero (remain / 10000) (quadUSize (remain % 10000) ++ suffix)
  else finishUSize forceZero remain ++ suffix
termination_by remain.toNat
decreasing_by
  have hpositive : 0 < remain.toNat := by
    have hlarge : 999 < remain.toNat := by
      simpa [USize.lt_iff_toNat_lt] using ‹(999 : USize) < remain›
    omega
  simpa using Nat.div_lt_self hpositive (by decide : 1 < 10000)

theorem loopUSize_eq (forceZero : Bool) (remain : USize) (suffix : List Char) :
    loopUSize forceZero remain suffix = loop forceZero remain.toNat suffix := by
  induction hmeasure : remain.toNat using Nat.strong_induction_on generalizing remain suffix with
  | ind measure ih =>
      subst measure
      rw [loopUSize, loop]
      by_cases hlarge : 999 < remain.toNat
      · have hword : (999 : USize) < remain := by
          simpa [USize.lt_iff_toNat_lt] using hlarge
        rw [ite_eq_left hword, ite_eq_left hlarge]
        rw [ih (remain / 10000).toNat (by
          simp only [USize.toNat_div]
          simp only [show (10000 : USize).toNat = 10000 from
            USize.toNat_ofNat_of_lt_32 (by decide)]
          exact Nat.div_lt_self (by omega) (by decide))
          (remain / 10000) _ rfl]
        simp [quadUSize_eq]
      · have hword : ¬ (999 : USize) < remain := by
          simpa [USize.lt_iff_toNat_lt] using hlarge
        simp [hword, hlarge, finishUSize_eq]

def formatUSize (value : USize) : List Char :=
  loopUSize (value.toNat == 0) value []

theorem formatUSize_eq_format (value : USize) :
    formatUSize value = format value.toNat := by
  simp [formatUSize, format, loopUSize_eq]

theorem formatUSize_eq_encodeDecimal (value : USize) :
    formatUSize value = encodeDecimal value.toNat := by
  rw [formatUSize_eq_format, format_eq_encodeDecimal]


theorem formatUInt32_length_le (value : UInt32) : (formatUInt32 value).length ≤ 10 := by
  rw [formatUInt32_eq_format]
  apply format_length_le (by decide)
  have h := value.toNat_lt
  omega

theorem formatUInt64_length_le (value : UInt64) : (formatUInt64 value).length ≤ 20 := by
  rw [formatUInt64_eq_format]
  apply format_length_le (by decide)
  have h := value.toNat_lt
  omega

theorem formatUSize_length_le (value : USize) : (formatUSize value).length ≤ 20 := by
  rw [formatUSize_eq_format]
  apply format_length_le (by decide)
  have h := value.toNat_lt
  omega

/-- Exact adapter for a natural number representable in Rust's `u32`. -/
theorem formatUInt32_ofNat {value : Nat} (h : value < UInt32.size) :
    formatUInt32 (UInt32.ofNat value) = encodeDecimal value := by
  rw [formatUInt32_eq_encodeDecimal, UInt32.toNat_ofNat_of_lt' h]

/-- Exact adapter for a natural number representable in Rust's `u64`. -/
theorem formatUInt64_ofNat {value : Nat} (h : value < UInt64.size) :
    formatUInt64 (UInt64.ofNat value) = encodeDecimal value := by
  rw [formatUInt64_eq_encodeDecimal, UInt64.toNat_ofNat_of_lt' h]

/-- Exact adapter for a natural number representable in Rust's `usize`. -/
theorem formatUSize_ofNat {value : Nat} (h : value < USize.size) :
    formatUSize (USize.ofNat value) = encodeDecimal value := by
  rw [formatUSize_eq_encodeDecimal, USize.toNat_ofNat_of_lt' h]

/-- Source pair indices fit the native `usize` arithmetic without wrapping. -/
theorem pair_index_USize {value : Nat} (h : value < 100) :
    (USize.ofNat value * 2).toNat = 2 * value ∧
    (USize.ofNat value * 2 + 1).toNat = 2 * value + 1 := by
  have hvalue : (USize.ofNat value).toNat = value :=
    USize.toNat_ofNat_of_lt_32 (by omega)
  have htwo : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt_32 (by decide)
  have hone : (1 : USize).toNat = 1 := USize.toNat_ofNat_of_lt_32 (by decide)
  have hsize := USize.le_size
  have hdouble : (USize.ofNat value * 2).toNat = 2 * value := by
    simp only [USize.toNat_mul, hvalue, htwo]
    change (value * 2) % USize.size = 2 * value
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨hdouble, ?_⟩
  simp only [USize.toNat_add, hdouble, hone]
  change (2 * value + 1) % USize.size = 2 * value + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem pair_cast_UInt32 (value : UInt32) : value.toUSize.toNat = value.toNat := by
  simp

theorem pair_cast_UInt64 {value : UInt64} (h : value.toNat < 100) :
    value.toUSize.toNat = value.toNat := by
  have hsize := USize.le_size
  simp only [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (by change value.toNat < USize.size; omega)

/-- Mathematical cursor capacity; this does not assert a pointer or heap semantics. -/
theorem suffix_cursor {value capacity : Nat} (h : value < 10 ^ capacity)
    (hcap : 0 < capacity) :
    capacity - (format value).length + (format value).length = capacity := by
  have hlen := format_length_le hcap h
  omega

end RegexRel.RustDebugDecimal
