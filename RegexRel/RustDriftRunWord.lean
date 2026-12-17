module

public import Std
public import Init.Data.UInt.Bitwise

@[expose] public section

/-!
# Packed word-sized driftsort run descriptors

The source stores a logical run length shifted left once and its sorted flag
in the low bit. These definitions use the actual `USize` shifts and bitwise
operators. The length bound excludes the high bit before packing, so neither
the shift nor the optional low bit loses information. Lean supports the 32-bit
and 64-bit native-word models; allocation and non-ZST slice-size bounds are
caller obligations rather than properties of this arithmetic module.
-/

namespace RegexRel.RustDriftRunWord

structure Run where
  raw : USize

/-- Exactly the source `DriftsortRun::new_sorted` expression. -/
def newSorted (length : USize) : Run := ⟨(length <<< 1) ||| 1⟩

/-- Exactly the source `DriftsortRun::new_unsorted` expression. -/
def newUnsorted (length : USize) : Run := ⟨length <<< 1⟩

def len (run : Run) : USize := run.raw >>> 1

def sorted (run : Run) : Bool := (run.raw &&& 1) == 1

/-- Source non-ZST slice lengths leave one available high bit for packing. -/
def Fits (length : USize) : Prop := length.toNat < USize.size / 2

def maxLength : Nat := USize.size / 2 - 1

theorem maxLength_eq : maxLength = 2 ^ (System.Platform.numBits - 1) - 1 := by
  cases System.Platform.numBits_eq <;> simp_all [maxLength, USize.size]

theorem fits_iff_le_maxLength (length : USize) :
    Fits length ↔ length.toNat ≤ maxLength := by
  have hs := USize.le_size
  simp only [Fits, maxLength]
  omega

theorem one_mod_numBits : 1 % System.Platform.numBits = 1 := by
  have h := System.Platform.le_numBits
  exact Nat.mod_eq_of_lt (by omega)

theorem shift_toNat (length : USize) (h : Fits length) :
    (length <<< 1).toNat = 2 * length.toNat := by
  rw [USize.toNat_shiftLeft, USize.toNat_one, one_mod_numBits, Nat.shiftLeft_eq]
  simp only [Nat.pow_one]
  change length.toNat * 2 % USize.size = 2 * length.toNat
  rw [Nat.mod_eq_of_lt (by simp only [Fits] at h; omega)]
  omega

theorem newUnsorted_raw_toNat (length : USize) (h : Fits length) :
    (newUnsorted length).raw.toNat = 2 * length.toNat := shift_toNat length h

theorem newSorted_raw_toNat (length : USize) (h : Fits length) :
    (newSorted length).raw.toNat = 2 * length.toNat + 1 := by
  simp only [newSorted, USize.toNat_or, USize.toNat_one, shift_toNat length h]
  have hor := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) length.toNat
  simpa only [Nat.pow_one] using hor.symm

/-- The packed value is representable without modular truncation. -/
theorem packed_value_lt (length : USize) (h : Fits length) :
    2 * length.toNat + 1 < USize.size := by
  simp only [Fits] at h
  omega

theorem len_toNat (run : Run) : (len run).toNat = run.raw.toNat / 2 := by
  simp only [len, USize.toNat_shiftRight, USize.toNat_one, one_mod_numBits,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem sorted_eq (run : Run) : sorted run = decide (run.raw.toNat % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sorted, beq_iff_eq, decide_eq_true_eq, ← USize.toNat_inj,
    USize.toNat_and, USize.toNat_one, Nat.and_one_is_mod]

@[simp] theorem len_newSorted (length : USize) (h : Fits length) :
    len (newSorted length) = length := by
  apply USize.toNat_inj.mp
  rw [len_toNat, newSorted_raw_toNat length h]
  omega

@[simp] theorem len_newUnsorted (length : USize) (h : Fits length) :
    len (newUnsorted length) = length := by
  apply USize.toNat_inj.mp
  rw [len_toNat, newUnsorted_raw_toNat length h]
  omega

@[simp] theorem sorted_newSorted (length : USize) (h : Fits length) :
    sorted (newSorted length) = true := by
  rw [sorted_eq, newSorted_raw_toNat length h]
  simp

@[simp] theorem sorted_newUnsorted (length : USize) (h : Fits length) :
    sorted (newUnsorted length) = false := by
  rw [sorted_eq, newUnsorted_raw_toNat length h]
  simp

/-- Bridge from the natural length produced by the logical run model. -/
def encode (length : Nat) (isSorted : Bool) : Run :=
  if isSorted then newSorted (USize.ofNat length) else newUnsorted (USize.ofNat length)

theorem ofNat_toNat_of_fit {length : Nat} (h : length < USize.size / 2) :
    (USize.ofNat length).toNat = length := by
  rw [USize.toNat_ofNat']
  change length % USize.size = length
  apply Nat.mod_eq_of_lt
  omega

theorem ofNat_fits {length : Nat} (h : length < USize.size / 2) :
    Fits (USize.ofNat length) := by
  rw [Fits, ofNat_toNat_of_fit h]
  exact h

theorem encode_raw_toNat (length : Nat) (isSorted : Bool)
    (h : length < USize.size / 2) :
    (encode length isSorted).raw.toNat = 2 * length + if isSorted then 1 else 0 := by
  cases isSorted <;>
    simp [encode, newSorted_raw_toNat _ (ofNat_fits h),
      newUnsorted_raw_toNat _ (ofNat_fits h), ofNat_toNat_of_fit h]

theorem encode_len_toNat (length : Nat) (isSorted : Bool)
    (h : length < USize.size / 2) :
    (len (encode length isSorted)).toNat = length := by
  cases isSorted <;> simp [encode, ofNat_fits h, ofNat_toNat_of_fit h]

theorem encode_sorted (length : Nat) (isSorted : Bool)
    (h : length < USize.size / 2) : sorted (encode length isSorted) = isSorted := by
  cases isSorted <;> simp [encode, ofNat_fits h]

theorem encode_injective {left right : Nat} {leftSorted rightSorted : Bool}
    (hl : left < USize.size / 2) (hr : right < USize.size / 2)
    (he : encode left leftSorted = encode right rightSorted) :
    left = right ∧ leftSorted = rightSorted := by
  constructor
  · have hh := congrArg (fun run => (len run).toNat) he
    simpa only [encode_len_toNat left leftSorted hl,
      encode_len_toNat right rightSorted hr] using hh
  · have hh := congrArg sorted he
    simpa only [encode_sorted left leftSorted hl,
      encode_sorted right rightSorted hr] using hh

end RegexRel.RustDriftRunWord
