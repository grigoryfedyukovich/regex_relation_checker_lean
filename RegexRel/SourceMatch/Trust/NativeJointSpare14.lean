module

public import RegexRel.SourceMatch.Trust.NativeJointStart14

/-! Retain enough of the arithmetic margin to place the first transition
after the parts reservation and the temporary clone. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeJointSpare14

open NativeJointStart14 (Fits extent)
open NativeReceiverInit14 (limit)
open RegexSourceLanguage (Policy)

theorem class_space {p : Policy} {input : String} (h : Fits p input) :
    NativeClassReserve14.quick (limit input) (input.toList.length+1) + 1024 < 2^63 := by
  have n : input.toList.length + 1 ≤ 16379 := Nat.succ_le_succ h.length
  have sz := extent h
  have mul := Nat.mul_le_mul_right (2^32) n
  have blocks := Nat.mul_le_mul n (show
      192+16*2^32+8*(0+(input.toList.length+1)*2^32) ≤ 192+16*2^32+8*(0+16379*2^32) by omega)
  unfold NativeClassReserve14.quick NativeClassBound14.extent
  omega

theorem dot_space {p : Policy} {input : String} (h : Fits p input) :
    NativeAtomDot14.frontier (limit input) p.alphabet p.dotMatchesNewline + 1024 < 2^63 := by
  have sz := extent h
  have capacity : NativeDotDomain14.capacity p.alphabet ≤ 2 := by cases p.alphabet <;> decide
  have upper : NativeDotPlan14.upper p.alphabet ≤ 4 := by cases p.alphabet <;> decide
  unfold NativeAtomDot14.frontier
  split <;> simp only [NativeDotCaller14.bound,NativeGrowSuffix14.mark,NativeDotCaller14.dest,
    NativeDotCaller14.single,NativeDotDomain14.mark,NativeDotDomain14.destIndex,
    NativeSuffix14.endAddress,NativeSuffix14.data,NativeSuffix14.header,NativeSuffix14.nextIndex] <;> omega

end RegexRel.SourceMatch.Trust.NativeJointSpare14
