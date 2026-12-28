module

public import RegexRel.SourceMatch.Trust.NativeRootEntry14
public import RegexRel.SourceMatch.Trust.NativeConcatClassTrace14
public import RegexRel.SourceMatch.Trust.NativeConcatPay14

/-! Construct the private vector arena and the first concatenation call
from the parser entry. Identities 0, 1 and 2 belong to the receiver and
the two saved parser containers. No set vector is assumed at entry. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRootArena14

open NativeRootEntry14 (expected concatBase Room)
open NativeParserStore14 (Arena)
open NativeClassReserve14 (quick)
open NativeAtomDot14 (frontier)
open NativeConcatClass14 (First)
open RegexSourceLanguage (Policy)
open RustParserStream (Entry peek)
open NativeFrame14 (setCell)

def initial : Arena :=
  ⟨⟨NativeSuffix14.blank,⟨3,fun _ => none⟩⟩,[],64⟩

theorem valid : initial.Valid := by
  refine ⟨⟨?_,by simp [initial],by simp [initial]⟩,⟨?_,?_,?_⟩,⟨by simp [initial],?_⟩⟩
  · simp [initial,NativeRegistry14.Valid,NativeLoan14.IdsValid,NativeLoan14.identityAt]
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · simp [initial]
  · simp [initial,NativeCensusRegistry14.current]

theorem dot_room (p : Policy) :
    frontier initial.limit p.alphabet p.dotMatchesNewline < 2^63 := by
  cases p.alphabet <;> cases p.dotMatchesNewline <;> decide

theorem class_bound (n : Nat) :
    quick initial.limit (n+1) < 2^63 ↔ n ≤ 16378 := by
  have mono (i j : Nat) (le : i ≤ j) : quick initial.limit i ≤ quick initial.limit j := by
    unfold quick NativeClassBound14.extent
    have mul := Nat.mul_le_mul_right (2^32) le
    have left := Nat.mul_le_mul le (show
        192+16*2^32+8*(0+i*2^32) ≤ 192+16*2^32+8*(0+j*2^32) by omega)
    omega
  constructor
  · intro fits
    by_contra large
    have too := mono 16380 (n+1) (by omega)
    have bad : 2^63 ≤ quick initial.limit 16380 := by decide
    omega
  · intro bound
    exact (mono (n+1) 16379 (by omega)).trans_lt (by decide)

theorem bytes (input : String) : input.utf8ByteSize ≤ 4 * input.toList.length := by
  have count (cs : List Char) : cs.utf8Encode.size ≤ 4 * cs.length := by
    induction cs with
    | nil => decide
    | cons c rest ih =>
      rw [List.length_cons,List.utf8Encode_cons,ByteArray.size_append]
      have sz : [c].utf8Encode.size = c.utf8Size := by
        simp [List.utf8Encode_singleton,ByteArray.size]
      have h := c.utf8Size_le_four
      omega
  have enc : input.toList.utf8Encode = input.toByteArray :=
    congrArg String.toByteArray (String.ofList_toList (s := input))
  simpa only [enc,String.size_toByteArray] using count input.toList

theorem first {base cap : Nat} (room : Room base cap) (p : Policy)
    {input : String} {e : Entry} (atStart : peek input 0 = some e)
    (arm : e.character = '.' ∨ e.character = '[') :
    First (concatBase base) cap (expected base p input).concat := by
  have called : (expected base p input).concat.block = 9 := by
    rw [NativeRootEntry14.branch,atStart]
    rcases arm with h|h <;> simp [h]
  refine ⟨room,NativeRootEntry14.repeat_fresh _ _,(NativeRootEntry14.repeat_entry room _ _ called).1,
    called,rfl,?_⟩
  simp only [expected,atStart]
  rcases arm with h|h <;> simp [NativeConcatFrame14.saved,NativeConcatFrame14.put,setCell,h]

end RegexRel.SourceMatch.Trust.NativeRootArena14
