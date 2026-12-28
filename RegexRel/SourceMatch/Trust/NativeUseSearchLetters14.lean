module

public import RegexRel.SourceMatch.Trust.NativeUseSearchIterator14
public import RegexRel.SourceMatch.Trust.NativeUseCapture14

/-! Move a freshly populated Vec<char> into its iterator. The descriptor
uses the 32-byte slot beginning at the retired predicate local. The first
character is written immediately after that slot. The inherited vector
header checks an eight-byte bound even for a four-byte element, so the
address check below is deliberately conservative. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchLetters14

open MirIntervalBytes14 (Byte Heap readBytes writeBytes encode32)
open NativeDomainOwners14 (State)
open NativeParserStore14 (Arena)
open NativeUseCapture14 (address)
open NativeUseSearchSupply14 (LettersAt)
open NativeUseSearchMemory14 (SameBytes write_split)
open NativeNormalize14 (disjoint)
open NativeUseSearchIterator14 (Space At enter enter_exact)
open MirInterval14 (scalarWord)
open NativeJointGraphHeap14 (alter refresh)
open VecHeader14 (Header)

def pack : List Scalar → List Byte
  | [] => []
  | letter::rest => encode32 (scalarWord letter) ++ pack rest

theorem size (cs : List Scalar) : (pack cs).length = 4*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [pack,encode32,ih]; omega

theorem at_index {bytes : Heap} {base i : Nat} {c : Scalar} {cs : List Scalar}
    (selected : cs[i]? = some c) :
    readBytes (writeBytes bytes base (pack cs)) (base+4*i) 4 = some (encode32 (scalarWord c)) := by
  induction cs generalizing bytes base i with
  | nil => simp at selected
  | cons first rest ih =>
    rw [pack,write_split]
    cases i with
    | zero =>
      have eq : first = c := Option.some.inj selected
      subst c
      let prefixBytes := writeBytes bytes base (encode32 (scalarWord first))
      have kept : SameBytes prefixBytes (writeBytes prefixBytes (base+4) (pack rest)) base 4 := by
        intro p _ hi
        exact MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl hi)
      change readBytes (writeBytes prefixBytes (base+4) (pack rest)) base 4 = _
      rw [kept.read_bytes]
      exact MirIntervalBytes14.read_written _ _ _
    | succ i =>
      have got : rest[i]? = some c := selected
      simpa [encode32,show base+4*(i+1)=base+4+4*i by omega] using
        (ih (base := base+4) (bytes := writeBytes bytes base (encode32 (scalarWord first))) got)

def hdr (base count : Nat) : Header := ⟨count,base+32,count⟩

def tip (base count : Nat) := base+32+4*count

def Fits (base count : Nat) : Prop := base+32+8*count < 2^64 ∧ 8*count < 2^63

instance (base count : Nat) : Decidable (Fits base count) := by unfold Fits; infer_instance

def publish (s : State) (base : Nat) (cs : List Scalar) : State :=
  ⟨writeBytes (VecHeader14.write s.bytes base (hdr base cs.length)) (base+32) (pack cs),s.owners⟩

theorem frame (s : State) (base : Nat) (cs : List Scalar) (p : Nat)
    (outside : p < base ∨ tip base cs.length ≤ p) :
    (publish s base cs).bytes p = s.bytes p := by
  unfold tip at outside
  unfold publish
  dsimp
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (by rw [size]; omega)]
  exact VecHeader14.write_outside _ _ _ _ (by omega)

theorem descriptor {s : State} {base : Nat} {cs : List Scalar}
    (positive : 0 < base) (aligned : base % 8 = 0) (fits : Fits base cs.length) :
    VecHeader14.read (publish s base cs).bytes base = some (hdr base cs.length) ∧
    LettersAt (publish s base cs) base cs ∧ Space base (base+32) cs.length cs.length := by
  obtain ⟨bound,small⟩ := fits
  have legal : (hdr base cs.length).legal := by
    unfold hdr VecHeader14.Header.legal
    dsimp
    omega
  have kept : SameBytes (VecHeader14.write s.bytes base (hdr base cs.length))
      (publish s base cs).bytes base 24 := by
    intro p _ hi
    exact MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl (by omega))
  have read := kept.read_header.trans (VecHeader14.read_write _ _ _ positive aligned (by omega) legal)
  refine ⟨read,⟨_,read,rfl,fun i c sel => at_index sel⟩,?_⟩
  unfold Space disjoint
  omega

def run (a : Arena) (funds : Nat) (cs : List Scalar) : Option (Arena × Nat) := do
  guard (Fits (address a) cs.length)
  guard (4*cs.length ≤ funds)
  let t ← enter (publish a.u (address a) cs) (address a) (address a)
  return (alter a t.bytes (tip (address a) cs.length),funds-4*cs.length)

theorem refused {a : Arena} {funds : Nat} {cs : List Scalar}
    (short : funds < 4*cs.length) : run a funds cs = none := by
  by_cases fits : Fits (address a) cs.length <;> simp [run,guard,fits,Nat.not_le.mpr short]

structure Produced (a b : Arena) (cs : List Scalar) : Prop where
  valid : b.Valid
  iter : At b.u (address a) cs
  kept : b.kept = a.kept
  owners : b.u.owners = a.u.owners
  endAddress : b.limit = tip (address a) cs.length
  outside : ∀ p, p < address a ∨ tip (address a) cs.length ≤ p → b.u.bytes p = a.u.bytes p
  reads : ∀ p ∈ a.kept, b.u.read p = a.u.read p

theorem run_exact {a : Arena} {funds : Nat} {cs : List Scalar} (v : a.Valid)
    (fits : Fits (address a) cs.length) (paid : 4*cs.length ≤ funds) :
    ∃ b, run a funds cs = some (b,funds-4*cs.length) ∧ Produced a b cs := by
  have hi : a.limit ≤ address a := NativeSuffix14.nextIndex_above _
  have pos : 0 < address a := Nat.mul_pos (by decide) (NativeSuffix14.nextIndex_positive _)
  have align : address a % 8 = 0 := Nat.mul_mod_right _ _
  obtain ⟨read,held,space⟩ := descriptor (s := a.u) pos align fits
  obtain ⟨t,ran,iter,owners,bytes⟩ := enter_exact held read space
  have same : t.owners = a.u.owners := owners
  have outside (p : Nat) (out : p < address a ∨ tip (address a) cs.length ≤ p) :
      t.bytes p = a.u.bytes p := by
    exact (bytes p (by unfold tip at out; omega)).trans (frame _ _ _ _ out)
  obtain ⟨valid,reads⟩ := refresh (a := a) (tip := tip (address a) cs.length) (bytes := t.bytes)
    v (by unfold tip; omega) (fun j high => outside j (.inr high))
    (fun p mem r reg j atByte => outside j (.inl (by
      by_contra after
      exact v.fence.outside (q := j) p mem r reg (by omega) atByte)))
  have state : (alter a t.bytes (tip (address a) cs.length)).u = t := by
    change NativeDomainOwners14.State.mk t.bytes a.u.owners = t
    rw [← same]
  refine ⟨_,?_,valid,by rw [state]; exact iter,rfl,rfl,rfl,outside,reads⟩
  simp [run,guard,fits,paid,ran]

end RegexRel.SourceMatch.Trust.NativeUseSearchLetters14
