module

public import RegexRel.SourceMatch.Trust.NativeCoexistFrameCore14
public import RegexRel.SourceMatch.Trust.NativeRangeSuffix14

/-! The actual range constructor and its sort use two vector suffix
reservations. The receiver prefix persists through both operations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistRange14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_allocated lower_freed)
open NativeNormalize14 (registered view)
open NativeDomainOwners14 (State Storage)
open NativeSuffix14 (header data endAddress)

theorem reserved {limit} {s : State} {t : Storage} {p after} (lower : Lower limit s.owners)
    (head : limit ≤ t.header) (payload : 0 < t.capacity → limit ≤ t.data)
    (ran : NativeDomainOwners14.reserve s t = some (p,after)) :
    Lower limit after.owners := by
  unfold NativeDomainOwners14.reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure,Bind.bind] at ran
    obtain ⟨⟨_,_⟩,allocated,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact lower_allocated lower head payload allocated

theorem sorted {limit bytes m src dst out after} (lower : Lower limit m)
    (ran : NativeSortLoop14.run bytes m src dst = some (out,after)) :
    Keeps limit bytes out ∧ Lower limit after := by
  obtain ⟨a,b,sr,dr,_,_,source,destination,sourcePayload,destPayload,_,_,_,_,_,freed,_⟩ :=
    NativeSortLoop14.run_spec ran
  have srcReg : registered m src = some sr := by simp [registered,source,sourcePayload]
  have dstReg : registered m dst = some dr := by simp [registered,destination,destPayload]
  exact ⟨fun q before => (NativeSortLoop14.byte_effects ran srcReg dstReg).2 q
    (lower.outside srcReg before) (lower.outside dstReg before),lower_freed lower freed⟩

private theorem range_input {limit bytes} {src : NativeLoan14.Place} {address : MirBox14.Usize} {lo hi : Scalar} {array}
    (head : limit ≤ src.address) (payload : limit ≤ address.val) (ordered : lo.val ≤ hi.val)
    (ran : NativeConstruct14.rangeInput NativeRangeOwner14.capacity NativeRangeOwner14.caller
      NativeRangeOwner14.callee (NativeRangeOwner14.entry lo hi) bytes (src.id-1)
      address (view src) = some array) :
    Keeps limit bytes array := by
  have alloc : IntervalPack14.AllocationReady bytes (src.id-1) address := by
    by_contra failed
    have refused := IntervalPack14.range_pack_refused (NativeRangeOwner14.entry_ready lo hi) ordered failed
    simp [NativeConstruct14.rangeInput,refused] at ran
  rw [NativeConstruct14.rangeInput, IntervalPack14.range_exact (NativeRangeOwner14.entry_ready lo hi) alloc,
    ite_eq_left ordered] at ran
  change NativeConstruct14.finishHeader bytes _ _ (view src) = some array at ran
  unfold NativeConstruct14.finishHeader at ran
  split at ran
  · cases ran
    intro j before
    exact (VecHeader14.write_outside _ (view src).header _ j
      (.inl (before.trans_le head))).trans
      (MirIntervalBytes14.write_noninterference _ _ j _ (.inl (before.trans_le payload)))
  · contradiction

theorem interval {limit} {s : State} {index kept lo hi after dst}
    (lower : Lower limit s.owners) (starts : limit ≤ header index)
    (ran : NativeRangeOwner14.run s (NativeRangeSuffix14.layout index) kept lo hi = some (.returned after dst)) :
    Keeps limit s.bytes after.bytes ∧ Lower limit after.owners := by
  obtain ⟨src,one,two,address,array,scratch,destination,width,packed,sort⟩ :=
    NativeRangeOwner14.pipeline ran
  have scratchAbove : limit ≤ data index := starts.trans (by unfold data; omega)
  have headAbove : limit ≤ header (index+4) := by
    rw [NativeRangeSuffix14.consecutive]
    unfold endAddress data
    omega
  have destAbove : limit ≤ data (index+4) := headAbove.trans (by unfold data; omega)
  have srcAddr : src.address = header index :=
    congrArg NativeLoan14.Place.address (NativeDomainOwners14.reserve_spec scratch).2.1
  have allocated := reserved (reserved lower starts (fun _ => scratchAbove) scratch)
    headAbove (fun _ => destAbove) destination
  obtain ⟨frame,post⟩ := sorted allocated sort
  have dataAddr : address.val = data index := width
  exact ⟨(range_input (srcAddr.symm ▸ starts) (dataAddr.symm ▸ scratchAbove)
    (NativeRangeOwner14.built ran).1 packed).trans frame,post⟩

end RegexRel.SourceMatch.Trust.NativeCoexistRange14
