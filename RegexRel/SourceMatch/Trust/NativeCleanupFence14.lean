module

public import RegexRel.SourceMatch.Trust.NativeClassCleanup14
public import RegexRel.SourceMatch.Trust.NativeSuffix14

/-! Range cleanup releases capacity within the existing heap fence. Both
drops preserve the high-water mark, accumulator allocation and frame. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCleanupFence14

open NativeClassCleanup14 (RangeEffect Aggregates)
open NativeClassUpdate14 (Result)
open NativeNormalize14 (registered footprint read clear)
open NativeSuffix14 (Fence)

theorem fence {cap f out locals second first kept after remaining limit}
    (effect : RangeEffect cap f out locals second first kept after remaining)
    (start : Fence out.bytes out.memory (out.owner :: second.owner :: first.owner :: kept) limit) :
    Fence after.bytes after.memory (after.owner :: kept) limit := by
  obtain ⟨r,s,secondReg,firstReg,cleared⟩ := effect.byteFrame
  have secondBounds := start.bounds second.owner (by simp) r secondReg
  have firstBounds := start.bounds first.owner (by simp) s firstReg
  refine ⟨?_,?_,?_⟩
  · intro q above
    rw [effect.memoryFrame q (by omega) (by omega)]
    exact start.memory q above
  · intro q above
    have secondOutside := start.outside second.owner (by simp) r secondReg above
    have firstOutside := start.outside first.owner (by simp) s firstReg above
    simp [cleared,clear,firstOutside,secondOutside,start.bytes q above]
  · intro q member reg afterReg
    rw [effect.owner] at member
    have initialMember : q ∈ out.owner :: second.owner :: first.owner :: kept := by
      rcases List.mem_cons.mp member with equal | old
      · simp [equal]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old))
    have frame := NativeHeapGuard14.registered_frame (effect.allocations q member)
    exact start.bounds q initialMember reg (frame.symm.trans afterReg)

structure Preserved (f : NativeFrame14.Region) (out after : Result) (remaining : Aggregates)
    (kept : List NativeLoan14.Place) (limit : Nat) : Prop where
  fence : Fence after.bytes after.memory (after.owner :: kept) limit
  owner : after.owner = out.owner
  allocation : after.memory.atAddress after.owner.address = out.memory.atAddress out.owner.address
  readback : read after.bytes after.memory after.owner = read out.bytes out.memory out.owner
  reserved : ∀ r, registered out.memory out.owner = some r →
    ∀ q, footprint out.owner r q → after.bytes q = out.bytes q
  nextId : after.memory.nextId = out.memory.nextId
  vacant : remaining (f.base+53) = .vacant ∧ remaining (f.base+34) = .vacant

theorem preserved {cap f out locals second first kept after remaining limit}
    (effect : RangeEffect cap f out locals second first kept after remaining)
    (start : Fence out.bytes out.memory (out.owner :: second.owner :: first.owner :: kept) limit) :
    Preserved f out after remaining kept limit := by
  have ownerMem : out.owner ∈ out.owner :: kept := by simp
  refine ⟨fence effect start,effect.owner,?_,?_,effect.reserved out.owner ownerMem,
    effect.nextId,effect.vacant⟩
  · rw [effect.owner]
    exact effect.allocations out.owner ownerMem
  · rw [effect.owner]
    exact effect.reads out.owner ownerMem

end RegexRel.SourceMatch.Trust.NativeCleanupFence14
