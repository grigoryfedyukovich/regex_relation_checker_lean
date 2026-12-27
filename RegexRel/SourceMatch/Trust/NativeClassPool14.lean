module

public import RegexRel.SourceMatch.Trust.NativeSuffix14
public import RegexRel.SourceMatch.Trust.NativeClassGuard14

/-! Construct the class update's singleton pool from a vacant heap suffix.
The two consumed owners and all surviving owners fit below the incoming
mark. The new mark covers the result's complete reservation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassPool14

open MirIntervalBytes14 (Heap)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory registered view footprint)
open NativeClassUpdate14 (Candidate Effect Initial Kind Result)
open NativeClassGuard14 (Tracking Guarded checkedRun)
open NativeHeapGuard14 (Fits)
open NativeSuffix14 (Fence Space header data endAddress nextIndex)

variable {k : Kind} {cap : Nat} {f : Region} {s : Stack Value}
  {bytes : Heap} {m : Memory} {raw : ByteArray} {manifest : String}

def candidate (index capacity : Nat) : Candidate :=
  ⟨header index, data index, capacity⟩

private theorem old_registered (i : Initial k cap f s bytes m) :
    registered m i.old = some i.oldRegion := by
  simp [registered, NativeLoan14.locate, Initial.old, NativeLoan14.place, i.oldFound, i.oldPayload]

private theorem item_registered (i : Initial k cap f s bytes m) :
    registered m i.item = some i.itemRegion := by
  simp [registered, NativeLoan14.locate, Initial.item, NativeLoan14.place, i.itemFound, i.itemPayload]

private theorem apart_candidate {places : List Place} {limit index capacity : Nat}
    (valid : NativeHeapGuard14.Valid bytes m places) (fence : Fence bytes m places limit)
    (above : limit ≤ header index)
    (p : Place) (member : p ∈ places) (r : NativeSet14.Region) (reg : registered m p = some r) :
    NativeDomain14.apart ⟨r, view p⟩ ((candidate index capacity).slot m.nextId) := by
  have older := NativeSuffix14.fresh_owner valid p member r reg
  obtain ⟨h, d⟩ := fence.bounds p member r reg
  simp only [NativeDomain14.apart, NativeBinary14.separate, NativeBinary14.disjoint,
    view, Candidate.slot, candidate, data]
  omega

/-- The geometric check covers the whole tracked list, and the actual pool
entry meets the class operation's vacant-byte and allocation checks. -/
theorem available (i : Initial k cap f s bytes m) {survivors : List Place} {limit index : Nat}
    (tracking : Tracking i survivors) (fence : Fence bytes m (i.old :: i.item :: survivors) limit)
    (room : Space limit index (i.leftWords.length + i.rightWords.length)) :
    let c := candidate index (i.leftWords.length + i.rightWords.length)
    Fits m (i.old :: i.item :: survivors) c.header c.data c.capacity ∧
    c.available bytes m i.left i.right (i.leftWords.length + i.rightWords.length) := by
  refine ⟨NativeSuffix14.fence_fits fence room.above, ?_, ?_, ?_, ?_, ?_⟩
  · simp [candidate, fence.memory _ room.above]
  · exact apart_candidate tracking.heap fence room.above i.old (by simp) i.oldRegion (old_registered i)
  · exact apart_candidate tracking.heap fence room.above i.item (by simp) i.itemRegion (item_registered i)
  · exact NativeSuffix14.ready fence room (Nat.le_refl _)
  · exact NativeSuffix14.vacant_data fence room.above

/-- The class union writes within the candidate, clears its two sources,
and retains the tracked survivors. All future suffix addresses remain empty. -/
theorem post_fence {im : NativeClassUpdate14.Input raw manifest}
    {i : Initial k cap f s bytes m} {survivors : List Place} {limit index capacity : Nat} {out : Result}
    (fence : Fence bytes m (i.old :: i.item :: survivors) limit)
    (room : Space limit index capacity)
    (effect : Effect im i (candidate index capacity) out)
    (guarded : Guarded bytes m survivors (candidate index capacity) out) :
    Fence out.bytes out.memory (out.owner :: survivors) (endAddress index capacity) := by
  have left := fence.bounds i.old (by simp) i.oldRegion (old_registered i)
  have right := fence.bounds i.item (by simp) i.itemRegion (item_registered i)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have above := room.forward.trans hq
    have lt := room.header_lt_end
    rw [effect.memoryFrame q]
    · exact fence.memory q above
    · change q ≠ header index
      omega
    · change q ≠ i.old.address
      have bound := left.1
      omega
    · change q ≠ i.item.address
      have bound := right.1
      omega
  · intro q hq
    have above := room.forward.trans hq
    rw [effect.bytesFrame q]
    · exact fence.bytes q above
    · simp only [NativeClassUpdate14.outside, Candidate.slot, candidate, endAddress, data] at hq ⊢
      omega
    · exact fence.outside i.old (by simp) i.oldRegion (old_registered i) above
    · exact fence.outside i.item (by simp) i.itemRegion (item_registered i) above
  · intro p member r reg
    rcases List.mem_cons.mp member with this | kept
    · subst p
      have same := Option.some.inj (effect.registered.symm.trans reg)
      subst r
      simp only [effect.owner, candidate, Candidate.slot, endAddress, data]
      omega
    · have same := NativeHeapGuard14.registered_frame (guarded.allocations p kept)
      have mem : p ∈ i.old :: i.item :: survivors := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ kept)
      obtain ⟨h, d⟩ := fence.bounds p mem r (same.symm.trans reg)
      exact ⟨h.trans room.forward, d.trans room.forward⟩

/-- A suffix and numeric admission suffice for the checked class update.
The result carries the byte-backed effect, tracked heap, and new fence. -/
theorem succeeds (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f s bytes m) {survivors : List Place} {limit index : Nat}
    (tracking : Tracking i survivors) (fence : Fence bytes m (i.old :: i.item :: survivors) limit)
    (room : Space limit index (i.leftWords.length + i.rightWords.length)) :
    let n := i.leftWords.length + i.rightWords.length
    let c := candidate index n
    ∃ out : Result, checkedRun k cap f s survivors [c] bytes m = some out ∧
      Effect im i c out ∧ Guarded bytes m survivors c out ∧
      Fence out.bytes out.memory (out.owner :: survivors) (endAddress index n) := by
  let n := i.leftWords.length + i.rightWords.length
  let c := candidate index n
  obtain ⟨fits, available⟩ := available i tracking fence room
  have safe : Fits m survivors c.header c.data c.capacity := by
    intro p member r reg
    exact fits p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) r reg
  obtain ⟨c', member, out, ran, effect, guarded⟩ := NativeClassGuard14.checked_succeeds im i
    tracking (pool := [c]) ⟨c, by simp, safe, available⟩
  have eq : c' = c := List.mem_singleton.mp member
  subst c'
  exact ⟨out, ran, effect, guarded, post_fence fence room effect guarded⟩

end RegexRel.SourceMatch.Trust.NativeClassPool14
