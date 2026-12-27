module

public import RegexRel.SourceMatch.Trust.NativeSuffix14
public import RegexRel.SourceMatch.Trust.NativeRangeOwner14

/-! The range constructor takes two consecutive one-word reservations from
the vacant suffix. It returns the second reservation and retires the first. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeSuffix14

open MirIntervalBytes14 (Heap)
open NativeLoan14 (Place)
open NativeNormalize14 (registered view footprint)
open NativeDomainOwners14 (State Storage reserve apartFrom)
open NativeRangeOwner14 (StoragePair)
open NativeSuffix14 (Fence Space header data endAddress)

def storage (index : Nat) : Storage := ⟨header index, data index, 1⟩

def layout (index : Nat) : StoragePair := ⟨storage index, storage (index + 4)⟩

def mark (index : Nat) : Nat := endAddress (index + 4) 1

theorem mark_eq (index : Nat) : mark index = header index + 64 := by
  unfold mark endAddress data header
  omega

theorem consecutive (index : Nat) : header (index + 4) = endAddress index 1 := by
  unfold endAddress data header
  omega

theorem spaces {limit index : Nat} (above : limit ≤ header index) (positive : 0 < index)
    (bound : mark index ≤ 2^64) :
    Space limit index 1 ∧ Space (endAddress index 1) (index + 4) 1 := by
  have dest : Space (endAddress index 1) (index + 4) 1 :=
    Space.of_positive_capacity (Nat.le_of_eq (consecutive index).symm)
      (by omega) (by decide) bound (by decide)
  exact ⟨Space.of_positive_capacity above positive (by decide)
    ((dest.forward).trans bound) (by decide), dest⟩

private theorem reserve_suffix {s : State} {kept : List Place} {limit index : Nat}
    (fence : Fence s.bytes s.owners kept limit) (room : Space limit index 1) :
    ∃ (p : Place) (out : State), reserve s (storage index) = some (p, out) ∧
      NativeLoan14.allocate s.owners (header index) ((storage index).region s) = some (p, out.owners) ∧
      NativeSet14.Ready s.bytes ((storage index).region s) (view p) 1 := by
  let value := (storage index).region s
  let p : Place := ⟨header index, s.owners.nextId, 0⟩
  let out : State := ⟨s.bytes,
    {NativeLoan14.store s.owners (header index)
      (some ⟨s.owners.nextId, 0, 0, some value, []⟩) with nextId := s.owners.nextId + 1}⟩
  have allocated : NativeLoan14.allocate s.owners (header index) value = some (p, out.owners) :=
    NativeHeapGuard14.allocate_exact (fence.memory _ room.above)
  have ready : NativeSet14.Ready s.bytes value (view p) 1 :=
    NativeSuffix14.ready fence room (Nat.le_refl 1)
  have head : VecPayload14.vacant s.bytes (storage index).header 3 = true := ready.2.2.2.2.2.1
  have payload : VecPayload14.vacant s.bytes (storage index).data (storage index).capacity = true :=
    ready.2.2.2.2.2.2
  refine ⟨p, out, ?_, allocated, ready⟩
  have done : NativeLoan14.allocate s.owners (storage index).header ((storage index).region s) =
      some (p, out.owners) := allocated
  simp [reserve, head, payload, done, out]

private theorem construct_exact {s : State} {index : Nat} {lo hi : Scalar}
    (positive : 0 < s.owners.nextId) (ordered : lo.val ≤ hi.val)
    (r : MirBox14.Usize) (rData : r.val = data index)
    (ready : NativeSet14.Ready s.bytes ((storage index).region s)
      (view ⟨header index, s.owners.nextId, 0⟩) 1) :
    NativeConstruct14.rangeInput NativeRangeOwner14.capacity NativeRangeOwner14.caller
      NativeRangeOwner14.callee (NativeRangeOwner14.entry lo hi) s.bytes (s.owners.nextId - 1) r
      (view ⟨header index, s.owners.nextId, 0⟩) =
        some (NativeSet14.install s.bytes ((storage index).region s)
          (view ⟨header index, s.owners.nextId, 0⟩) [MirCharsetConstruct14.endpoints lo hi]) := by
  have legal := ready.2.2.2.2.1
  have vacant := ready.2.2.2.2.2.2
  obtain ⟨_, nonzero, aligned, _, _, bound⟩ := legal
  have rNonzero : 0 < r.val := by simpa [rData, NativeSet14.descriptor, Storage.region, storage] using nonzero
  have rAlign : r.val % 4 = 0 := by simpa [rData, NativeSet14.descriptor, Storage.region, storage] using aligned
  have mask : r.val &&& 3 = 0 := by
    simpa using (Nat.and_two_pow_sub_one_eq_mod r.val 2).trans rAlign
  have box : IntervalPack14.AllocationReady s.bytes (s.owners.nextId - 1) r := by
    refine ⟨?_, ?_, ?_⟩
    · simp [MirBox14.admissible, MirBox14.aligned, MirBox14.nonnull, MirIntervalBytes14.layout,
        MirBox14.pointer, MirBox14.fresh, mask, Nat.ne_of_gt rNonzero]
    · simpa [rData, NativeSet14.descriptor, Storage.region, storage] using bound
    · exact (VecPayload14.vacant_succ s.bytes r.val 0).mp (rData.symm ▸ vacant) |>.1
  have region : NativeConstruct14.allocation (s.owners.nextId - 1) r = (storage index).region s := by
    simp [NativeConstruct14.allocation, storage, Storage.region, rData,
      show s.owners.nextId - 1 + 1 = s.owners.nextId by omega]
  unfold NativeConstruct14.rangeInput
  rw [IntervalPack14.range_exact (NativeRangeOwner14.entry_ready lo hi) box, ite_eq_left ordered]
  simp only [Bind.bind, Option.bind_some]
  rw [NativeConstruct14.finishHeader, region, ite_eq_left ready]
  simp [NativeSet14.install, VecPayload14.write, Storage.region, storage, rData]

/-- Both reservations come from the input suffix. The scratch is consumed
by the range pipeline and the surviving reservation has one-word capacity. -/
theorem succeeds {s : State} {kept : List Place} {limit index : Nat} {lo hi : Scalar}
    (valid : NativeHeapGuard14.Valid s.bytes s.owners kept)
    (fence : Fence s.bytes s.owners kept limit)
    (positive : 0 < s.owners.nextId) (ordered : lo.val ≤ hi.val)
    (scratchRoom : Space limit index 1)
    (destRoom : Space (endAddress index 1) (index + 4) 1) :
    ∃ (out : State) (p : Place),
      NativeRangeOwner14.run s (layout index) kept lo hi = some (.returned out p) ∧
      p = ⟨header (index + 4), s.owners.nextId + 1, 0⟩ ∧
      registered out.owners p = some ⟨s.owners.nextId + 1, 0, data (index + 4), 1, true⟩ ∧
      out.owners.nextId = s.owners.nextId + 2 ∧
      NativeHeapGuard14.Valid out.bytes out.owners (p :: kept) ∧
      Fence out.bytes out.owners (p :: kept) (mark index) := by
  obtain ⟨src, one, scratch, allocateSrc, sourceReady⟩ := reserve_suffix fence scratchRoom
  have srcReg1 := NativeHeapGuard14.allocate_registered allocateSrc
  obtain ⟨_, srcEq, _, nextOne, elsewhereOne⟩ := NativeLoan14.allocate_spec allocateSrc
  have oneBytes := (NativeDomainOwners14.reserve_spec scratch).1
  have aboveScratch : limit ≤ endAddress index 1 := scratchRoom.forward
  have scratchBefore : header index < endAddress index 1 := scratchRoom.header_lt_end
  have fenceOne : Fence one.bytes one.owners [] (endAddress index 1) := by
    refine ⟨?_, fun q above => oneBytes ▸ fence.bytes q (aboveScratch.trans above), ?_⟩
    · intro q above
      rw [elsewhereOne q (by omega)]
      exact fence.memory q (aboveScratch.trans above)
    · simp
  obtain ⟨dst, two, dest, allocateDst, destReady⟩ := reserve_suffix fenceOne destRoom
  obtain ⟨_, dstEq, _, nextTwo, elsewhereTwo⟩ := NativeLoan14.allocate_spec allocateDst
  have dstReg2 := NativeHeapGuard14.allocate_registered allocateDst
  have srcReg2 : registered two.owners src = some ((storage index).region s) :=
    (NativeHeapGuard14.registered_frame (elsewhereTwo src.address (by
      rw [srcEq, consecutive]
      exact Nat.ne_of_lt scratchBefore))).trans srcReg1
  have keep_region (p : Place) (hp : p ∈ kept) (r : NativeSet14.Region)
      (reg : registered s.owners p = some r) : registered two.owners p = some r := by
    obtain ⟨headBound, _⟩ := fence.bounds p hp r reg
    have h1 := scratchRoom.above
    have h2 := destRoom.above
    exact (NativeHeapGuard14.registered_frame
      ((elsewhereTwo p.address (by omega)).trans (elsewhereOne p.address (by omega)))).trans reg
  have protect : kept.all (fun p => apartFrom two p src && apartFrom two p dst) = true := by
    rw [List.all_eq_true]
    intro p member
    obtain ⟨r, _, reg, _⟩ := valid.live p member
    obtain ⟨headBound, dataBound⟩ := fence.bounds p member r reg
    have older := NativeSuffix14.fresh_owner valid p member r reg
    have before := scratchRoom.above
    have beforeDest := destRoom.above
    have sourceApart : NativeDomain14.apart ⟨r, view p⟩ ⟨(storage index).region s, view src⟩ := by
      simp only [srcEq, NativeDomain14.apart, NativeBinary14.separate, NativeBinary14.disjoint,
        view, Storage.region, storage, data]
      omega
    have destApart : NativeDomain14.apart ⟨r, view p⟩ ⟨(storage (index + 4)).region one, view dst⟩ := by
      simp only [dstEq, nextOne, NativeDomain14.apart, NativeBinary14.separate, NativeBinary14.disjoint,
        view, Storage.region, storage, data]
      omega
    simp [apartFrom, State.slot, keep_region p member r reg, srcReg2, dstReg2, sourceApart, destApart]
  have apart : NativeNormalize14.separate src dst ((storage index).region s)
      ((storage (index + 4)).region one) := by
    simp only [srcEq, dstEq, nextOne, NativeNormalize14.separate, NativeNormalize14.disjoint,
      storage, Storage.region, header, data]
    omega
  have destReady' := oneBytes ▸ destReady
  obtain ⟨out, ran⟩ := NativeRangeOwner14.succeeds (layout := layout index) ordered positive rfl
    scratch dest protect apart sourceReady destReady'
  have good := NativeRangeOwner14.heap valid ran
  obtain ⟨actualSrc, actualOne, actualTwo, address, array,
    actualScratch, actualDest, addressEq, constructed, sorted⟩ := NativeRangeOwner14.pipeline ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (scratch.symm.trans actualScratch))
  have := (Prod.mk.inj (Option.some.inj (dest.symm.trans actualDest))).2
  subst actualTwo
  have beforeInstalled := construct_exact positive ordered address addressEq (srcEq ▸ sourceReady)
  have srcId : src.id = s.owners.nextId := congrArg Place.id srcEq
  rw [← srcEq, ← srcId, constructed] at beforeInstalled
  have arrayEq := Option.some.inj beforeInstalled
  have effects := NativeSortLoop14.byte_effects sorted srcReg2 dstReg2
  have ownersEq := NativeSortLoop14.ownership_effects sorted
  have dstReg : registered out.owners dst = some ((storage (index + 4)).region one) := by
    apply Eq.trans _ dstReg2
    apply NativeHeapGuard14.registered_frame
    rw [ownersEq, NativeLoan14.store_elsewhere]
    exact NativeNormalize14.separate_headers apart
  refine ⟨out, dst, ran, dstEq.trans (by rw [nextOne]), ?_, ?_, good, ?_⟩
  · simpa [storage, Storage.region, nextOne] using dstReg
  · rw [ownersEq]
    change two.owners.nextId = s.owners.nextId + 2
    rw [nextTwo, nextOne]
  have limitToMark : limit ≤ mark index := aboveScratch.trans destRoom.forward
  have offSource (q : Nat) (hq : mark index ≤ q) :
      ¬ footprint src ((storage index).region s) q := by
    simp only [srcEq, footprint, storage, Storage.region, mark, endAddress, data, header] at hq ⊢
    omega
  have offDest (q : Nat) (hq : mark index ≤ q) :
      ¬ footprint dst ((storage (index + 4)).region one) q := by
    simp only [dstEq, footprint, storage, Storage.region, mark, endAddress, data] at hq ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro q above
    have qNotSrc : q ≠ src.address := by
      rw [srcEq]
      change q ≠ header index
      exact Nat.ne_of_gt (scratchBefore.trans_le (destRoom.forward.trans above))
    have qNotDst : q ≠ header (index + 4) := by
      have := destRoom.header_lt_end
      exact Nat.ne_of_gt (this.trans_le above)
    rw [ownersEq, NativeLoan14.store_elsewhere _ _ _ _ qNotSrc, elsewhereTwo q qNotDst]
    exact fenceOne.memory q (destRoom.forward.trans above)
  · intro q above
    rw [effects.2 q (offSource q above) (offDest q above), arrayEq]
    rw [NativeHeapGuard14.publish_frame (NativeSet14.publish_exact sourceReady) (offSource q above)]
    exact fence.bytes q (limitToMark.trans above)
  · intro p member rg reg
    rcases List.mem_cons.mp member with same | keptMem
    · subst p
      have eq := Option.some.inj (dstReg.symm.trans reg)
      subst rg
      simp only [dstEq, storage, Storage.region, mark, endAddress, data]
      omega
    · have same := NativeHeapGuard14.registered_frame (NativeRangeOwner14.kept_slot ran keptMem)
      obtain ⟨h, d⟩ := fence.bounds p keptMem rg (same.symm.trans reg)
      exact ⟨h.trans limitToMark, d.trans limitToMark⟩

end RegexRel.SourceMatch.Trust.NativeRangeSuffix14
