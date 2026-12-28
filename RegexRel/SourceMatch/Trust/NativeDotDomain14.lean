module

public import RegexRel.SourceMatch.Trust.NativeDotState14
public import RegexRel.SourceMatch.Trust.NativeClassEntry14
public import RegexRel.SourceMatch.Trust.NativeSuffix14
public import RegexRel.SourceMatch.Trust.NativeSortLoop14

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotDomain14

open NativeDomainOwners14 (State Storage DomainStorage reserve)
open NativeLoan14 (Place locate)
open NativeNormalize14 (registered view footprint)
open NativeSuffix14 (Fence Space header data endAddress)

def capacity (mode : Alphabet) : Nat := (NativeConstants14.raw (.alphabet mode)).length

theorem capacity_positive (mode : Alphabet) : 0 < capacity mode := by cases mode <;> decide

def destIndex (mode : Alphabet) (index : Nat) : Nat := index + 3 + capacity mode

def storage (mode : Alphabet) (index : Nat) : Storage := ⟨header index, data index, capacity mode⟩

def layout (mode : Alphabet) (index : Nat) : DomainStorage :=
  ⟨storage mode index, storage mode (destIndex mode index)⟩

def mark (mode : Alphabet) (index : Nat) : Nat := endAddress (destIndex mode index) (capacity mode)

theorem consecutive (mode : Alphabet) (index : Nat) :
    header (destIndex mode index) = endAddress index (capacity mode) := by
  unfold destIndex endAddress data header
  omega

theorem mark_eq (mode : Alphabet) (index : Nat) :
    mark mode index = header index + 48 + 16 * capacity mode := by
  unfold mark destIndex endAddress data header
  omega

private theorem room {mode : Alphabet} {limit index : Nat} (above : limit ≤ header index)
    (positive : 0 < index) (bound : mark mode index ≤ 2^64) :
    Space limit index (capacity mode) ∧ Space (endAddress index (capacity mode)) (destIndex mode index) (capacity mode) := by
  have size : 8 * capacity mode < 2^63 := by cases mode <;> decide
  have dst : Space (endAddress index (capacity mode)) (destIndex mode index) (capacity mode) :=
    Space.of_positive_capacity (consecutive mode index).symm.le (by unfold destIndex; omega)
      (capacity_positive mode) bound size
  exact ⟨Space.of_positive_capacity above positive (capacity_positive mode) (dst.forward.trans bound) size, dst⟩

private theorem reserve_ready {s : State} {kept : List Place} {limit index : Nat} {mode : Alphabet}
    (fence : Fence s.bytes s.owners kept limit) (space : Space limit index (capacity mode)) :
    ∃ (p : Place) (out : State), reserve s (storage mode index) = some (p, out) ∧
      NativeLoan14.allocate s.owners (header index) ((storage mode index).region s) = some (p, out.owners) ∧
      NativeSet14.Ready s.bytes ((storage mode index).region s) (view p) (capacity mode) := by
  let st := storage mode index
  let p : Place := ⟨header index, s.owners.nextId, 0⟩
  let out : State := ⟨s.bytes,
    {NativeLoan14.store s.owners (header index)
      (some ⟨s.owners.nextId, 0, 0, some (st.region s), []⟩) with nextId := s.owners.nextId + 1}⟩
  have allocated : NativeLoan14.allocate s.owners st.header (st.region s) = some (p, out.owners) :=
    NativeHeapGuard14.allocate_exact (fence.memory _ space.above)
  have ready : NativeSet14.Ready s.bytes (st.region s) (view p) (capacity mode) :=
    NativeSuffix14.ready fence space (Nat.le_refl _)
  have head : VecPayload14.vacant s.bytes st.header 3 = true := ready.2.2.2.2.2.1
  have payload : VecPayload14.vacant s.bytes st.data st.capacity = true := ready.2.2.2.2.2.2
  refine ⟨p, out, ?_, allocated, ready⟩
  change reserve s st = _
  simp [reserve, head, payload, allocated, out]

structure Receipt (before : State) (kept : List Place) (mode : Alphabet) (index : Nat)
    (after : State) (d : Place) : Prop where
  place : d = ⟨header (destIndex mode index), before.owners.nextId + 1, 0⟩
  region : registered after.owners d =
    some ⟨before.owners.nextId + 1, 0, data (destIndex mode index), capacity mode, true⟩
  owned : NativeClassEntry14.Owned after.owners d
  value : after.read d = some (RustCharsetPrimitives.alphabetIntervals mode)
  heap : NativeHeapGuard14.Valid after.bytes after.owners (d :: kept)
  fence : Fence after.bytes after.owners (d :: kept) (mark mode index)
  counter : after.owners.nextId = before.owners.nextId + 2
  future : NativeHistory14.Future before.owners after.owners
  slots : ∀ (p : Place) (_member : p ∈ kept), after.owners.atAddress p.address = before.owners.atAddress p.address
  bytes : ∀ (p : Place) (_member : p ∈ kept) (r : NativeSet14.Region),
    registered before.owners p = some r → ∀ q, footprint p r q → after.bytes q = before.bytes q

/-- On a live heap, reserve consecutive scratch and return spans sized for
the actual ASCII or Unicode alphabet, then run the native normalizer. -/
theorem succeeds {s : State} {kept : List Place} {mode : Alphabet} {limit index : Nat}
    (valid : NativeHeapGuard14.Valid s.bytes s.owners kept) (fence : Fence s.bytes s.owners kept limit)
    (above : limit ≤ header index) (positive : 0 < index) (bound : mark mode index ≤ 2^64) :
    ∃ (after : State) (d : Place), NativeDomainOwners14.make s (layout mode index) mode none = some (after, d) ∧
      Receipt s kept mode index after d := by
  let di := destIndex mode index
  let cap := capacity mode
  obtain ⟨left, right⟩ := room above positive bound
  obtain ⟨src, one, scratch, aSrc, readySrc⟩ := reserve_ready fence left
  obtain ⟨_, srcEq, _, cOne, elseOne⟩ := NativeLoan14.allocate_spec aSrc
  have oneBytes := (NativeDomainOwners14.reserve_spec scratch).1
  have fenceOne : Fence one.bytes one.owners [] (endAddress index cap) := by
    refine ⟨?_, fun q h => oneBytes ▸ fence.bytes q (left.forward.trans h), ?_⟩
    · intro q h
      rw [elseOne q (Nat.ne_of_gt (left.header_lt_end.trans_le h))]
      exact fence.memory q (left.forward.trans h)
    · simp
  obtain ⟨dst, two, domain, aDst, readyDst⟩ := reserve_ready fenceOne right
  obtain ⟨_, dstEq, _, cTwo, elseTwo⟩ := NativeLoan14.allocate_spec aDst
  let sr := (storage mode index).region s
  let dr := (storage mode di).region one
  have sep : NativeNormalize14.separate src dst sr dr := by
    simp only [NativeNormalize14.separate, NativeNormalize14.disjoint, srcEq, dstEq, cOne,
      storage, Storage.region, sr, dr, di, destIndex, data, header]
    omega
  have distinct := NativeNormalize14.separate_headers sep
  have locS : locate two.owners src.address src =
      some ⟨s.owners.nextId, 0, 0, some sr, []⟩ := by
    have old := NativeHeapGuard14.allocate_locate aSrc
    have same := elseTwo src.address (by
      have h := Ne.symm distinct
      rwa [dstEq] at h)
    simpa only [locate, same] using old
  have locD := NativeHeapGuard14.allocate_locate aDst
  have regS : registered two.owners src = some sr := by simp [registered, locS]
  have regD : registered two.owners dst = some dr := NativeHeapGuard14.allocate_registered aDst
  obtain ⟨result, _, _, projected, computed⟩ := NativeConstants14.run_exact (.alphabet mode)
    locS locD rfl rfl sep rfl rfl (rfl : sr.capacity = cap) (Nat.le_refl cap) readySrc
  let array := NativeSet14.install s.bytes sr (view src) (NativeConstants14.raw (.alphabet mode))
  let cut := NativeNormalize14.clear array src sr
  have srcPub : NativeSet14.publish s.bytes sr (view src) (NativeConstants14.raw (.alphabet mode)) = some array :=
    NativeSet14.publish_exact readySrc
  have length : result.loop.value.length = cap := by
    have eq := congrArg List.length projected
    rw [List.length_map] at eq
    exact eq.trans (by cases mode <;> rfl)
  have roomDst : NativeSet14.Ready cut dr (view dst) result.loop.value.length := by
    rw [length]
    apply (NativeSortLoop14.ready_congr ?_).mpr
      (show NativeSet14.Ready s.bytes dr (view dst) cap from oneBytes ▸ readyDst)
    intro q hit
    have off := NativeHeapGuard14.footprint_disjoint (NativeHeapGuard14.separate_symm sep) hit
    simpa [cut, NativeNormalize14.clear, off] using NativeHeapGuard14.publish_frame srcPub off
  let bytes := NativeSet14.install cut dr (view dst) result.loop.value
  let m := NativeLoan14.store two.owners src.address none
  let after : State := ⟨bytes, m⟩
  have published : NativeSet14.publish cut dr (view dst) result.loop.value = some bytes :=
    NativeSet14.publish_exact roomDst
  have built : NativeConstants14.run s.bytes two.owners src dst (.alphabet mode) = some (bytes, m) := by
    rw [computed]
    exact congrArg (Option.map (fun out => (out, m))) published
  have ran : NativeDomainOwners14.make s (layout mode index) mode none = some (after, dst) := by
    have twoBytes := (NativeDomainOwners14.reserve_spec domain).1.trans oneBytes
    unfold NativeDomainOwners14.make
    change (reserve s (storage mode index)).bind _ = _
    simp [scratch, show (layout mode index).domain = storage mode (destIndex mode index) from rfl,
      domain, twoBytes, built, after]
  have freed : NativeLoan14.free two.owners src.address src = some m := by
    simp [NativeLoan14.free, locS, m]
  obtain ⟨_, _, counter, elsewhere⟩ := NativeLoan14.free_spec freed
  have destLoc : locate m dst.address dst = some ⟨one.owners.nextId, 0, 0, some dr, []⟩ := by
    simpa only [locate, elsewhere dst.address distinct] using locD
  have destReg : registered m dst = some dr := by simp [registered, destLoc]
  have oldSlot (p : Place) (member : p ∈ kept) : m.atAddress p.address = s.owners.atAddress p.address := by
    obtain ⟨r, _, reg, _⟩ := valid.live p member
    have low := (fence.bounds p member r reg).1
    have forward := left.forward
    have hi := right.above
    rw [elsewhere p.address (by rw [srcEq]; change p.address ≠ header index; omega),
      elseTwo p.address (by omega), elseOne p.address (by omega)]
  have untouched (q : Nat) (hs : ¬ footprint src sr q) (hd : ¬ footprint dst dr q) : bytes q = s.bytes q := by
    rw [NativeHeapGuard14.publish_frame published hd]
    simpa [cut, NativeNormalize14.clear, hs] using NativeHeapGuard14.publish_frame srcPub hs
  have beforeDst : limit ≤ header (destIndex mode index) := left.forward.trans right.above
  have keeper (p : Place) (mem : p ∈ kept) (r : NativeSet14.Region)
      (reg : registered s.owners p = some r) (q : Nat) (hit : footprint p r q) : bytes q = s.bytes q := by
    have span := fence.bounds p mem r reg
    have low : q < limit := by unfold footprint at hit; omega
    apply untouched q
    · simp only [srcEq, footprint, sr, Storage.region, storage, data]
      omega
    · simp only [dstEq, footprint, dr, Storage.region, storage, data, di]
      omega
  let registry := NativeRegistry14.free_valid
    (NativeRegistry14.allocate_valid (NativeRegistry14.allocate_valid valid.registry aSrc) aDst) freed
  have survivors : NativeHeapGuard14.Valid bytes m kept := NativeHeapGuard14.preserve valid registry
    (fun p mem => NativeHeapGuard14.registered_frame (oldSlot p mem)) keeper
  have apartKept (p : Place) (mem : p ∈ kept) (r : NativeSet14.Region)
      (reg : registered m p = some r) : NativeNormalize14.separate dst p dr r := by
    have old := (NativeHeapGuard14.registered_frame (oldSlot p mem)).symm.trans reg
    obtain ⟨h, t⟩ := fence.bounds p mem r old
    have older := NativeSuffix14.fresh_owner valid p mem r old
    obtain ⟨rr, xs, same, rd⟩ := valid.live p mem
    have eq := Option.some.inj (same.symm.trans old)
    subst rr
    have id : r.owner = p.id := (NativeSet14.read_spec rd).1.2.1
    simp only [NativeNormalize14.separate, NativeNormalize14.disjoint, dstEq, cOne, dr,
      Storage.region, storage, data, di]
    omega
  have heap : NativeHeapGuard14.Valid bytes m (dst :: kept) := by
    refine ⟨registry, ?_, ?_⟩
    · intro p member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨dr, result.loop.value, destReg, NativeSet14.published published⟩
      · exact survivors.live p old
    · intro p hp q hq ne r t rp qt
      rcases List.mem_cons.mp hp with rfl | old
      · have oldQ := (List.mem_cons.mp hq).resolve_left (Ne.symm ne)
        have eq := Option.some.inj (destReg.symm.trans rp)
        subst r
        exact apartKept q oldQ t qt
      · rcases List.mem_cons.mp hq with rfl | oldQ
        · have eq := Option.some.inj (destReg.symm.trans qt)
          subst t
          exact NativeHeapGuard14.separate_symm (apartKept p old r rp)
        · exact survivors.separated p old q oldQ ne r t rp qt
  have forward : limit ≤ mark mode index := left.forward.trans right.forward
  have newFence : Fence bytes m (dst :: kept) (mark mode index) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q h
      have hs := left.header_lt_end.trans_le (right.forward.trans h)
      have hd := right.header_lt_end.trans_le h
      rw [elsewhere q (by rw [srcEq]; exact Nat.ne_of_gt hs),
        elseTwo q (Nat.ne_of_gt hd), elseOne q (Nat.ne_of_gt hs)]
      exact fence.memory q (forward.trans h)
    · intro q h
      have oldEnd := right.forward.trans h
      rw [untouched q]
      · exact fence.bytes q (forward.trans h)
      · simp only [srcEq, footprint, sr, storage, Storage.region, data, endAddress] at oldEnd ⊢
        omega
      · change endAddress (destIndex mode index) (capacity mode) ≤ q at h
        simp only [dstEq, footprint, dr, storage, Storage.region, data, endAddress, di] at h ⊢
        omega
    · intro p member r reg
      rcases List.mem_cons.mp member with rfl | old
      · have eq := Option.some.inj (destReg.symm.trans reg)
        subst r
        simp only [dstEq, dr, Storage.region, storage, mark, endAddress, data, di]
        omega
      · have oldReg := (NativeHeapGuard14.registered_frame (oldSlot p old)).symm.trans reg
        obtain ⟨h, t⟩ := fence.bounds p old r oldReg
        exact ⟨h.trans forward, t.trans forward⟩
  refine ⟨after, dst, ran, ⟨dstEq.trans (by rw [cOne]), ?_, ⟨_, destLoc, rfl⟩,
    (NativeDomainOwners14.make_spec ran).1, heap, newFence, ?_, ?_, oldSlot, keeper⟩⟩
  · simpa [after, dr, Storage.region, storage, di, cOne] using destReg
  · exact counter.trans (cTwo.trans (by rw [cOne]))
  · exact (NativeHistory14.allocated aSrc).trans
      ((NativeHistory14.allocated aDst).trans (NativeHistory14.freed freed))

end RegexRel.SourceMatch.Trust.NativeDotDomain14
