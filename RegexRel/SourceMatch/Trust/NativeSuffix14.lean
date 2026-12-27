module

public import RegexRel.SourceMatch.Trust.NativeHeapGuard14

/-! A vacant suffix above the high-water mark of the tracked vectors.
The mark accounts for reserved capacity, including bytes not initialized
by any vector publication. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSuffix14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory registered view footprint disjoint)
open NativeHeapGuard14 (Valid Fits fresh checkedAllocatePublish)

/-- The allocation table and byte heap are empty from the mark onward.
Each tracked vector's complete reservation ends at or before the mark. -/
structure Fence (bytes : Heap) (m : Memory) (places : List Place) (limit : Nat) : Prop where
  memory : ∀ q, limit ≤ q → m.atAddress q = none
  bytes : ∀ q, limit ≤ q → bytes q = none
  bounds : ∀ (p : Place) (_member : p ∈ places) (r : NativeSet14.Region),
    registered m p = some r → p.address + 24 ≤ limit ∧ r.data + 8 * r.capacity ≤ limit

def blank : Heap := fun _ => none

theorem empty (limit : Nat) : Fence blank NativeLoan14.empty [] limit := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  simp

theorem Fence.advance {bytes : Heap} {m : Memory} {places : List Place} {limit next : Nat}
    (fence : Fence bytes m places limit) (forward : limit ≤ next) :
    Fence bytes m places next := by
  refine ⟨fun q h => fence.memory q (forward.trans h), fun q h => fence.bytes q (forward.trans h), ?_⟩
  intro p member r reg
  obtain ⟨head, data⟩ := fence.bounds p member r reg
  exact ⟨head.trans forward, data.trans forward⟩

theorem Fence.restrict {bytes : Heap} {m : Memory} {places subset : List Place} {limit : Nat}
    (fence : Fence bytes m places limit) (included : ∀ (p : Place) (_member : p ∈ subset), p ∈ places) :
    Fence bytes m subset limit :=
  ⟨fence.memory, fence.bytes, fun p member r => fence.bounds p (included p member) r⟩

theorem Fence.outside {bytes : Heap} {m : Memory} {places : List Place} {limit q : Nat}
    (fence : Fence bytes m places limit) (p : Place) (member : p ∈ places) (r : NativeSet14.Region)
    (reg : registered m p = some r) (above : limit ≤ q) : ¬ footprint p r q := by
  obtain ⟨head, data⟩ := fence.bounds p member r reg
  unfold footprint
  omega

def header (index : Nat) : Nat := 8 * index

def data (index : Nat) : Nat := header index + 24

def endAddress (index capacity : Nat) : Nat := data index + 8 * capacity

/-- The first positive aligned header at or above a given mark. -/
def nextIndex (limit : Nat) : Nat := max 1 ((limit + 7) / 8)

theorem nextIndex_positive (limit : Nat) : 0 < nextIndex limit := by
  unfold nextIndex
  omega

theorem nextIndex_above (limit : Nat) : limit ≤ header (nextIndex limit) := by
  unfold nextIndex header
  omega

theorem nextIndex_endAddress (index capacity : Nat) :
    nextIndex (endAddress index capacity) = index + 3 + capacity := by
  unfold nextIndex endAddress data header
  omega

/-- Numeric admission for the proposed header and contiguous buffer. Even a
zero-capacity buffer needs a representable data pointer. -/
structure Space (limit index capacity : Nat) : Prop where
  above : limit ≤ header index
  positive : 0 < index
  pointer : data index < 2^64
  endpoint : endAddress index capacity ≤ 2^64
  size : 8 * capacity < 2^63

theorem Space.atNext {limit capacity : Nat}
    (pointer : data (nextIndex limit) < 2^64)
    (endpoint : endAddress (nextIndex limit) capacity ≤ 2^64)
    (size : 8 * capacity < 2^63) :
    Space limit (nextIndex limit) capacity :=
  ⟨nextIndex_above limit, nextIndex_positive limit, pointer, endpoint, size⟩

theorem Space.of_positive_capacity {limit index capacity : Nat}
    (above : limit ≤ header index) (positive : 0 < index) (nonempty : 0 < capacity)
    (endpoint : endAddress index capacity ≤ 2^64) (size : 8 * capacity < 2^63) :
    Space limit index capacity := by
  refine ⟨above, positive, ?_, endpoint, size⟩
  unfold endAddress at endpoint
  omega

theorem Space.forward {limit index capacity : Nat} (room : Space limit index capacity) :
    limit ≤ endAddress index capacity := by
  have above := room.above
  unfold endAddress data
  omega

theorem Space.header_lt_end {limit index capacity : Nat} (_room : Space limit index capacity) :
    header index < endAddress index capacity := by
  unfold endAddress data
  omega

theorem fence_fits {bytes : Heap} {m : Memory} {places : List Place}
    {limit index capacity : Nat} (fence : Fence bytes m places limit)
    (above : limit ≤ header index) : Fits m places (header index) (data index) capacity := by
  intro p member r reg
  obtain ⟨h, d⟩ := fence.bounds p member r reg
  simp only [NativeHeapGuard14.Apart, fresh, disjoint, data]
  omega

theorem vacant_data {bytes : Heap} {m : Memory} {places : List Place}
    {limit index n : Nat} (fence : Fence bytes m places limit) (above : limit ≤ header index) :
    VecPayload14.vacant bytes (data index) n = true := by
  rw [VecPayload14.vacant_iff]
  intro q _
  apply fence.bytes
  unfold data
  omega

theorem ready {bytes : Heap} {m : Memory} {places : List Place}
    {limit index capacity n : Nat} (fence : Fence bytes m places limit)
    (room : Space limit index capacity) (length : n ≤ capacity) :
    NativeSet14.Ready bytes (fresh m (data index) capacity)
      (view ⟨header index, m.nextId, 0⟩) n := by
  have above := room.above
  have positive := room.positive
  have pointer := room.pointer
  have endpoint := room.endpoint
  have size := room.size
  have dataPos : 0 < data index := by unfold data; omega
  have dataAlign : data index % 4 = 0 := by unfold data header; omega
  have headPos : 0 < header index := by unfold header; omega
  have headAlign : header index % 8 = 0 := by unfold header; omega
  have curr : NativeSet14.current (fresh m (data index) capacity) (view ⟨header index, m.nextId, 0⟩) := by
    simp [NativeSet14.current, fresh, view, data]
  have freeHead : VecPayload14.vacant bytes (header index) 3 = true := by
    rw [VecPayload14.vacant_iff]
    intro q _
    exact fence.bytes _ (by omega)
  exact ⟨curr, headPos, headAlign, Nat.le_of_lt pointer,
    ⟨length, dataPos, dataAlign, size, pointer, endpoint⟩, freeHead,
    vacant_data fence above⟩

/-- Registry validity makes the next ID fresh for every allocated address. -/
theorem fresh_identity {bytes : Heap} {m : Memory} {places : List Place}
    (valid : Valid bytes m places) {q : Nat} {a : NativeLoan14.Allocation NativeSet14.Region}
    (found : m.atAddress q = some a) : a.id < m.nextId :=
  NativeRegistry14.id_lt_nextId valid.registry found

theorem fresh_owner {bytes : Heap} {m : Memory} {places : List Place}
    (valid : Valid bytes m places) (p : Place) (member : p ∈ places) (r : NativeSet14.Region)
    (reg : registered m p = some r) : r.owner < m.nextId := by
  obtain ⟨r', xs, reg', read⟩ := valid.live p member
  have same := Option.some.inj (reg'.symm.trans reg)
  subst r'
  obtain ⟨a, located, _⟩ := NativeHeapGuard14.locate_registered reg
  obtain ⟨found, placeEq⟩ := NativeLoan14.locate_sound located
  have id := congrArg Place.id placeEq
  have old := fresh_identity valid found
  have own : r.owner = p.id := (NativeSet14.read_spec read).1.2.1
  change a.id = p.id at id
  omega

/-- A checked publication advances the mark by its complete reservation. -/
theorem allocate_fence {bytes out : Heap} {m after : Memory} {places : List Place}
    {limit index capacity : Nat} {items : List WordInterval} {p : Place}
    (valid : Valid bytes m places) (fence : Fence bytes m places limit)
    (room : Space limit index capacity)
    (ran : checkedAllocatePublish bytes m places (header index) (data index) capacity items =
      some (p, out, after)) :
    p = ⟨header index, m.nextId, 0⟩ ∧ after.nextId = m.nextId + 1 ∧
    Fence out after (p :: places) (endAddress index capacity) := by
  obtain ⟨_, allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨allocatedPlace, allocationMemory⟩, allocated, tail⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨published, _, same⟩ := Option.bind_eq_some_iff.mp tail
  cases same
  obtain ⟨_, pEq, _, next, elsewhere⟩ := NativeLoan14.allocate_spec allocated
  obtain ⟨_, _, _, kept, frame⟩ := NativeHeapGuard14.checked_extend valid ran
  refine ⟨pEq, next, ⟨?_, ?_, ?_⟩⟩
  · intro q above
    rw [elsewhere q (by have lt := room.header_lt_end; omega)]
    exact fence.memory q (room.forward.trans above)
  · intro q above
    rw [frame q]
    · exact fence.bytes q (room.forward.trans above)
    · simp only [pEq, footprint, fresh, endAddress, data] at above ⊢
      omega
  · intro q member r reg
    rcases List.mem_cons.mp member with this | old
    · subst q
      have eq := Option.some.inj ((NativeHeapGuard14.allocate_registered allocated).symm.trans reg)
      subst r
      simp only [pEq, fresh, endAddress, data]
      omega
    · obtain ⟨h, d⟩ := fence.bounds q old r ((kept q old).1.symm.trans reg)
      exact ⟨h.trans room.forward, d.trans room.forward⟩

/-- Construct a checked allocation from a vacancy certificate and numeric
admission. Its capacity is exactly the number of items supplied. -/
theorem allocate {bytes : Heap} {m : Memory} {places : List Place} {limit index : Nat}
    (items : List WordInterval) (valid : Valid bytes m places) (fence : Fence bytes m places limit)
    (room : Space limit index items.length) :
    ∃ (p : Place) (out : Heap) (after : Memory),
      checkedAllocatePublish bytes m places (header index) (data index) items.length items =
        some (p, out, after) ∧
      p = ⟨header index, m.nextId, 0⟩ ∧ after.nextId = m.nextId + 1 ∧
      Valid out after (p :: places) ∧ NativeNormalize14.read out after p = some items ∧
      Fence out after (p :: places) (endAddress index items.length) := by
  obtain ⟨p, out, after, ran, valid', read⟩ := NativeHeapGuard14.checked_extend_ready
    (items := items) valid (fence_fits fence room.above) (fence.memory _ room.above)
    (ready fence room (Nat.le_refl _))
  obtain ⟨hp, next, advanced⟩ := allocate_fence valid fence room ran
  exact ⟨p, out, after, ran, hp, next, valid', read, advanced⟩

/-- The initial empty accumulator uses the first aligned address. -/
theorem bootstrap :
    ∃ (p : Place) (bytes : Heap) (m : Memory),
      checkedAllocatePublish blank NativeLoan14.empty [] (header 1) (data 1) 0 [] =
        some (p, bytes, m) ∧
      p = ⟨header 1, 0, 0⟩ ∧ m.nextId = 1 ∧
      Valid bytes m [p] ∧ NativeNormalize14.read bytes m p = some [] ∧
      Fence bytes m [p] (endAddress 1 0) := by
  have room : Space 0 1 0 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  exact allocate [] (NativeHeapGuard14.empty blank) (empty 0) room

end RegexRel.SourceMatch.Trust.NativeSuffix14
