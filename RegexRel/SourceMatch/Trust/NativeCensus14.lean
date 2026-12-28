module

public import RegexRel.SourceMatch.Trust.NativeCensusRegistry14
public import RegexRel.SourceMatch.Trust.NativeSuffix14

/-! At a native Vec caller cut, the tracked places enumerate every allocation
slot. Every listed owner has a decodable header and initialized prefix and
reserves a disjoint footprint below the suffix frontier. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCensus14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)
open NativeCensusRegistry14 (Exact current)
open NativeHeapGuard14 (checkedAllocatePublish)
open NativeLoan14 (Place place)
open NativeNormalize14 (Memory registered view footprint)
open NativeSuffix14 (Fence Space blank header data endAddress)

structure Valid (bytes : Heap) (m : Memory) (places : List Place) (limit : Nat) : Prop where
  heap : NativeHeapGuard14.Valid bytes m places
  fence : Fence bytes m places limit
  exact : Exact m places

theorem empty (limit : Nat) : Valid blank NativeLoan14.empty [] limit :=
  ⟨NativeHeapGuard14.empty blank, NativeSuffix14.empty limit, NativeCensusRegistry14.initial⟩

theorem Valid.advance {bytes m places limit next}
    (valid : Valid bytes m places limit) (forward : limit ≤ next) :
    Valid bytes m places next :=
  ⟨valid.heap, valid.fence.advance forward, valid.exact⟩

/-- The byte-level evidence applies to every live registry record, including
one looked up by physical header address rather than a known list entry. -/
theorem Valid.registered_slot {bytes m places limit} (valid : Valid bytes m places limit)
    {address a} (found : m.atAddress address = some a) :
    ∃ r xs, a.payload = some r ∧
      NativeSet14.read bytes r (view (place address a)) = some xs ∧
      address + 24 ≤ limit ∧ r.data + 8 * r.capacity ≤ limit := by
  have member := valid.exact.slot found
  obtain ⟨r, xs, reg, read⟩ := valid.heap.live _ member
  have payload : a.payload = some r := by
    simpa [registered, NativeLoan14.locate, found, place] using reg
  exact ⟨r, xs, payload, read, valid.fence.bounds _ member r reg⟩

/-- A reserved byte belongs to at most one tracked owner, even when its
contents are absent because it is in the spare part of a Vec's capacity. -/
theorem Valid.footprint_unique {bytes m places limit} (valid : Valid bytes m places limit)
    {p q r s addr} (hp : p ∈ places) (hq : q ∈ places)
    (rp : registered m p = some r) (sq : registered m q = some s)
    (first : footprint p r addr) (second : footprint q s addr) : p = q := by
  by_contra different
  exact NativeHeapGuard14.footprint_disjoint (valid.heap.separated p hp q hq different r s rp sq)
    first second

theorem Valid.missing {bytes m places limit} (valid : Valid bytes m places limit) {address}
    (unlisted : address ∉ places.map Place.address) : m.atAddress address = none := by
  cases found : m.atAddress address with
  | none => rfl
  | some a =>
    exact False.elim (unlisted (List.mem_map.mpr ⟨place address a, valid.exact.slot found, rfl⟩))

/-- A checked publication edits the census precisely once, with the new
physical header and next allocation identity both supplied by the operation. -/
theorem checked_exact {bytes m out after address dest capacity items p places}
    (exactly : Exact m places)
    (ran : checkedAllocatePublish bytes m places address dest capacity items = some (p, out, after)) :
    Exact after (p :: places) ∧ NativeHistory14.Future m after := by
  obtain ⟨_, allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨_, _⟩, step, rest⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  exact NativeCensusRegistry14.allocated exactly step

theorem allocate_fence {bytes m out after places limit index capacity items p}
    (valid : Valid bytes m places limit) (room : Space limit index capacity)
    (ran : checkedAllocatePublish bytes m places (header index) (data index) capacity items =
      some (p, out, after)) :
    Valid out after (p :: places) (endAddress index capacity) ∧
      p = ⟨header index, m.nextId, 0⟩ ∧ after.nextId = m.nextId + 1 ∧
      NativeHistory14.Future m after := by
  obtain ⟨heap, _, _, _, _⟩ := NativeHeapGuard14.checked_extend valid.heap ran
  obtain ⟨identity, count, fence⟩ := NativeSuffix14.allocate_fence valid.heap valid.fence room ran
  obtain ⟨exactly, history⟩ := checked_exact valid.exact ran
  exact ⟨⟨heap, fence, exactly⟩, identity, count, history⟩

theorem allocate {bytes m places limit index}
    (items : List WordInterval) (valid : Valid bytes m places limit)
    (room : Space limit index items.length) :
    ∃ p out after, checkedAllocatePublish bytes m places (header index) (data index)
      items.length items = some (p, out, after) ∧
      Valid out after (p :: places) (endAddress index items.length) ∧
      p = ⟨header index, m.nextId, 0⟩ ∧ after.nextId = m.nextId + 1 ∧
      NativeNormalize14.read out after p = some items ∧ NativeHistory14.Future m after := by
  obtain ⟨p, out, after, ran, identity, count, heap, read, fence⟩ :=
    NativeSuffix14.allocate items valid.heap valid.fence room
  obtain ⟨exactly, history⟩ := checked_exact valid.exact ran
  exact ⟨p, out, after, ran, ⟨heap, fence, exactly⟩, identity, count, read, history⟩

/-- This extra property applies when the byte arena contains only tracked
Vecs. It is separate from a census of registry entries because a caller may
also store raw bytes in the same address space. -/
def Covered (bytes : Heap) (m : Memory) (places : List Place) : Prop :=
  ∀ q, bytes q ≠ none →
    ∃ p ∈ places, ∃ r, registered m p = some r ∧ footprint p r q

theorem covered_blank : Covered blank m places := by
  simp [Covered, blank]

theorem publish_covered {bytes m out after address dest capacity items p places}
    (covered : Covered bytes m places)
    (valid : NativeHeapGuard14.Valid bytes m places)
    (ran : checkedAllocatePublish bytes m places address dest capacity items = some (p, out, after)) :
    Covered out after (p :: places) := by
  obtain ⟨_, allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  obtain ⟨_, _, _, kept, frame⟩ := NativeHeapGuard14.checked_extend valid ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨_, _⟩, step, rest⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  intro q present
  by_cases inside : footprint p (NativeHeapGuard14.fresh m dest capacity) q
  · exact ⟨p, by simp, _, NativeHeapGuard14.allocate_registered step, inside⟩
  · rw [frame q inside] at present
    obtain ⟨owner, member, r, reg, hit⟩ := covered q present
    exact ⟨owner, List.mem_cons_of_mem _ member, r, (kept owner member).1.trans reg, hit⟩

/-- Drop a vector by clearing its reservation and freeing its registry entry.
The proof derives the complete census and the old owner's retirement from
the actual free. The suffix keeps its existing frontier. -/
theorem clear_free {bytes m places limit p r after}
    (valid : Valid bytes m places limit)
    (reg : registered m p = some r)
    (ran : NativeLoan14.free m p.address p = some after) :
    Valid (NativeNormalize14.clear bytes p r) after
      (NativeCensusRegistry14.without p.address places) limit ∧
      NativeHistory14.Future m after ∧ NativeHistory14.Gone after p ∧
      (Covered bytes m places →
        Covered (NativeNormalize14.clear bytes p r) after
          (NativeCensusRegistry14.without p.address places)) := by
  obtain ⟨⟨a, found, owner, _⟩, vacant, _, frame⟩ := NativeLoan14.free_spec ran
  have member : p ∈ places := owner ▸ valid.exact.slot found
  let kept := NativeCensusRegistry14.without p.address places
  have subset (q : Place) (listed : q ∈ kept) : q ∈ places :=
    (NativeCensusRegistry14.mem_without.mp listed).1
  have regions (q : Place) (listed : q ∈ kept) :
      registered after q = registered m q :=
    NativeHeapGuard14.registered_frame (frame q.address (NativeCensusRegistry14.mem_without.mp listed).2)
  have base : NativeHeapGuard14.Valid bytes m kept :=
    ⟨valid.heap.registry,
      fun q listed => valid.heap.live q (subset q listed),
      fun q hq t ht => valid.heap.separated q (subset q hq) t (subset t ht)⟩
  have guarded := NativeHeapGuard14.preserve (out := NativeNormalize14.clear bytes p r) base
    (NativeRegistry14.free_valid valid.heap.registry ran) regions (by
      intro q listed s registeredOld j hit
      have away := (NativeCensusRegistry14.mem_without.mp listed).2
      have diff : q ≠ p := fun same => away (congrArg Place.address same)
      have separated := valid.heap.separated q (subset q listed) p member diff s r registeredOld reg
      simp [NativeNormalize14.clear, NativeHeapGuard14.footprint_disjoint separated hit])
  have fenced : Fence (NativeNormalize14.clear bytes p r) after kept limit := by
    refine ⟨?_, ?_, fun q listed s rs =>
      valid.fence.bounds q (subset q listed) s ((regions q listed).symm.trans rs)⟩
    · intro j above
      by_cases here : j = p.address
      · exact here.symm ▸ vacant
      · exact (frame j here).trans (valid.fence.memory j above)
    · intro j above
      simp [NativeNormalize14.clear, valid.fence.outside p member r reg above,
        valid.fence.bytes j above]
  obtain ⟨exactly, history, gone⟩ := NativeCensusRegistry14.freed valid.exact valid.heap.registry ran
  refine ⟨⟨guarded, fenced, exactly⟩, history, gone, ?_⟩
  intro covered j present
  have outside : ¬footprint p r j := by
    intro hit
    exact present (by simp [NativeNormalize14.clear, hit])
  obtain ⟨q, listed, s, rs, hit⟩ := covered j (by simpa [NativeNormalize14.clear, outside] using present)
  have away : q.address ≠ p.address := by
    intro same
    cases valid.exact.unique listed member same
    cases Option.some.inj (rs.symm.trans reg)
    exact outside hit
  have keptMember := NativeCensusRegistry14.mem_without.mpr ⟨listed, away⟩
  exact ⟨q, keptMember, s, (regions q keptMember).trans rs, hit⟩

end RegexRel.SourceMatch.Trust.NativeCensus14
