module

public import RegexRel.SourceMatch.Trust.NativeClassUpdate14
public import RegexRel.SourceMatch.Trust.NativeHeapGuard14

/-! The class update consumes its two source owners and adds the returned
owner. Track every unrelated vector by its complete reserved footprint,
including the unused portion of its capacity. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassGuard14

open NativeClassUpdate14 (Candidate Effect Initial Kind Result execute finishCall run select)
open NativeFrame14 (Stack Region)
open NativeSetCall14 (Value)
open NativeLoan14 (Place)
open NativeNormalize14 (Memory footprint registered separate)
open NativeHeapGuard14 (Fits Valid)
open MirIntervalBytes14 (Heap)

variable {k : Kind} {cap : Nat} {f : Region} {s : Stack Value}
  {bytes : Heap} {m : Memory} {pool : List Candidate} {raw : ByteArray} {manifest : String}

private theorem release_frame {m after : Memory} {addr : Nat} {r : NativeLoan14.Pointer}
    (released : NativeLoan14.release m addr r = some after) :
    NativeLoan14.PreservesElsewhere m after addr := by
  cases found : NativeLoan14.locateLoan m addr r with
  | none => simp [NativeLoan14.release, found] at released
  | some a =>
    simp [NativeLoan14.release, found] at released
    subst after
    exact fun _ diff => NativeLoan14.store_elsewhere _ _ _ _ diff

private theorem borrow_counter {m after : Memory} {addr : Nat} {p : Place}
    {r : NativeLoan14.Pointer}
    (borrowed : NativeLoan14.borrow m addr p .shared = some (r, after)) :
    after.nextId = m.nextId := by
  unfold NativeLoan14.borrow at borrowed
  obtain ⟨a, _, remaining⟩ := Option.bind_eq_some_iff.mp borrowed
  split at remaining
  · cases remaining
    rfl
  · simp at remaining

private theorem finish_registry_frame {returned old item sr rr l r merged live out}
    (valid : NativeRegistry14.Valid live)
    (ran : finishCall k cap f returned old item sr rr l r merged live = some out) :
    NativeRegistry14.Valid out.memory ∧
    ∀ q, q ≠ old.address → q ≠ item.address → out.memory.atAddress q = live.atAddress q := by
  unfold finishCall at ran
  obtain ⟨left, releaseLeft, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨both, releaseRight, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dropped, freeLeft, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨value, moved⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases value with
  | shared => simp at ran
  | owned dst =>
    obtain ⟨installed, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨retired, freeRight, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases ran
    have validLeft := NativeRegistry14.release_valid valid releaseLeft
    have validBoth := NativeRegistry14.release_valid validLeft releaseRight
    have validDropped := NativeRegistry14.free_valid validBoth freeLeft
    refine ⟨NativeRegistry14.free_valid validDropped freeRight, ?_⟩
    intro q hOld hItem
    rw [(NativeLoan14.free_spec freeRight).2.2.2 q hItem,
      (NativeLoan14.free_spec freeLeft).2.2.2 q hOld,
      release_frame releaseRight q hItem, release_frame releaseLeft q hOld]

private theorem execute_registry_destination {old item a b c out}
    (valid : NativeRegistry14.Valid m)
    (ran : execute k cap f s old item a b c bytes m = some out) :
    NativeRegistry14.Valid out.memory ∧
    (c.header ≠ old.address → c.header ≠ item.address →
      out.memory.atAddress c.header = some ⟨m.nextId, 0, 0, some (c.slot m.nextId).region, []⟩) := by
  unfold execute at ran
  obtain ⟨⟨l, left⟩, borrowLeft, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨r, both⟩, borrowRight, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst, live⟩, allocated, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, returned, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨merged, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  have validLeft := NativeRegistry14.borrow_valid valid borrowLeft
  have validBoth := NativeRegistry14.borrow_valid validLeft borrowRight
  have validLive := NativeRegistry14.allocate_valid validBoth allocated
  obtain ⟨registry, unchanged⟩ := finish_registry_frame validLive ran
  refine ⟨registry, ?_⟩
  intro hOld hItem
  rw [unchanged c.header hOld hItem]
  have get := (NativeLoan14.locate_sound (NativeHeapGuard14.allocate_locate allocated)).1
  have addr := congrArg Place.address (NativeLoan14.allocate_spec allocated).2.1
  rw [addr] at get
  rw [borrow_counter borrowRight, borrow_counter borrowLeft] at get
  exact get

theorem run_registry {out : Result} (valid : NativeRegistry14.Valid m)
    (ran : run k cap f s pool bytes m = some out) : NativeRegistry14.Valid out.memory := by
  unfold run at ran
  split at ran <;> try contradiction
  obtain ⟨old, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases old with
  | shared => simp at ran
  | owned old =>
    obtain ⟨item, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases item with
    | shared => simp at ran
    | owned item =>
      obtain ⟨sr, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨rr, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      dsimp only at ran
      split at ran <;> try contradiction
      obtain ⟨xs, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨ys, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨c, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      exact (execute_registry_destination valid ran).1

/-- Track the accumulator, the input being dropped, and the owners that
must survive the parser cut. -/
structure Tracking (i : Initial k cap f s bytes m) (survivors : List Place) : Prop where
  heap : Valid bytes m (i.old :: i.item :: survivors)
  distinct : ∀ p ∈ survivors, p ≠ i.old ∧ p ≠ i.item

/-- The full address-table entries and the entire reserved spans of tracked
survivors are preserved. The output owner can be tracked by the next cut. -/
structure Guarded (bytes : Heap) (m : Memory) (survivors : List Place)
    (c : Candidate) (out : Result) : Prop where
  heap : Valid out.bytes out.memory (out.owner :: survivors)
  ownerNotSurvivor : out.owner ∉ survivors
  destination : out.memory.atAddress c.header =
    some ⟨m.nextId, 0, 0, some (c.slot m.nextId).region, []⟩
  allocations : ∀ p ∈ survivors, out.memory.atAddress p.address = m.atAddress p.address
  reads : ∀ p ∈ survivors,
    NativeNormalize14.read out.bytes out.memory p = NativeNormalize14.read bytes m p
  reserved : ∀ p ∈ survivors, ∀ r, registered m p = some r →
    ∀ q, footprint p r q → out.bytes q = bytes q

private theorem old_registered (i : Initial k cap f s bytes m) :
    registered m i.old = some i.oldRegion := by
  simp [registered, NativeLoan14.locate, Initial.old, NativeLoan14.place, i.oldFound, i.oldPayload]

private theorem item_registered (i : Initial k cap f s bytes m) :
    registered m i.item = some i.itemRegion := by
  simp [registered, NativeLoan14.locate, Initial.item, NativeLoan14.place, i.itemFound, i.itemPayload]

private theorem selected_execution (i : Initial k cap f s bytes m) {out : Result}
    (ran : run k cap f s pool bytes m = some out) :
    ∃ c, select pool bytes m i.left i.right (i.leftWords.length + i.rightWords.length) = some c ∧
      execute k cap f s i.old i.item i.left i.right c bytes m = some out := by
  have fromSources : NativeDomain14.apart i.left i.right := i.sourcesApart
  have readOld : NativeDomain14.fetch bytes i.left = some i.leftWords := i.oldBytes
  have readItem : NativeDomain14.fetch bytes i.right = some i.rightWords := i.itemBytes
  have sourceOld : (s (f.base + 9)).value = some (.owned i.old) := by
    rw [i.oldLocal]
    rfl
  have sourceItem : (s (f.base + k.itemOwner)).value = some (.owned i.item) := by
    rw [i.itemLocal]
    rfl
  unfold run at ran
  rw [ite_eq_left i.frame, sourceOld] at ran
  simp only [Bind.bind, Option.bind_some] at ran
  rw [sourceItem] at ran
  simp only [Option.bind_some] at ran
  rw [old_registered i] at ran
  simp only [Option.bind_some] at ran
  rw [item_registered i] at ran
  simp only [Option.bind_some] at ran
  change (if NativeDomain14.apart i.left i.right then
    (do
      let xs ← NativeDomain14.fetch bytes i.left
      let ys ← NativeDomain14.fetch bytes i.right
      let c' ← select pool bytes m i.left i.right (xs.length + ys.length)
      execute k cap f s i.old i.item i.left i.right c' bytes m)
    else none) = _ at ran
  rw [ite_eq_left fromSources, readOld] at ran
  simp only [Bind.bind, Option.bind_some] at ran
  rw [readItem] at ran
  simp only [Option.bind_some] at ran
  exact Option.bind_eq_some_iff.mp ran

theorem run_destination (i : Initial k cap f s bytes m) {c : Candidate} {out : Result}
    (valid : NativeRegistry14.Valid m)
    (picked : select pool bytes m i.left i.right (i.leftWords.length + i.rightWords.length) = some c)
    (ran : run k cap f s pool bytes m = some out) :
    out.memory.atAddress c.header = some ⟨m.nextId, 0, 0, some (c.slot m.nextId).region, []⟩ := by
  obtain ⟨selected, selection, executed⟩ := selected_execution i ran
  rw [picked] at selection
  cases selection
  obtain ⟨_, apartOld, apartItem, _⟩ := NativeClassUpdate14.select_available picked
  have distinct {a b : NativeDomain14.Slot} (apart : NativeDomain14.apart a b) :
      b.place.header ≠ a.place.header := by
    have h := apart.2.1
    unfold NativeBinary14.disjoint at h
    omega
  exact (execute_registry_destination valid executed).2 (distinct apartOld) (distinct apartItem)

private theorem outside_slot {c : Candidate} {id q : Nat}
    (outside : ¬ footprint ⟨c.header,id,0⟩ (c.slot id).region q) :
    NativeClassUpdate14.outside (c.slot id) q := by
  simp only [footprint, Candidate.slot, NativeClassUpdate14.outside] at outside ⊢
  omega

/-- Transport the incoming heap invariant using the effects of this native
cut. The candidate avoids each surviving owner before its publication. -/
theorem preserve {im : NativeClassUpdate14.Input raw manifest}
    {i : Initial k cap f s bytes m} {survivors : List Place} {c : Candidate} {out : Result}
    (tracking : Tracking i survivors) (fits : Fits m survivors c.header c.data c.capacity)
    (effect : Effect im i c out)
    (picked : select pool bytes m i.left i.right (i.leftWords.length + i.rightWords.length) = some c)
    (ran : run k cap f s pool bytes m = some out) : Guarded bytes m survivors c out := by
  have registry := run_registry tracking.heap.registry ran
  have destination := run_destination i tracking.heap.registry picked ran
  have keep : ∀ p ∈ survivors, p ∈ i.old :: i.item :: survivors := by
    intro p member
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)
  let dst := (c.slot m.nextId).region
  have outputApart : ∀ p ∈ survivors, ∀ r, registered m p = some r →
      separate out.owner p dst r := by
    intro p mem r reg
    obtain ⟨a, found, _⟩ := NativeHeapGuard14.locate_registered reg
    obtain ⟨slot, placeEq⟩ := NativeLoan14.locate_sound found
    have older := NativeRegistry14.id_lt_nextId tracking.heap.registry slot
    have pId : a.id = p.id := congrArg Place.id placeEq
    rw [effect.owner]
    refine ⟨?_, ?_⟩
    · change m.nextId ≠ p.id
      omega
    · exact fits p mem r reg
  have ownerNotSurvivor : out.owner ∉ survivors := by
    intro mem
    obtain ⟨r, _, reg, _⟩ := tracking.heap.live out.owner (keep out.owner mem)
    exact (outputApart out.owner mem r reg).1 rfl
  have oldApart : ∀ p ∈ survivors, ∀ r, registered m p = some r →
      separate i.old p i.oldRegion r := by
    intro p mem r reg
    exact tracking.heap.separated i.old (by simp) p (keep p mem)
      (Ne.symm (tracking.distinct p mem).1) _ _ (old_registered i) reg
  have itemApart : ∀ p ∈ survivors, ∀ r, registered m p = some r →
      separate i.item p i.itemRegion r := by
    intro p mem r reg
    exact tracking.heap.separated i.item (by simp) p (keep p mem)
      (Ne.symm (tracking.distinct p mem).2) _ _ (item_registered i) reg
  have allocations : ∀ p ∈ survivors, out.memory.atAddress p.address = m.atAddress p.address := by
    intro p mem
    obtain ⟨r, _, reg, _⟩ := tracking.heap.live p (keep p mem)
    apply effect.memoryFrame
    · simpa only [effect.owner] using NativeNormalize14.separate_headers (outputApart p mem r reg)
    · exact NativeNormalize14.separate_headers (oldApart p mem r reg)
    · exact NativeNormalize14.separate_headers (itemApart p mem r reg)
  have regions : ∀ p ∈ survivors, registered out.memory p = registered m p :=
    fun p mem => NativeHeapGuard14.registered_frame (allocations p mem)
  have reserved : ∀ p ∈ survivors, ∀ r, registered m p = some r →
      ∀ q, footprint p r q → out.bytes q = bytes q := by
    intro p mem r reg q inside
    have offDst := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm (outputApart p mem r reg)) inside
    rw [effect.owner] at offDst
    have offOld := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm (oldApart p mem r reg)) inside
    have offItem := NativeHeapGuard14.footprint_disjoint
      (NativeHeapGuard14.separate_symm (itemApart p mem r reg)) inside
    exact effect.bytesFrame q (outside_slot offDst) offOld offItem
  have survivorRead : ∀ p ∈ survivors, ∃ r xs, registered m p = some r ∧
      NativeSet14.read bytes r (NativeNormalize14.view p) = some xs ∧
      NativeSet14.read out.bytes r (NativeNormalize14.view p) = some xs := by
    intro p mem
    obtain ⟨r, xs, reg, load⟩ := tracking.heap.live p (keep p mem)
    exact ⟨r, xs, reg, load, NativeHeapGuard14.read_frame load (reserved p mem r reg)⟩
  have reads : ∀ p ∈ survivors,
      NativeNormalize14.read out.bytes out.memory p = NativeNormalize14.read bytes m p := by
    intro p mem
    obtain ⟨r, xs, reg, load, loadOut⟩ := survivorRead p mem
    simp [NativeNormalize14.read, regions p mem, reg, load, loadOut]
  have outputRegion : registered out.memory out.owner = some dst := effect.registered
  refine ⟨⟨registry, ?_, ?_⟩, ownerNotSurvivor, destination, allocations, reads, reserved⟩
  · intro p mem
    rcases List.mem_cons.mp mem with same | survivor
    · subst p
      obtain ⟨xs, load, _⟩ := effect.decoded
      exact ⟨dst, xs, outputRegion, by simpa [NativeNormalize14.read, outputRegion] using load⟩
    · obtain ⟨r, xs, reg, _, load⟩ := survivorRead p survivor
      exact ⟨r, xs, (regions p survivor).trans reg, load⟩
  · intro p hp q hq diff r t rp tq
    rcases List.mem_cons.mp hp with same | hp
    · subst p
      have hq := (List.mem_cons.mp hq).resolve_left (Ne.symm diff)
      have eq := Option.some.inj (outputRegion.symm.trans rp)
      subst r
      exact outputApart q hq t ((regions q hq).symm.trans tq)
    · rcases List.mem_cons.mp hq with same | hq
      · subst q
        have eq := Option.some.inj (outputRegion.symm.trans tq)
        subst t
        exact NativeHeapGuard14.separate_symm (outputApart p hp r ((regions p hp).symm.trans rp))
      · exact tracking.heap.separated p (keep p hp) q (keep q hq) diff r t
          ((regions p hp).symm.trans rp) ((regions q hq).symm.trans tq)

theorem succeeds (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f s bytes m) {survivors : List Place} {c : Candidate}
    (tracking : Tracking i survivors) (fits : Fits m survivors c.header c.data c.capacity)
    (picked : NativeClassUpdate14.select pool bytes m i.left i.right
      (i.leftWords.length + i.rightWords.length) = some c) :
    ∃ out, NativeClassUpdate14.run k cap f s pool bytes m = some out ∧
      Effect im i c out ∧ Guarded bytes m survivors c out := by
  obtain ⟨out, ran, effect⟩ := NativeClassUpdate14.succeeds im i picked
  exact ⟨out, ran, effect, preserve tracking fits effect picked ran⟩

/-- Keep only candidates that reserve no bytes in the tracked survivors. -/
def fittingPool (m : Memory) (survivors : List Place) (pool : List Candidate) : List Candidate :=
  pool.filter fun c => NativeHeapGuard14.fitsCheck m survivors c.header c.data c.capacity

def checkedRun (k : Kind) (cap : Nat) (f : Region) (s : Stack Value) (survivors : List Place)
    (pool : List Candidate) (bytes : Heap) (m : Memory) : Option Result :=
  NativeClassUpdate14.run k cap f s (fittingPool m survivors pool) bytes m

/-- Every successful checked run preserves the tracked heap and has the
effects of the selected, geometrically safe candidate. -/
theorem checked_preserves (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f s bytes m) {survivors : List Place} {out : Result}
    (tracking : Tracking i survivors)
    (ran : checkedRun k cap f s survivors pool bytes m = some out) :
    ∃ c ∈ pool, Effect im i c out ∧ Guarded bytes m survivors c out := by
  obtain ⟨c, picked, _⟩ := selected_execution i ran
  have member := List.mem_of_find?_eq_some picked
  obtain ⟨inPool, safe⟩ := List.mem_filter.mp member
  obtain ⟨out', ran', effect, guarded⟩ :=
    succeeds im i tracking (NativeHeapGuard14.fitsCheck_iff.mp safe) picked
  have eq := Option.some.inj (ran'.symm.trans ran)
  subst out'
  exact ⟨c, inPool, effect, guarded⟩

theorem checked_succeeds (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f s bytes m) {survivors : List Place}
    (tracking : Tracking i survivors)
    (space : ∃ c ∈ pool, Fits m survivors c.header c.data c.capacity ∧
      c.available bytes m i.left i.right (i.leftWords.length + i.rightWords.length)) :
    ∃ c ∈ pool, ∃ out, checkedRun k cap f s survivors pool bytes m = some out ∧
      Effect im i c out ∧ Guarded bytes m survivors c out := by
  have space' : ∃ c ∈ fittingPool m survivors pool,
      c.available bytes m i.left i.right (i.leftWords.length + i.rightWords.length) := by
    obtain ⟨c, mem, fits, available⟩ := space
    exact ⟨c, List.mem_filter.mpr ⟨mem, NativeHeapGuard14.fitsCheck_iff.mpr fits⟩, available⟩
  obtain ⟨c, mem, picked⟩ := NativeClassUpdate14.select_of_available space'
  obtain ⟨inPool, safe⟩ := List.mem_filter.mp mem
  obtain ⟨out, ran, effect, guarded⟩ :=
    succeeds im i tracking (NativeHeapGuard14.fitsCheck_iff.mp safe) picked
  exact ⟨c, inPool, out, ran, effect, guarded⟩

end RegexRel.SourceMatch.Trust.NativeClassGuard14
