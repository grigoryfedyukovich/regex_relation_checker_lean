module

public import RegexRel.SourceMatch.Trust.NativeNormalize14
public import RegexRel.SourceMatch.Trust.NativeRegistry14

/-! Initialized vectors are tracked by their current places in one allocation
registry and on one byte heap. The reserved footprint includes spare capacity.
Only the header and the initialized prefix need to contain bytes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeHeapGuard14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)
open NativeLoan14 (Allocation Place allocate locate)
open NativeNormalize14 (Memory view registered disjoint separate footprint)
open NativeSet14 (Region)

/-- The named places resolve to live regions with decodable Vec headers and
payloads. Distinct named owners reserve disjoint header and capacity spans. -/
structure Valid (bytes : Heap) (m : Memory) (places : List Place) : Prop where
  registry : NativeRegistry14.Valid m
  live : ∀ p ∈ places, ∃ r xs, registered m p = some r ∧
    NativeSet14.read bytes r (view p) = some xs
  separated : ∀ p ∈ places, ∀ q ∈ places, p ≠ q →
    ∀ r s, registered m p = some r → registered m q = some s → separate p q r s

theorem empty (bytes : Heap) : Valid bytes NativeLoan14.empty [] := by
  exact ⟨NativeRegistry14.empty_valid, by simp, by simp⟩

theorem live_read {bytes m places p} (valid : Valid bytes m places) (mem : p ∈ places) :
    ∃ r xs, registered m p = some r ∧ NativeSet14.current r (view p) ∧
      NativeNormalize14.read bytes m p = some xs := by
  obtain ⟨r, xs, reg, loaded⟩ := valid.live p mem
  exact ⟨r, xs, reg, (NativeSet14.read_spec loaded).1, by
    simp [NativeNormalize14.read, reg, loaded]⟩

theorem locate_registered {m p r} (reg : registered m p = some r) :
    ∃ a, locate m p.address p = some a ∧ a.payload = some r := by
  exact Option.bind_eq_some_iff.mp reg

theorem registered_frame {m after p} (frame : after.atAddress p.address = m.atAddress p.address) :
    registered after p = registered m p := by
  simp [registered, locate, frame]

theorem separate_symm {p q r s} (apart : separate p q r s) : separate q p s r := by
  obtain ⟨id, hh, hd, dh, dd⟩ := apart
  refine ⟨Ne.symm id, ?_, ?_, ?_, ?_⟩ <;> unfold disjoint at * <;> omega

theorem footprint_disjoint {p q r s addr} (apart : separate p q r s)
    (inside : footprint p r addr) : ¬ footprint q s addr := by
  obtain ⟨_, hh, hd, dh, dd⟩ := apart
  unfold footprint at inside ⊢
  unfold disjoint at hh hd dh dd
  omega

/-- Agreement on reserved bytes preserves a successful header and payload read. -/
theorem read_frame {bytes out p r xs}
    (decoded : NativeSet14.read bytes r (view p) = some xs)
    (agree : ∀ q, footprint p r q → out q = bytes q) :
    NativeSet14.read out r (view p) = some xs := by
  obtain ⟨current, header, legal, payload⟩ := NativeSet14.read_spec decoded
  have header' : VecHeader14.read out p.address = some (NativeSet14.descriptor r xs.length) := by
    unfold VecHeader14.read at *
    rw [VecPayload14.read_bytes_congr out bytes p.address 24 (fun q lo hi => agree q (Or.inl ⟨lo, hi⟩))]
    exact header
  have len : xs.length ≤ r.capacity := legal.1
  have payload' := (VecPayload14.read_congr out bytes r.data xs.length (by
    intro q lo hi
    exact agree q (Or.inr ⟨lo, by omega⟩))).trans payload
  change VecHeader14.read out (view p).header = some (NativeSet14.descriptor r xs.length) at header'
  simp [NativeSet14.read, current, header', NativeSet14.descriptor, payload']

theorem publish_frame {bytes out p r xs} (published : NativeSet14.publish bytes r (view p) xs = some out)
    {q : Nat} (outside : ¬ footprint p r q) : out q = bytes q := by
  have cap : xs.length ≤ r.capacity :=
    (NativeSet14.read_spec (NativeSet14.published published)).2.2.1.1
  apply NativeSet14.frame published q
  · change q < p.address ∨ p.address + 24 ≤ q
    unfold footprint at outside
    omega
  · unfold footprint at outside
    omega

/-- Transport the invariant when a registry step keeps the tracked regions
and a heap step preserves their reserved bytes. -/
theorem preserve {bytes out m after places} (valid : Valid bytes m places)
    (registry : NativeRegistry14.Valid after)
    (regions : ∀ p ∈ places, registered after p = registered m p)
    (agree : ∀ p ∈ places, ∀ r, registered m p = some r →
      ∀ q, footprint p r q → out q = bytes q) : Valid out after places := by
  refine ⟨registry, ?_, ?_⟩
  · intro p member
    obtain ⟨r, xs, reg, decoded⟩ := valid.live p member
    exact ⟨r, xs, (regions p member).trans reg, read_frame decoded (agree p member r reg)⟩
  · intro p hp q hq diff r s rp sq
    exact valid.separated p hp q hq diff r s
      ((regions p hp).symm.trans rp) ((regions q hq).symm.trans sq)

def fresh (m : Memory) (data capacity : Nat) : Region := ⟨m.nextId, 0, data, capacity, true⟩

/-- Reserve a new address/identity and encode an initialized Vec on the existing heap. -/
def allocatePublish (bytes : Heap) (m : Memory) (address data capacity : Nat)
    (items : List WordInterval) : Option (Place × Heap × Memory) := do
  let r := fresh m data capacity
  let (p, after) ← allocate m address r
  let out ← NativeSet14.publish bytes r (view p) items
  return (p, out, after)

/-- Geometric separation of two complete vector footprints. -/
def Apart (p : Place) (r : Region) (q : Place) (s : Region) : Prop :=
    disjoint p.address 24 q.address 24 ∧
    disjoint p.address 24 s.data (8 * s.capacity) ∧
    disjoint r.data (8 * r.capacity) q.address 24 ∧
    disjoint r.data (8 * r.capacity) s.data (8 * s.capacity)

instance (p : Place) (r : Region) (q : Place) (s : Region) : Decidable (Apart p r q s) := by
  unfold Apart
  infer_instance

/-- A proposed new footprint avoids all owners already tracked on the heap. -/
def Fits (m : Memory) (places : List Place) (address data capacity : Nat) : Prop :=
  ∀ p ∈ places, ∀ r, registered m p = some r →
    Apart ⟨address, m.nextId, 0⟩ (fresh m data capacity) p r

def fitsCheck (m : Memory) (places : List Place) (address data capacity : Nat) : Bool :=
  places.all fun p =>
    match registered m p with
    | none => true
    | some r => decide (Apart ⟨address, m.nextId, 0⟩ (fresh m data capacity) p r)

theorem fitsCheck_iff {m : Memory} {places : List Place} {address data capacity : Nat} :
    fitsCheck m places address data capacity = true ↔ Fits m places address data capacity := by
  unfold fitsCheck Fits
  rw [List.all_eq_true]
  constructor
  · intro check p member r reg
    simpa [reg] using check p member
  · intro fits p member
    cases reg : registered m p with
    | none => rfl
    | some r => simpa [reg] using fits p member r reg

/-- Check complete capacity spans before either reserving an identity or
publishing bytes. Byte vacancy alone cannot identify another vector's spare capacity. -/
def checkedAllocatePublish (bytes : Heap) (m : Memory) (places : List Place)
    (address data capacity : Nat) (items : List WordInterval) : Option (Place × Heap × Memory) :=
  if fitsCheck m places address data capacity then
    allocatePublish bytes m address data capacity items
  else none

theorem checked_allocatePublish_spec {bytes m places address data capacity items p out after}
    (ran : checkedAllocatePublish bytes m places address data capacity items = some (p, out, after)) :
    Fits m places address data capacity ∧
      allocatePublish bytes m address data capacity items = some (p, out, after) := by
  unfold checkedAllocatePublish at ran
  split at ran
  · exact ⟨fitsCheck_iff.mp (by assumption), ran⟩
  · contradiction

theorem allocate_exact {m : Memory} {address : Nat} {r : Region}
    (vacant : m.atAddress address = none) :
    allocate m address r = some (⟨address, m.nextId, 0⟩,
      {NativeLoan14.store m address (some ⟨m.nextId, 0, 0, some r, []⟩)
        with nextId := m.nextId + 1}) := by
  simp [allocate, vacant, NativeLoan14.place]

theorem allocate_locate {m after : Memory} {address : Nat} {p : Place} {r : Region}
    (allocated : allocate m address r = some (p, after)) :
    locate after p.address p = some ⟨m.nextId, 0, 0, some r, []⟩ := by
  have vacant := (NativeLoan14.allocate_spec allocated).1
  rw [allocate_exact vacant] at allocated
  cases allocated
  simp [locate, NativeLoan14.store, NativeLoan14.place]

theorem allocate_registered {m after : Memory} {address : Nat} {p : Place} {r : Region}
    (allocated : allocate m address r = some (p, after)) : registered after p = some r := by
  simp [registered, allocate_locate allocated]

theorem extend {bytes m places address data capacity items p out after}
    (valid : Valid bytes m places) (fits : Fits m places address data capacity)
    (ran : allocatePublish bytes m address data capacity items = some (p, out, after)) :
    Valid out after (p :: places) ∧
      locate after p.address p = some ⟨m.nextId, 0, 0, some (fresh m data capacity), []⟩ ∧
      NativeNormalize14.read out after p = some items ∧
      (∀ q ∈ places, registered after q = registered m q ∧
        NativeNormalize14.read out after q = NativeNormalize14.read bytes m q) ∧
      ∀ q, ¬ footprint p (fresh m data capacity) q → out q = bytes q := by
  unfold allocatePublish at ran
  obtain ⟨⟨p', after'⟩, allocated, tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨out', published, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  obtain ⟨vacant, pEq, _, _, elsewhere⟩ := NativeLoan14.allocate_spec allocated
  let r := fresh m data capacity
  have here : registered after p = some r := allocate_registered allocated
  have decoded : NativeSet14.read out r (view p) = some items := NativeSet14.published published
  have frame : ∀ q, ¬ footprint p r q → out q = bytes q := fun _ => publish_frame published
  have apart : ∀ q ∈ places, ∀ s, registered m q = some s → separate p q r s := by
    intro q member s reg
    obtain ⟨a, located, _⟩ := locate_registered reg
    obtain ⟨slot, placeEq⟩ := NativeLoan14.locate_sound located
    have older := NativeRegistry14.id_lt_nextId valid.registry slot
    have qId : a.id = q.id := congrArg Place.id placeEq
    refine ⟨?_, ?_⟩
    · rw [pEq]
      change m.nextId ≠ q.id
      omega
    · simpa only [pEq, Apart, r] using fits q member s reg
  have regions : ∀ q ∈ places, registered after q = registered m q := by
    intro q member
    obtain ⟨s, _, reg, _⟩ := valid.live q member
    apply registered_frame
    apply elsewhere
    simpa only [pEq] using NativeNormalize14.separate_headers (apart q member s reg)
  have agree : ∀ q ∈ places, ∀ s, registered m q = some s →
      ∀ addr, footprint q s addr → out addr = bytes addr := by
    intro q member s reg addr hit
    exact frame addr (footprint_disjoint (separate_symm (apart q member s reg)) hit)
  have kept := preserve valid (NativeRegistry14.allocate_valid valid.registry allocated) regions agree
  have preserved : ∀ q ∈ places, registered after q = registered m q ∧
      NativeNormalize14.read out after q = NativeNormalize14.read bytes m q := by
    intro q member
    obtain ⟨s, ys, reg, read⟩ := valid.live q member
    have read' := read_frame read (agree q member s reg)
    exact ⟨regions q member, by simp [NativeNormalize14.read, regions q member, reg, read, read']⟩
  refine ⟨⟨kept.registry, ?_, ?_⟩, allocate_locate allocated,
    by simp [NativeNormalize14.read, here, decoded], preserved, frame⟩
  · intro q mem
    rcases List.mem_cons.mp mem with eq | old
    · subst q
      exact ⟨r, items, here, decoded⟩
    · exact kept.live q old
  · intro x hx y hy diff xr yr xreg yreg
    rcases List.mem_cons.mp hx with eq | oldX
    · subst x
      have oldY : y ∈ places := (List.mem_cons.mp hy).resolve_left (Ne.symm diff)
      have eq : r = xr := Option.some.inj (here.symm.trans xreg)
      subst xr
      exact apart y oldY yr ((regions y oldY).symm.trans yreg)
    · rcases List.mem_cons.mp hy with eq | oldY
      · subst y
        have eq : r = yr := Option.some.inj (here.symm.trans yreg)
        subst yr
        exact separate_symm (apart x oldX xr ((regions x oldX).symm.trans xreg))
      · exact kept.separated x oldX y oldY diff xr yr xreg yreg

theorem extend_ready {bytes m places address data capacity items}
    (valid : Valid bytes m places) (fits : Fits m places address data capacity)
    (vacant : m.atAddress address = none)
    (ready : NativeSet14.Ready bytes (fresh m data capacity)
      (view ⟨address, m.nextId, 0⟩) items.length) :
    ∃ p out after, allocatePublish bytes m address data capacity items = some (p, out, after) ∧
      Valid out after (p :: places) ∧ NativeNormalize14.read out after p = some items := by
  have succeeds : ∃ result, allocatePublish bytes m address data capacity items = some result := by
    unfold allocatePublish
    simp only [allocate_exact vacant]
    let p : Place := ⟨address, m.nextId, 0⟩
    let r := fresh m data capacity
    let out := NativeSet14.install bytes r (view p) items
    let after := {NativeLoan14.store m address (some ⟨m.nextId, 0, 0, some r, []⟩)
      with nextId := m.nextId + 1}
    exact ⟨(p, out, after), by simp [NativeSet14.publish_exact ready, p, r, out, after]⟩
  obtain ⟨⟨p, out, after⟩, ran⟩ := succeeds
  have post := extend valid fits ran
  exact ⟨p, out, after, ran, post.1, post.2.2.1⟩

theorem checked_extend {bytes m places address data capacity items p out after}
    (valid : Valid bytes m places)
    (ran : checkedAllocatePublish bytes m places address data capacity items = some (p, out, after)) :
    Valid out after (p :: places) ∧
      locate after p.address p = some ⟨m.nextId, 0, 0, some (fresh m data capacity), []⟩ ∧
      NativeNormalize14.read out after p = some items ∧
      (∀ q ∈ places, registered after q = registered m q ∧
        NativeNormalize14.read out after q = NativeNormalize14.read bytes m q) ∧
      ∀ q, ¬ footprint p (fresh m data capacity) q → out q = bytes q := by
  obtain ⟨fits, allocated⟩ := checked_allocatePublish_spec ran
  exact extend valid fits allocated

theorem checked_extend_ready {bytes m places address data capacity items}
    (valid : Valid bytes m places) (fits : Fits m places address data capacity)
    (vacant : m.atAddress address = none)
    (ready : NativeSet14.Ready bytes (fresh m data capacity)
      (view ⟨address, m.nextId, 0⟩) items.length) :
    ∃ p out after, checkedAllocatePublish bytes m places address data capacity items = some (p, out, after) ∧
      Valid out after (p :: places) ∧ NativeNormalize14.read out after p = some items := by
  obtain ⟨p, out, after, ran, post, readable⟩ := extend_ready valid fits vacant ready
  exact ⟨p, out, after, by simp [checkedAllocatePublish, fitsCheck_iff.mpr fits, ran], post, readable⟩

end RegexRel.SourceMatch.Trust.NativeHeapGuard14
