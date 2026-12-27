module

public import RegexRel.SourceMatch.Trust.NativeClassEntry14
public import RegexRel.SourceMatch.Trust.NativeClassCost14
public import RegexRel.SourceMatch.Trust.NativeSuffix14
public import RegexRel.SourceMatch.Trust.NativeConstruct14

/-! The bb9 call installs the empty vector at local 9 in the caller's frame.
The zero-capacity vector uses the dangling data address of the native
empty constructor. Only its header is reserved in the caller's suffix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassBoot14

open NativeFrame14 (Stack Region Cell setCell)
open NativeSetCall14 (Value)
open NativeLoan14 (Place allocate)
open NativeNormalize14 (Memory view footprint registered)
open NativeHeapGuard14 (Valid Fits fresh)
open NativeSuffix14 (Fence Space header endAddress)
open NativeClassUpdate14 (Kind)
open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)

structure Input (rows : List String) where
  emptyCall : MirCharsetEmptyCall14.Image rows
  callRow : rows[57492-1]? = some
    "        _9 = CharSet::empty() -> [return: bb10, unwind unreachable];"

def load (rows : List String) : Option (Input rows) := do
  let call ← MirCharsetEmptyCall14.load rows
  if eq : rows[57492-1]? = some
    "        _9 = CharSet::empty() -> [return: bb10, unwind unreachable];"
  then some ⟨call, eq⟩ else none

structure ReadyFrame (cap : Nat) (f : Region) (s : Stack Value) : Prop where
  within : f.within cap
  slots : 95 ≤ f.slots
  acc : s (f.base+9) = .vacant
  branch : ∀ k : Kind, ∀ j ∈ [k.itemOwner, k.site.dst, k.site.left, k.site.right],
    s (f.base+j) = .vacant

def cell (m : Memory) : MirCharsetEmptyCall14.Memory WordInterval :=
  ⟨m.nextId, 0, 0, none, []⟩

/-- The typed empty call increments the epoch in its vacant caller cell.
The fresh registry identity starts at epoch zero. Their encoded headers
are identical because the descriptor depends on the pointer and lengths. -/
def constructorView (m : Memory) (index : Nat) : NativeSet14.View :=
  ⟨header index, m.nextId, 1⟩

structure Result where
  owner : Place
  bytes : Heap
  memory : Memory
  stack : Stack Value
  next : Nat

def run (cap : Nat) (f : Region) (s : Stack Value) (bytes : Heap) (m : Memory)
    (index : Nat) : Option Result := do
  let (p, after) ← allocate m (header index) (fresh m 4 0)
  let out ← NativeConstruct14.emptySet bytes (cell m) (constructorView m index)
  let stack ← NativeFrame14.init cap f s 9 (.owned p)
  return ⟨p, out, after, stack, 10⟩

variable {cap : Nat} {f : Region} {s : Stack Value} {bytes : Heap} {m : Memory}
  {kept : List Place} {limit index : Nat}

private theorem frame_ready (frame : ReadyFrame cap f s) (p : Place) :
    NativeFrame14.init cap f s 9 (.owned p) =
      some (setCell s (f.base+9) (.initialized (.owned p))) := by
  have slots := frame.slots
  rw [NativeFrame14.init, NativeFrame14.locate_of_within frame.within (by omega)]
  simp [frame.acc, Cell.value]

private theorem idle (frame : ReadyFrame cap f s) (p : Place) (after : Memory) :
    NativeClassLocals14.Idle cap f (setCell s (f.base+9) (.initialized (.owned p))) after p := by
  refine ⟨frame.within, frame.slots, by simp [setCell], ?_, ?_, ?_, ?_⟩
  all_goals
    intro k
    have source := frame.branch k _ (by simp : k.itemOwner ∈ _)
    have ret := frame.branch k _ (by simp : k.site.dst ∈ _)
    have left := frame.branch k _ (by simp : k.site.left ∈ _)
    have right := frame.branch k _ (by simp : k.site.right ∈ _)
    cases k <;> simp [setCell, Kind.itemOwner, Kind.site, Cell.value,
      NativeClassLocals14.deadCell] at source ret left right ⊢ <;> simp [source, ret, left, right]

private theorem ready (fence : Fence bytes m kept limit) (room : Space limit index 0) :
    NativeSet14.Ready bytes (fresh m 4 0) (view ⟨header index, m.nextId,0⟩) 0 := by
  have pos := room.positive
  have endBound := room.endpoint
  refine ⟨by simp [NativeSet14.current, fresh, view], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < 8 * index
    omega
  · change (8 * index) % 8 = 0
    omega
  · unfold endAddress NativeSuffix14.data at endBound
    exact endBound
  · change (VecHeader14.Header.mk 0 4 0).legal
    decide
  · rw [VecPayload14.vacant_iff]
    exact fun q _ => fence.bytes (header index + q) (by have above := room.above; omega)
  · rw [VecPayload14.vacant_iff]
    omega

private theorem constructor_publish
    (ready : NativeSet14.Ready bytes (fresh m 4 0) (view ⟨header index, m.nextId,0⟩) 0) :
    NativeConstruct14.emptySet bytes (cell m) (constructorView m index) =
      NativeSet14.publish bytes (fresh m 4 0) (view ⟨header index, m.nextId,0⟩) [] := by
  have ready' : NativeSet14.Ready bytes (NativeConstruct14.emptyRegion (cell m))
      (constructorView m index) 0 := by
    exact ⟨by simp [NativeSet14.current, NativeConstruct14.emptyRegion, cell, constructorView],
      ready.2⟩
  unfold NativeConstruct14.emptySet
  rw [MirCharsetEmptyCall14.empty_exact (cell m) rfl rfl]
  change NativeSet14.publish _ (NativeConstruct14.emptyRegion (cell m)) _ [] = _
  rw [NativeSet14.publish_exact (xs := []) ready', NativeSet14.publish_exact (xs := []) ready]
  rfl

structure Returned (cap : Nat) (f : Region) (s : Stack Value) (bytes : Heap) (m : Memory)
    (kept : List Place) (index : Nat) (out : Result) : Prop where
  loop : NativeClassEntry14.Loop cap f out.stack out.bytes out.memory out.owner kept
  fence : Fence out.bytes out.memory (out.owner :: kept) (endAddress index 0)
  physical : NativeClassCost14.physical out.bytes out.memory out.owner = some ⟨[], 0⟩
  freshOwner : out.owner = ⟨header index, m.nextId, 0⟩
  nextId : out.memory.nextId = m.nextId + 1
  future : NativeHistory14.Future m out.memory
  next : out.next = 10
  locals : ∀ q, q ≠ f.base+9 → out.stack q = s q
  survivingAllocations : ∀ p ∈ kept, out.memory.atAddress p.address = m.atAddress p.address
  survivingReads : ∀ p ∈ kept, NativeNormalize14.read out.bytes out.memory p =
    NativeNormalize14.read bytes m p

theorem succeeds (frame : ReadyFrame cap f s) (valid : Valid bytes m kept)
    (fence : Fence bytes m kept limit) (room : Space limit index 0) :
    ∃ out, run cap f s bytes m index = some out ∧ Returned cap f s bytes m kept index out := by
  let p : Place := ⟨header index, m.nextId, 0⟩
  let r := fresh m 4 0
  let t := setCell s (f.base+9) (.initialized (.owned p))
  let after := {NativeLoan14.store m p.address (some ⟨m.nextId, 0, 0, some r, []⟩)
    with nextId := m.nextId + 1}
  let out := NativeSet14.install bytes r (view p) []
  have allocated : allocate m (header index) r = some (p, after) :=
    NativeHeapGuard14.allocate_exact (fence.memory _ room.above)
  have pub : NativeSet14.publish bytes r (view p) [] = some out :=
    NativeSet14.publish_exact (ready fence room)
  have made : NativeHeapGuard14.allocatePublish bytes m (header index) 4 0 [] =
      some (p, out, after) := by simp [NativeHeapGuard14.allocatePublish, allocated, pub, r]
  have fits : Fits m kept (header index) 4 0 := by
    intro q mem reg found
    obtain ⟨h, d⟩ := fence.bounds q mem reg found
    have above := room.above
    change NativeNormalize14.disjoint (header index) 24 q.address 24 ∧
      NativeNormalize14.disjoint (header index) 24 reg.data (8 * reg.capacity) ∧
      NativeNormalize14.disjoint 4 0 q.address 24 ∧
      NativeNormalize14.disjoint 4 0 reg.data (8 * reg.capacity)
    unfold NativeNormalize14.disjoint
    omega
  obtain ⟨heap, located, read, survive, bytesFrame⟩ := NativeHeapGuard14.extend valid fits made
  have loc := (NativeLoan14.allocate_spec allocated).2.2.2.2
  have reg : registered after p = some r := NativeHeapGuard14.allocate_registered allocated
  have advanced : Fence out after (p :: kept) (endAddress index 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q above
      rw [loc q (by have h := room.header_lt_end; omega)]
      exact fence.memory q (room.forward.trans above)
    · intro q above
      rw [bytesFrame q]
      · exact fence.bytes q (room.forward.trans above)
      · simp only [footprint, p, fresh, endAddress, NativeSuffix14.data] at above ⊢
        omega
    · intro q mem rr found
      rcases List.mem_cons.mp mem with this | old
      · subst q
        have eq := Option.some.inj (reg.symm.trans found)
        subst rr
        simp only [p, r, fresh, endAddress, NativeSuffix14.data]
        omega
      · obtain ⟨h, d⟩ := fence.bounds q old rr ((survive q old).1.symm.trans found)
        exact ⟨h.trans room.forward, d.trans room.forward⟩
  have freshOwner : p ∉ kept := by
    intro mem
    obtain ⟨r', _, got, _⟩ := valid.live p mem
    obtain ⟨a, found, _⟩ := NativeHeapGuard14.locate_registered got
    obtain ⟨slot, eq⟩ := NativeLoan14.locate_sound found
    have prior := NativeRegistry14.id_lt_nextId valid.registry slot
    have id := congrArg Place.id eq
    change a.id = m.nextId at id
    omega
  refine ⟨⟨p, out, after, t, 10⟩, ?_,
    ⟨⟨heap, freshOwner, ⟨_, located, rfl⟩, idle frame p after⟩, advanced,
      NativeClassCost14.physical_eq reg read, rfl, rfl, NativeHistory14.allocated allocated,
      rfl, ?_, ?_, fun q mem => (survive q mem).2⟩⟩
  · have empty := (constructor_publish (ready fence room)).trans pub
    unfold run
    rw [allocated]
    simp only [Bind.bind, Option.bind_some]
    rw [empty, Option.bind_some, frame_ready frame p]
    rfl
  · intro q diff
    simp [t, setCell, diff]
  · intro q mem
    obtain ⟨qr, _, got, _⟩ := valid.live q mem
    have head := (fence.bounds q mem qr got).1
    have above := room.above
    exact loc q.address (by omega)

/-- Bind the typed no-argument call to the captured bb9 call and the
captured Vec::new/CharSet aggregate body. -/
theorem pinned_call {rows : List String} (im : Input rows) (m : Memory)
    (locals : MirCharsetEmptyCall14.Locals) (vacant : locals 9 = none) :
    MirCursorAdmission14.BoundTemplate rows MirCharsetEmptyCall14.emptyTemplate ∧
    PublicPin.Bound PublicPin.pin57282 rows ∧
    MirSourceCall14.Call MirCharsetEmptyCall14.copyable MirCharsetEmptyCall14.EmptyReturn
      (cell m) locals [] 9 (MirCharsetEmptyCall14.freshVec (cell m))
      (MirFrame14.put locals 9 (some (MirCharsetEmptyCall14.setValue (cell m)))) := by
  obtain ⟨bound, parser, _, called⟩ :=
    im.emptyCall.class_execution (cell m) locals rfl rfl vacant
  exact ⟨bound, parser, called⟩

theorem pinned_succeeds {rows : List String} (im : Input rows)
    (frame : ReadyFrame cap f s) (valid : Valid bytes m kept)
    (fence : Fence bytes m kept limit) (room : Space limit index 0) :
    rows[57492-1]? = some
      "        _9 = CharSet::empty() -> [return: bb10, unwind unreachable];" ∧
    PublicPin.Bound PublicPin.pin57282 rows ∧
    ∃ out, run cap f s bytes m index = some out ∧ Returned cap f s bytes m kept index out := by
  exact ⟨im.callRow, im.emptyCall.parserBound, succeeds frame valid fence room⟩

end RegexRel.SourceMatch.Trust.NativeClassBoot14
