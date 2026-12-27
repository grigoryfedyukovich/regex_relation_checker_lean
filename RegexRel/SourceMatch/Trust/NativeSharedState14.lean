module

public import RegexRel.SourceMatch.Trust.NativeHeapGuard14
public import RegexRel.SourceMatch.Trust.NativeFrameGuard14

/-! A caller's initialized shared-reference locals name tracked vector owners.
Allocation and publication extend the existing heap, and loan issuance binds
a stack local to an owner already on that heap. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSharedState14

open MirIntervalBytes14 (Heap)
open MirNormalization14 (WordInterval)
open NativeFrame14 (Region Stack collect fetch init)
open NativeLoan14 (Allocation Place Pointer locate borrow)
open NativeNormalize14 (Memory registered view)

variable {Value : Type}

/-- Every recognized pointer in an initialized caller slot names a tracked place. -/
def Tracks (pointer : Value → Option Pointer) (caller : Region) (s : Stack Value)
    (places : List Place) : Prop :=
  ∀ k, k < caller.slots → ∀ v p, s (caller.base + k) = .initialized v →
    pointer v = some p → p.place ∈ places

structure Valid (pointer : Value → Option Pointer) (caller : Region) (s : Stack Value)
    (bytes : Heap) (m : Memory) (places : List Place) : Prop where
  heap : NativeHeapGuard14.Valid bytes m places
  frame : NativeFrameGuard14.Valid pointer caller s m
  tracks : Tracks pointer caller s places

theorem Valid.registry {pointer : Value → Option Pointer} {caller s bytes m places}
    (good : Valid pointer caller s bytes m places) : NativeRegistry14.Valid m :=
  good.heap.registry

/-- A shared pointer must pass the loan lookup before its vector is decoded. -/
def readShared (bytes : Heap) (m : Memory) (p : Pointer) : Option (List WordInterval) := do
  if p.loan.kind = .shared then
    let r ← NativeLoan14.read m p.place.address p
    NativeSet14.read bytes r (view p.place)
  else none

theorem readShared_eq {bytes m p} (live : NativeFrameGuard14.LiveShared m p) :
    readShared bytes m p = NativeNormalize14.read bytes m p.place := by
  obtain ⟨a, located, found, identity, _, _⟩ := live.locate
  simp [readShared, live.1, NativeLoan14.read, located,
    NativeNormalize14.read, registered, locate, found, identity]

theorem read_local {pointer : Value → Option Pointer} {caller s bytes m places}
    {k : Nat} {v : Value} {p : Pointer}
    (good : Valid pointer caller s bytes m places) (inside : k < caller.slots)
    (stored : s (caller.base + k) = .initialized v) (recognized : pointer v = some p) :
    ∃ xs, readShared bytes m p = some xs := by
  obtain ⟨_, xs, _, _, decoded⟩ :=
    NativeHeapGuard14.live_read good.heap (good.tracks k inside v p stored recognized)
  exact ⟨xs, (readShared_eq (good.frame k inside v p stored recognized)).trans decoded⟩

/-- An operand keeps its tracked place and byte-level read after a copy or move. -/
theorem fetch_preserves {pointer : Value → Option Pointer}
    {caller s t bytes m places capacity copyable op} {v : Value}
    (good : Valid pointer caller s bytes m places)
    (ran : fetch capacity caller copyable s op = some (v, t)) :
    Valid pointer caller t bytes m places ∧
      ∀ p, pointer v = some p → p.place ∈ places ∧ ∃ xs, readShared bytes m p = some xs := by
  have frame := (NativeFrameGuard14.fetch_preserves good.frame ran).2
  have acquired k (inside : k < caller.slots) (stored : s (caller.base + k) = .initialized v)
      (p : Pointer) (recognized : pointer v = some p) :
      p.place ∈ places ∧ ∃ xs, readShared bytes m p = some xs :=
    ⟨good.tracks k inside v p stored recognized, read_local good inside stored recognized⟩
  cases op with
  | copy k =>
    obtain ⟨location, stored, _, rfl⟩ := NativeFrame14.fetch_copy_storage ran
    exact ⟨good, acquired k (NativeFrame14.locate_iff.mp location).1 stored⟩
  | move k =>
    obtain ⟨location, stored, rfl⟩ := NativeFrame14.fetch_move_storage ran
    refine ⟨⟨good.heap, frame, ?_⟩, acquired k (NativeFrame14.locate_iff.mp location).1 stored⟩
    intro j inside w p current recognized
    by_cases same : j = k
    · subst j
      simp [NativeFrame14.setCell] at current
    · exact good.tracks j inside w p
        (by simpa [NativeFrame14.setCell, same] using current) recognized

theorem collect_preserves {pointer : Value → Option Pointer}
    {caller s t bytes m places capacity copyable ops} {vs : List Value}
    (good : Valid pointer caller s bytes m places)
    (ran : collect capacity caller copyable s ops = some (vs, t)) :
    Valid pointer caller t bytes m places ∧
      ∀ v ∈ vs, ∀ p, pointer v = some p → p.place ∈ places ∧
        ∃ xs, readShared bytes m p = some xs := by
  induction ops generalizing s t vs with
  | nil =>
    simp [collect] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨good, by simp⟩
  | cons op ops ih =>
    unfold collect at ran
    obtain ⟨⟨v, middle⟩, head, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨values, final⟩, tail, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨middleGood, first⟩ := fetch_preserves good head
    obtain ⟨endGood, others⟩ := ih middleGood tail
    refine ⟨endGood, ?_⟩
    intro w member
    rcases List.mem_cons.mp member with rfl | prior
    · exact first
    · exact others w prior

/-- Publishing a fresh vector leaves every protected local and its exact
decoded words available in the extended state. -/
theorem allocatePublish_preserves {pointer : Value → Option Pointer}
    {caller s bytes m places address data capacity items fresh out after}
    (good : Valid pointer caller s bytes m places)
    (fits : NativeHeapGuard14.Fits m places address data capacity)
    (ran : NativeHeapGuard14.allocatePublish bytes m address data capacity items =
      some (fresh, out, after)) :
    Valid pointer caller s out after (fresh :: places) ∧
      NativeNormalize14.read out after fresh = some items ∧
      ∀ k, k < caller.slots → ∀ v p, s (caller.base + k) = .initialized v →
        pointer v = some p → readShared out after p = readShared bytes m p := by
  obtain ⟨heap, _, decoded, old, _⟩ := NativeHeapGuard14.extend good.heap fits ran
  have allocated :
      NativeLoan14.allocate m address (NativeHeapGuard14.fresh m data capacity) =
        some (fresh, after) := by
    unfold NativeHeapGuard14.allocatePublish at ran
    obtain ⟨⟨p, mid⟩, step, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨out', _, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact step
  have frame := NativeFrameGuard14.allocate_preserves good.frame allocated
  refine ⟨⟨heap, frame, ?_⟩, decoded, ?_⟩
  · intro k inside v p stored recognized
    exact List.mem_cons_of_mem _ (good.tracks k inside v p stored recognized)
  · intro k inside v p stored recognized
    rw [readShared_eq (frame k inside v p stored recognized),
      readShared_eq (good.frame k inside v p stored recognized)]
    exact (old p.place (good.tracks k inside v p stored recognized)).2

theorem checkedAllocatePublish_preserves {pointer : Value → Option Pointer}
    {caller s bytes m places address data capacity items fresh out after}
    (good : Valid pointer caller s bytes m places)
    (ran : NativeHeapGuard14.checkedAllocatePublish bytes m places address data capacity items =
      some (fresh, out, after)) :
    Valid pointer caller s out after (fresh :: places) ∧
      NativeNormalize14.read out after fresh = some items ∧
      ∀ k, k < caller.slots → ∀ v p, s (caller.base + k) = .initialized v →
        pointer v = some p → readShared out after p = readShared bytes m p := by
  obtain ⟨fits, allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  exact allocatePublish_preserves good fits allocated

private theorem borrow_spec {m after : Memory} {owner : Place} {p : Pointer}
    (ran : borrow m owner.address owner .shared = some (p, after)) :
    ∃ a : Allocation NativeSet14.Region,
      locate m owner.address owner = some a ∧ a.stack = [] ∧
      p = NativeLoan14.issue owner.address a .shared ∧
      after = NativeLoan14.store m owner.address (some (NativeLoan14.push a .shared)) := by
  cases found : locate m owner.address owner with
  | none => simp [borrow, found] at ran
  | some a =>
    simp [borrow, found] at ran
    obtain ⟨⟨vacant, _⟩, rfl, rfl⟩ := ran
    exact ⟨a, rfl, vacant, rfl, rfl⟩

/-- Borrowing an unborrowed owner preserves tracked regions and cannot
invalidate an initialized local that already holds a live shared loan. -/
theorem borrow_preserves {pointer : Value → Option Pointer}
    {caller s bytes m places after} {owner : Place} {p : Pointer}
    (good : Valid pointer caller s bytes m places)
    (ran : borrow m owner.address owner .shared = some (p, after)) :
    Valid pointer caller s bytes after places ∧ p.place = owner ∧
      NativeFrameGuard14.LiveShared after p ∧
      ∀ q, registered after q = registered m q := by
  obtain ⟨a, located, vacant, issued, changed⟩ := borrow_spec ran
  obtain ⟨found, samePlace⟩ := NativeLoan14.locate_sound located
  obtain ⟨_, live, elsewhere⟩ := NativeFrameGuard14.borrow_shared_live ran
  have regions (q : Place) : registered after q = registered m q := by
    by_cases same : q.address = owner.address
    · by_cases matching : NativeLoan14.place owner.address a = q <;>
        simp [registered, locate, same, changed, found, NativeLoan14.place,
          NativeLoan14.push] at matching ⊢ <;> simp [matching]
    · exact NativeHeapGuard14.registered_frame (elsewhere q.address same)
  have outside : ¬ NativeFrameGuard14.Protects pointer caller s owner.address := by
    rintro ⟨k, inside, v, prior, stored, recognized, target⟩
    obtain ⟨b, _, foundPrior, _, active, _⟩ :=
      (good.frame k inside v prior stored recognized).locate
    rw [target, found] at foundPrior
    cases foundPrior
    simp [vacant] at active
  have heap := NativeHeapGuard14.preserve good.heap
    (NativeRegistry14.borrow_valid good.registry ran) (fun q _ => regions q)
    (fun _ _ _ _ _ _ => rfl)
  have frame := NativeFrameGuard14.memory_preserves_elsewhere good.frame outside elsewhere
  have target : p.place = owner := by
    rw [issued]
    exact samePlace
  exact ⟨⟨heap, frame, good.tracks⟩, target, live, regions⟩

/-- Issue a shared loan and install its value in a bounded caller slot. -/
def borrowInstall (m : Memory) (owner : Place) (capacity : Nat) (caller : Region)
    (s : Stack Value) (k : Nat) (encode : Pointer → Value) :
    Option (Pointer × Stack Value × Memory) := do
  let (p, after) ← borrow m owner.address owner .shared
  let t ← init capacity caller s k (encode p)
  return (p, t, after)

theorem borrowInstall_preserves {pointer : Value → Option Pointer} {encode : Pointer → Value}
    {capacity caller s k bytes m places owner p t after}
    (good : Valid pointer caller s bytes m places) (tracked : owner ∈ places)
    (recognized : pointer (encode p) = some p)
    (ran : borrowInstall m owner capacity caller s k encode = some (p, t, after)) :
    Valid pointer caller t bytes after places ∧
      t (caller.base + k) = .initialized (encode p) ∧
      p.place = owner ∧ readShared bytes after p = NativeNormalize14.read bytes m owner := by
  unfold borrowInstall at ran
  obtain ⟨⟨p', after'⟩, borrowed, rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨t', installed, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨mid, target, live, regions⟩ := borrow_preserves good borrowed
  have valueOK : NativeFrameGuard14.ValueValid pointer after (encode p) := by
    intro q known
    have eq := Option.some.inj (known.symm.trans recognized)
    subst q
    exact live
  have frame := NativeFrameGuard14.init_preserves mid.frame valueOK installed
  obtain ⟨_, _, rfl⟩ := NativeFrame14.init_storage installed
  refine ⟨⟨mid.heap, frame, ?_⟩, by simp [NativeFrame14.setCell], target, ?_⟩
  · intro j inside v q stored known
    by_cases same : j = k
    · subst j
      simp [NativeFrame14.setCell] at stored
      subst v
      rw [recognized] at known
      cases known
      exact target.symm ▸ tracked
    · exact mid.tracks j inside v q (by simpa [NativeFrame14.setCell, same] using stored) known
  · rw [readShared_eq live, target]
    simp [NativeNormalize14.read, regions owner]

end RegexRel.SourceMatch.Trust.NativeSharedState14
