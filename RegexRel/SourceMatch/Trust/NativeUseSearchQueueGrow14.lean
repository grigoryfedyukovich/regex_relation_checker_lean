module

public import RegexRel.SourceMatch.Trust.NativeUseSearchEnqueue14
public import RegexRel.SourceMatch.Trust.NativeUseSearchKeyStore14

/-! When a full deque grows, an allocator reply supplies the larger
    reservation and head index. The service moves the active words
    from a snapshot in FIFO order, including across a ring wrap. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchQueueGrow14

open MirIntervalBytes14 (Heap readBytes writeBytes)
open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchMemory14 (SameBytes relocate clear)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (layout64 slot_inside)
open NativeUseSearchEnqueue14 (RingByte)

structure Reply where
  data : Nat
  capacity : Nat
  head : Nat

def descriptor (q : Descriptor) (reply : Reply) : Descriptor :=
  ⟨reply.data,reply.capacity,reply.head,q.len⟩

def Geometry (queue : Nat) (q r : Descriptor) : Prop :=
  q.len = q.capacity ∧ q.capacity < r.capacity ∧ r.len = q.len ∧ r.head < r.capacity ∧
    0 < r.data ∧ r.data % 8 = 0 ∧ 8*r.capacity < 2^63 ∧ r.data+8*r.capacity ≤ 2^64 ∧
    queue % 8 = 0 ∧ queue+32 ≤ 2^64 ∧
    disjoint queue 32 q.data (8*q.capacity) ∧ disjoint queue 32 r.data (8*r.capacity) ∧
    (r.data = q.data ∨ disjoint q.data (8*q.capacity) r.data (8*r.capacity))

instance (queue : Nat) (q r : Descriptor) : Decidable (Geometry queue q r) := by
  unfold Geometry disjoint
  infer_instance

def transfer (src : Heap) (q r : Descriptor) : Nat → Nat → Heap → Heap
  | 0, _, dst => dst
  | count+1, i, dst =>
    transfer src q r count (i+1) (relocate src dst (q.position i) (r.position i) 8)

theorem transfer_frame {src dst : Heap} {q r : Descriptor} {count start p : Nat}
    (separate : ∀ i, start ≤ i → i < start+count → p < r.position i ∨ r.position i+8 ≤ p) :
    transfer src q r count start dst p = dst p := by
  induction count generalizing start dst with
  | zero => rfl
  | succ count ih =>
    rw [transfer,ih (fun i lo hi => separate i (by omega) (by omega))]
    exact NativeUseSearchMemory14.relocate_outside (separate start (by omega) (by omega))

theorem transfer_word {src dst : Heap} {q r : Descriptor} {count start i value : Nat}
    (endBound : start+count ≤ r.capacity) (inside : start ≤ i) (beforeEnd : i < start+count)
    (held : WordAt src (q.position i) value) :
    WordAt (transfer src q r count start dst) (r.position i) value := by
  induction count generalizing start dst with
  | zero => omega
  | succ count ih =>
    rw [transfer]
    by_cases first : i = start
    · subst i
      have slot : WordAt (relocate src dst (q.position start) (r.position start) 8)
          (r.position start) value := by
        have copied := (NativeUseSearchMemory14.relocate_exact src dst (q.position start)
          (r.position start) 8).read_bytes (offset := 0) (width := 8) (by omega)
        exact ⟨by simpa using copied.trans (by simpa using held.word),held.within⟩
      apply NativeUseSearchQueueStore14.word_frame slot
      intro p lo hi
      apply transfer_frame
      intro j lower upper
      have different : j ≠ start := by omega
      exact NativeUseSearchQueuePush14.outside_range
        (NativeUseSearchQueuePush14.separate_positions (by omega) (by omega) different) lo hi
    · exact ih (by omega) (by omega) (by omega)

def transferWords (bytes : Heap) (q r : Descriptor) : Heap :=
  let storage := if r.data = q.data then bytes else clear bytes q.data (8*q.capacity)
  transfer bytes q r q.len 0 storage

def install (s : State) (queue : Nat) (q r : Descriptor) : State :=
  let next := transferWords s.bytes q r
  ⟨writeBytes next queue (NativeUseSearchKeyStore14.pack [r.capacity,r.data,r.head,r.len]),s.owners⟩

def grow (s : State) (queue : Nat) (reply : Reply) : Option State := do
  let q ← NativeUseSearchQueue14.read s.bytes (layout64 queue)
  let r := descriptor q reply
  guard (Geometry queue q r)
  return install s queue q r

def Outside (queue : Nat) (q r : Descriptor) (p : Nat) : Prop :=
  ¬RingByte queue q p ∧ ¬RingByte queue r p

theorem frame {s : State} {queue p : Nat} {q r : Descriptor}
    (positive : 0 < r.capacity) (outside : Outside queue q r p) :
    (install s queue q r).bytes p = s.bytes p := by
  have old : p < q.data ∨ q.data+8*q.capacity ≤ p := by
    have away := outside.1
    unfold RingByte at away
    omega
  have new : p < r.data ∨ r.data+8*r.capacity ≤ p := by
    have away := outside.2
    unfold RingByte at away
    omega
  have header : p < queue ∨ queue+32 ≤ p := by
    have away := outside.1
    unfold RingByte at away
    omega
  change writeBytes (transferWords s.bytes q r) queue
    (NativeUseSearchKeyStore14.pack [r.capacity,r.data,r.head,r.len]) p = s.bytes p
  rw [MirIntervalBytes14.write_noninterference _ _ _ _
    (by simpa [NativeUseSearchKeyStore14.pack_size] using header)]
  unfold transferWords
  rw [transfer_frame (fun i _ _ => by
    obtain ⟨lo,hi⟩ := slot_inside (q := r) positive i
    omega)]
  by_cases same : r.data = q.data
  · simp [same]
  · simp [same,NativeUseSearchMemory14.clear_outside old]

theorem install_exact {s : State} {queue : Nat} {q r : Descriptor} {pending : List Nat}
    (held : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (geometry : Geometry queue q r) :
    NativeUseSearchQueue14.At (install s queue q r).bytes (layout64 queue) r pending ∧
    NativeUseSearchQueuePush14.Room (layout64 queue) r := by
  obtain ⟨full,larger,size,first,nonzero,aligned,width,span,queueAligned,queueBound,_,separate,_⟩ := geometry
  have count : r.len < r.capacity := by omega
  have cap : 0 < r.capacity := Nat.zero_lt_of_lt count
  have room := NativeUseSearchQueuePush14.layout64_room queueAligned queueBound separate count first
  have capFits : r.capacity < 2^64 := by omega
  have legal : NativeUseSearchQueue14.Legal r := ⟨count.le,aligned,span,fun _ => first⟩
  let finished := install s queue q r
  have word {i value : Nat} (selected : [r.capacity,r.data,r.head,r.len][i]? = some value)
      (fits : value < 2^64) : WordAt finished.bytes (queue+8*i) value :=
    ⟨NativeUseSearchKeyStore14.packed_word selected,fits⟩
  refine ⟨⟨word (i := 1) rfl (by omega),word (i := 0) rfl capFits,
    word (i := 2) rfl (first.trans capFits),word (i := 3) rfl (count.trans capFits),
    legal,size.trans held.length,?_⟩,room⟩
  intro i id selected
  have inside : i < q.len := held.length.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  have original := held.entries i id selected
  have saved : WordAt (transferWords s.bytes q r) (r.position i) id :=
    transfer_word (by omega) (Nat.zero_le i) (by omega) original
  obtain ⟨lo,hi⟩ := slot_inside cap i
  refine SameBytes.word ?_ saved
  intro p lower upper
  apply MirIntervalBytes14.write_noninterference
  rw [NativeUseSearchKeyStore14.pack_size]
  change p < queue ∨ queue+32 ≤ p
  unfold disjoint at separate
  omega

theorem grow_exact {s : State} {queue : Nat} {q : Descriptor} {pending : List Nat} {reply : Reply}
    (held : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (geometry : Geometry queue q (descriptor q reply)) :
    ∃ t, grow s queue reply = some t ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue) (descriptor q reply) pending ∧
      NativeUseSearchQueuePush14.Room (layout64 queue) (descriptor q reply) ∧ t.owners = s.owners ∧
      ∀ p, Outside queue q (descriptor q reply) p → t.bytes p = s.bytes p := by
  obtain ⟨ring,room⟩ := install_exact held geometry
  exact ⟨install s queue q (descriptor q reply),
    by simp [grow,NativeUseSearchQueue14.read_exact held,geometry,guard],
    ring,room,rfl,fun _ safe => frame (Nat.zero_lt_of_lt room.1) safe⟩

def reserve (s : State) (queue : Nat) (reply : Option Reply) : Option State := do
  let q ← NativeUseSearchQueue14.read s.bytes (layout64 queue)
  if q.len < q.capacity then return s
  else grow s queue (← reply)

def push (s : State) (queue id : Nat) (reply : Option Reply) : Option State := do
  let available ← reserve s queue reply
  NativeUseSearchEnqueue14.push available queue id

theorem push_spare {s : State} {queue id : Nat} {q : Descriptor} {pending : List Nat}
    (held : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (room : NativeUseSearchQueuePush14.Room (layout64 queue) q) (fits : id < 2^64)
    (reply : Option Reply) :
    ∃ t, push s queue id reply = some t ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue) (NativeUseSearchQueuePush14.extended q)
        (pending++[id]) ∧ t.owners = s.owners ∧
      ∀ p, NativeUseSearchEnqueue14.Outside queue q p → t.bytes p = s.bytes p := by
  obtain ⟨t,ran,ring,owners,preserved⟩ := NativeUseSearchEnqueue14.push_exact held room fits
  exact ⟨t,by simp [push,reserve,NativeUseSearchQueue14.read_exact held,room.1,ran],
    ring,owners,preserved⟩

theorem push_full {s : State} {queue id : Nat} {q : Descriptor} {pending : List Nat} {reply : Reply}
    (held : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (geometry : Geometry queue q (descriptor q reply)) (fits : id < 2^64) :
    ∃ t, push s queue id (some reply) = some t ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue)
        (NativeUseSearchQueuePush14.extended (descriptor q reply)) (pending++[id]) ∧
      t.owners = s.owners ∧ ∀ p, Outside queue q (descriptor q reply) p → t.bytes p = s.bytes p := by
  let r := descriptor q reply
  obtain ⟨middle,didGrow,ring,room,still,kept⟩ := grow_exact held geometry
  obtain ⟨t,didPush,next,owners,framed⟩ := NativeUseSearchEnqueue14.push_exact ring room fits
  have full : ¬q.len < q.capacity := Nat.not_lt_of_ge (Nat.le_of_eq geometry.1.symm)
  refine ⟨t,by simp [push,reserve,NativeUseSearchQueue14.read_exact held,full,didGrow,didPush],
    next,owners.trans still,?_⟩
  intro p away
  have no : ¬RingByte queue r p := away.2
  have cap : 0 < r.capacity := Nat.zero_lt_of_lt room.1
  obtain ⟨lo,hi⟩ := slot_inside cap r.len
  unfold RingByte at no
  have writes : NativeUseSearchEnqueue14.Outside queue r p := by
    unfold NativeUseSearchEnqueue14.Outside NativeUseSearchQueueStore14.lenAddress layout64
    dsimp
    omega
  exact (framed p writes).trans (kept p away)

end RegexRel.SourceMatch.Trust.NativeUseSearchQueueGrow14
