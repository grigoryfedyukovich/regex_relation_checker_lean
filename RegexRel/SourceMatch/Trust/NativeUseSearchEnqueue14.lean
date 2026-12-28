module

public import RegexRel.SourceMatch.Trust.NativeUseSearchAppend14
public import RegexRel.SourceMatch.Trust.NativeUseSearchQueuePush14

/-! Publish a successor record and then queue its ID. The reserved
    node slot and ring slot belong to different byte regions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchEnqueue14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child Extended SafePayloads)
open NativeUseSearchKey14 (At address)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchQueueStore14 (layout64 lenAddress)
open NativeUseSearchTableGrow14 (parentLayout)
open NativeUseSearchWitness14 (ParentAt parentAddress)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store Node nodeAt)
open VecHeader14 (Header)

def RingByte (queue : Nat) (q : Descriptor) (p : Nat) : Prop :=
  (queue ≤ p ∧ p < queue+32) ∨ (q.data ≤ p ∧ p < q.data+8*q.capacity)

theorem ring_frame {s t : State} {queue : Nat} {q : Descriptor} {pending : List Nat}
    (ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (positive : 0 < q.capacity)
    (same : ∀ p, RingByte queue q p → t.bytes p = s.bytes p) :
    NativeUseSearchQueue14.At t.bytes (layout64 queue) q pending := by
  have header (off : Nat) (fits : off+8 ≤ 32) : SameBytes s.bytes t.bytes (queue+off) 8 :=
    fun p lo hi => same p (Or.inl ⟨by omega,by omega⟩)
  refine ⟨(header 8 (by decide)).word ring.data,(header 0 (by decide)).word ring.capacity,
    (header 16 (by decide)).word ring.head,(header 24 (by decide)).word ring.len,
    ring.legal,ring.length,?_⟩
  intro i id selected
  obtain ⟨lo,hi⟩ := NativeUseSearchQueueStore14.slot_inside positive i
  exact SameBytes.word (fun p start stop => same p (Or.inr ⟨lo.trans start,stop.trans_le hi⟩))
    (ring.entries i id selected)

def Outside (queue : Nat) (q : Descriptor) (p : Nat) : Prop :=
  (p < q.position q.len ∨ q.position q.len+8 ≤ p) ∧
    (p < lenAddress (layout64 queue) ∨ lenAddress (layout64 queue)+8 ≤ p)

def ParentByte (s : State) (query : Query) (table p : Nat) : Prop :=
  (table ≤ p ∧ p < table+24) ∨
    ∃ h id, VecHeader14.read s.bytes table = some h ∧ id < h.len ∧
      let base := parentAddress (parentLayout query table) h id
      base ≤ p ∧ p < base+12

theorem parent_frame {s t : State} {base : Nat} {incoming : Option (Nat × Scalar)}
    (parent : ParentAt s.bytes base incoming) (same : SameBytes s.bytes t.bytes base 12) :
    ParentAt t.bytes base incoming := by
  have scalar : SameBytes s.bytes t.bytes (base+8) 4 := same.part (by omega) (by omega)
  cases parent with
  | root c => exact .root (scalar.read_bytes.trans c)
  | child p c =>
    exact .child ((same.part (by omega) (by omega)).word p) (scalar.read_bytes.trans c)

theorem extended_frame {s t : State} {query : Query} {table : Nat} {store : Store query}
    (known : Extended s table store)
    (same : ∀ p, NativeUseSearchKey14.TableByte query s table p ∨ ParentByte s query table p →
      t.bytes p = s.bytes p) :
    Extended t table store := by
  refine ⟨NativeUseSearchKey14.table_frame known.keys (fun p live => same p (Or.inl live)),?_⟩
  obtain ⟨h,loaded,size,fits,entries⟩ := known.parents.header
  have atTable : (parentLayout query table).header = table := by cases query <;> rfl
  rw [atTable] at loaded
  have header : SameBytes s.bytes t.bytes table 24 :=
    fun p lo hi => same p (Or.inr (Or.inl ⟨lo,hi⟩))
  refine ⟨⟨h,atTable.symm ▸ header.read_header.trans loaded,size,fits,?_⟩⟩
  intro id node selected
  have bound : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  exact parent_frame (entries id node selected)
    (fun p lo hi => same p (Or.inr (Or.inr ⟨h,id,loaded,bound,lo,hi⟩)))

def push (s : State) (queue id : Nat) : Option State := do
  let (_,bytes) ← NativeUseSearchQueuePush14.push s.bytes (layout64 queue) id
  return ⟨bytes,s.owners⟩

theorem push_exact {s : State} {queue id : Nat} {q : Descriptor} {pending : List Nat}
    (ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (space : NativeUseSearchQueuePush14.Room (layout64 queue) q)
    (fits : id < 2^64) :
    ∃ t, push s queue id = some t ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue) (NativeUseSearchQueuePush14.extended q)
        (pending++[id]) ∧ t.owners = s.owners ∧
      ∀ p, Outside queue q p → t.bytes p = s.bytes p := by
  obtain ⟨ran,known⟩ := NativeUseSearchQueuePush14.push_some ring space fits
  exact ⟨⟨NativeUseSearchQueuePush14.publish s.bytes (layout64 queue) q id,s.owners⟩,
    by simp [push,ran],known,rfl,
    fun _ away => NativeUseSearchQueuePush14.frames away.1 away.2⟩

def run (query : Query) (s : State) (table queue : Nat) (child : Child) : Option (Nat × State) := do
  let (id,middle) ← NativeUseSearchAppend14.append query s table child
  let t ← push middle queue id
  return (id,t)

/-- A vector with room keeps its reservation. A full vector takes the
    allocator's supplied address and capacity. -/
def reserve (query : Query) (s : State) (table : Nat)
    (allocation : Option (Nat × Nat)) : Option State := do
  let h ← VecHeader14.read s.bytes table
  if h.len < h.capacity then return s
  else
    let (data,capacity) ← allocation
    NativeUseSearchTableGrow14.run query s table data capacity

def runWithGrowth (query : Query) (s : State) (table queue : Nat) (child : Child)
    (allocation : Option (Nat × Nat)) : Option (Nat × State) := do
  let spare ← reserve query s table allocation
  run query spare table queue child

theorem reserve_spare {query : Query} {s : State} {table : Nat} {h : Header}
    {allocation : Option (Nat × Nat)} (loaded : VecHeader14.read s.bytes table = some h)
    (spare : h.len < h.capacity) :
    reserve query s table allocation = some s := by
  simp [reserve,loaded,spare]

theorem reserve_full {query : Query} {s : State} {table data capacity : Nat}
    {h : Header} {store : Store query} (loaded : VecHeader14.read s.bytes table = some h)
    (known : Extended s table store)
    (geometry : NativeUseSearchTableGrow14.Geometry query table h
      (NativeUseSearchTableGrow14.grown h data capacity))
    (payloads : NativeUseSearchTableGrow14.PayloadOutside query s table h
      (NativeUseSearchTableGrow14.grown h data capacity)) :
    ∃ t, reserve query s table (some (data,capacity)) = some t ∧ Extended t table store ∧
      VecHeader14.read t.bytes table = some (NativeUseSearchTableGrow14.grown h data capacity) ∧
      t.owners = s.owners ∧
      ∀ p, NativeUseSearchTableGrow14.Outside query table h
        (NativeUseSearchTableGrow14.grown h data capacity) p → t.bytes p = s.bytes p := by
  let next := NativeUseSearchTableGrow14.grown h data capacity
  have full : ¬h.len < h.capacity := Nat.not_lt_of_ge (Nat.le_of_eq geometry.1.symm)
  have spare : h.len ≤ next.capacity := geometry.1 ▸ geometry.2.1.le
  refine ⟨NativeUseSearchTableGrow14.install query s table h next,?_,?_,
    NativeUseSearchTableGrow14.header loaded geometry,rfl,
    fun _ safe => NativeUseSearchTableGrow14.frame (Nat.le_of_eq geometry.1) spare safe⟩
  · simp [reserve,loaded,full,NativeUseSearchTableGrow14.run,geometry,guard,next]
  · exact ⟨NativeUseSearchTableGrow14.keys_preserved known.keys loaded geometry payloads,
      NativeUseSearchTableGrow14.parents_preserved known.parents loaded geometry⟩

theorem run_exact {query : Query} {s : State} {table queue : Nat}
    {h : Header} {child : Child} {key : Key query} {store : Store query} {q : Descriptor}
    (known : Extended s table store) (loaded : VecHeader14.read s.bytes table = some h)
    (nodeRoom : NativeUseSearchAppend14.Geometry query table h child)
    (held : At query s child.source key) (payloads : SafePayloads query s table h child.source)
    (retain : ∀ id < h.len, SafePayloads query s table h (address query h id))
    (ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q store.queue)
    (queueRoom : NativeUseSearchQueuePush14.Room (layout64 queue) q)
    (ringApart : ∀ p, RingByte queue q p → NativeUseSearchAppend14.Outside query table h p)
    (nodesApart : ∀ p, NativeUseSearchKey14.TableByte query
        (NativeUseSearchAppend14.install query s table h child) table p ∨
      ParentByte (NativeUseSearchAppend14.install query s table h child) query table p →
        Outside queue q p) :
    ∃ t, run query s table queue child = some (store.nodes.length,t) ∧
      Extended t table {store with
        nodes := store.nodes++[⟨key,some (child.parent,child.scalar)⟩]
        queue := store.queue++[store.nodes.length]} ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue) (NativeUseSearchQueuePush14.extended q)
        (store.queue++[store.nodes.length]) ∧ t.owners = s.owners ∧
      ∀ p, NativeUseSearchAppend14.Outside query table h p → Outside queue q p →
        t.bytes p = s.bytes p := by
  obtain ⟨v,header,size,_,_⟩ := known.keys.entries
  cases Option.some.inj (loaded.symm.trans header)
  let middle := NativeUseSearchAppend14.install query s table h child
  obtain ⟨t,ran,extended,_,frameAppend⟩ :=
    NativeUseSearchAppend14.table_append known loaded nodeRoom held payloads retain
  have installed : NativeUseSearchAppend14.append query s table child = some (h.len,middle) := by
    simp [NativeUseSearchAppend14.append,loaded,NativeUseSearchKey14.read_exact held,nodeRoom,guard,middle]
  rw [← size,installed] at ran
  have isMiddle : t = middle := (congrArg Prod.snd (Option.some.inj ran)).symm
  subst t
  have ringStill := ring_frame ring (Nat.zero_lt_of_lt queueRoom.1)
    (fun p live => frameAppend p (ringApart p live))
  have bound : h.len < 2^64 := by
    have capacity := (VecHeader14.read_valid _ _ _ loaded).2.2.2.2.2.2.1
    have spare := nodeRoom.1
    omega
  obtain ⟨out,pushed,pending,owners,framePush⟩ := push_exact ringStill queueRoom (size ▸ bound)
  have image := extended_frame extended (fun p live => framePush p (nodesApart p live))
  exact ⟨out,by simp [run,installed,size,pushed],⟨⟨image.keys.entries⟩,⟨image.parents.header⟩⟩,
    pending,owners,fun p forNodes forRing => (framePush p forRing).trans (frameAppend p forNodes)⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchEnqueue14
