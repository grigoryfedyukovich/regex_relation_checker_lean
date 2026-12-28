module

public import RegexRel.SourceMatch.Trust.NativeUseSearchQueueGrow14

/-! A fresh successor can grow either reservation. The node is written
    before the deque is grown or pushed. Both moves preserve the old
    logical prefixes and expose the same newly assigned ID. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchPublish14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child Extended SafePayloads)
open NativeUseSearchEnqueue14 (RingByte ParentByte)
open NativeUseSearchKey14 (At KeyByte TableByte address)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchQueueStore14 (layout64)
open RustSearchMachine (Key Query)
open RustSearchStorage (Store)
open VecHeader14 (Header)

inductive NodePlan where
  | spare
  | grow (data capacity : Nat)

def NodePlan.reply : NodePlan → Option (Nat × Nat)
  | .spare => none
  | .grow data capacity => some (data,capacity)

def NodePlan.header (h : Header) : NodePlan → Header
  | .spare => h
  | .grow data capacity => NativeUseSearchTableGrow14.grown h data capacity

theorem NodePlan.length (plan : NodePlan) (h : Header) : (plan.header h).len = h.len := by
  cases plan <;> rfl

def NodePlan.state (query : Query) (s : State) (table : Nat) (h : Header) : NodePlan → State
  | .spare => s
  | .grow data capacity =>
    NativeUseSearchTableGrow14.install query s table h (NativeUseSearchTableGrow14.grown h data capacity)

def NodePlan.Legal (query : Query) (s : State) (table : Nat) (h : Header) : NodePlan → Prop
  | .spare => h.len < h.capacity
  | plan@(.grow _ _) => NativeUseSearchTableGrow14.Geometry query table h (plan.header h) ∧
      NativeUseSearchTableGrow14.PayloadOutside query s table h (plan.header h)

def NodePlan.Outside (query : Query) (table : Nat) (h : Header) (p : Nat) : NodePlan → Prop
  | .spare => True
  | plan@(.grow _ _) => NativeUseSearchTableGrow14.Outside query table h (plan.header h) p

theorem NodePlan.reserve_exact {query : Query} {s : State} {table : Nat} {h : Header} {store : Store query}
    {plan : NodePlan} (held : Extended s table store) (loaded : VecHeader14.read s.bytes table = some h)
    (legal : plan.Legal query s table h) :
    NativeUseSearchEnqueue14.reserve query s table plan.reply = some (plan.state query s table h) ∧
    Extended (plan.state query s table h) table store ∧
    VecHeader14.read (plan.state query s table h).bytes table = some (plan.header h) ∧
    (plan.state query s table h).owners = s.owners ∧
    ∀ p, plan.Outside query table h p → (plan.state query s table h).bytes p = s.bytes p := by
  cases plan with
  | spare => exact ⟨NativeUseSearchEnqueue14.reserve_spare loaded legal,held,loaded,rfl,fun _ _ => rfl⟩
  | grow data capacity =>
    let next := NativeUseSearchTableGrow14.grown h data capacity
    have geometry : NativeUseSearchTableGrow14.Geometry query table h next := legal.1
    have full : ¬h.len < h.capacity := Nat.not_lt_of_ge (Nat.le_of_eq geometry.1.symm)
    have fit : h.len ≤ next.capacity := geometry.1 ▸ geometry.2.1.le
    exact ⟨by simp [NativeUseSearchEnqueue14.reserve,NodePlan.reply,NodePlan.state,
        NativeUseSearchTableGrow14.run,loaded,full,geometry,guard,next],
      ⟨NativeUseSearchTableGrow14.keys_preserved held.keys loaded geometry legal.2,
        NativeUseSearchTableGrow14.parents_preserved held.parents loaded geometry⟩,
      NativeUseSearchTableGrow14.header loaded geometry,rfl,
      fun _ away => NativeUseSearchTableGrow14.frame (Nat.le_of_eq geometry.1) fit away⟩

inductive QueuePlan where
  | spare
  | grow (reply : NativeUseSearchQueueGrow14.Reply)

def QueuePlan.reply : QueuePlan → Option NativeUseSearchQueueGrow14.Reply
  | .spare => none
  | .grow reply => some reply

def QueuePlan.descriptor (q : Descriptor) : QueuePlan → Descriptor
  | .spare => q
  | .grow reply => NativeUseSearchQueueGrow14.descriptor q reply

def QueuePlan.Legal (queue : Nat) (q : Descriptor) : QueuePlan → Prop
  | .spare => NativeUseSearchQueuePush14.Room (layout64 queue) q
  | plan@(.grow _) => NativeUseSearchQueueGrow14.Geometry queue q (plan.descriptor q)

def QueuePlan.Outside (queue : Nat) (q : Descriptor) (p : Nat) : QueuePlan → Prop
  | .spare => NativeUseSearchEnqueue14.Outside queue q p
  | plan@(.grow _) => NativeUseSearchQueueGrow14.Outside queue q (plan.descriptor q) p

theorem QueuePlan.push_exact {s : State} {queue id : Nat} {q : Descriptor} {pending : List Nat}
    {plan : QueuePlan} (ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q pending)
    (legal : plan.Legal queue q) (fits : id < 2^64) :
    ∃ t, NativeUseSearchQueueGrow14.push s queue id plan.reply = some t ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue)
        (NativeUseSearchQueuePush14.extended (plan.descriptor q)) (pending++[id]) ∧
      t.owners = s.owners ∧ ∀ p, plan.Outside queue q p → t.bytes p = s.bytes p := by
  cases plan with
  | spare => exact NativeUseSearchQueueGrow14.push_spare ring legal fits none
  | grow reply => exact NativeUseSearchQueueGrow14.push_full ring legal fits

structure Plan where
  nodes : NodePlan
  queue : QueuePlan

def run (query : Query) (s : State) (table queue : Nat) (child : Child)
    (plan : Plan) : Option (Nat × State) := do
  let held ← NativeUseSearchEnqueue14.reserve query s table plan.nodes.reply
  let (id,middle) ← NativeUseSearchAppend14.append query held table child
  let t ← NativeUseSearchQueueGrow14.push middle queue id plan.queue.reply
  return (id,t)

def Plan.Outside (plan : Plan) (query : Query) (table queue : Nat) (h : Header)
    (q : Descriptor) (p : Nat) : Prop :=
  plan.nodes.Outside query table h p ∧ NativeUseSearchAppend14.Outside query table (plan.nodes.header h) p ∧
    plan.queue.Outside queue q p

structure Ready {query : Query} (s : State) (table queue : Nat) (plan : Plan)
    (h : Header) (q : Descriptor) (child : Child) (key : Key query) (store : Store query) : Prop where
  loaded : VecHeader14.read s.bytes table = some h
  nodes : Extended s table store
  reserveRoom : plan.nodes.Legal query s table h
  candidate : At query s child.source key
  candidateApart : ∀ p, KeyByte query s child.source p → plan.nodes.Outside query table h p
  appendRoom : NativeUseSearchAppend14.Geometry query table (plan.nodes.header h) child
  payloads : SafePayloads query (plan.nodes.state query s table h) table (plan.nodes.header h) child.source
  retain : ∀ id < (plan.nodes.header h).len,
    SafePayloads query (plan.nodes.state query s table h) table (plan.nodes.header h)
      (address query (plan.nodes.header h) id)
  ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q store.queue
  queueRoom : plan.queue.Legal queue q
  ringApart : ∀ p, RingByte queue q p →
    plan.nodes.Outside query table h p ∧ NativeUseSearchAppend14.Outside query table (plan.nodes.header h) p
  nodesApart :
    let middle := NativeUseSearchAppend14.install query (plan.nodes.state query s table h)
      table (plan.nodes.header h) child
    ∀ p, TableByte query middle table p ∨ ParentByte middle query table p → plan.queue.Outside queue q p

theorem run_exact {query : Query} {s : State} {table queue : Nat} {plan : Plan}
    {h : Header} {q : Descriptor} {child : Child} {key : Key query} {store : Store query}
    (ready : Ready s table queue plan h q child key store) :
    ∃ t, run query s table queue child plan = some (store.nodes.length,t) ∧
      Extended t table {store with
        nodes := store.nodes++[⟨key,some (child.parent,child.scalar)⟩]
        queue := store.queue++[store.nodes.length]} ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue)
        (NativeUseSearchQueuePush14.extended (plan.queue.descriptor q)) (store.queue++[store.nodes.length]) ∧
      t.owners = s.owners ∧ ∀ p, plan.Outside query table queue h q p → t.bytes p = s.bytes p := by
  let pre := plan.nodes.state query s table h
  let newHeader := plan.nodes.header h
  let middle := NativeUseSearchAppend14.install query pre table newHeader child
  obtain ⟨reserved,nodes,loaded,owners,frameReserve⟩ :=
    NodePlan.reserve_exact ready.nodes ready.loaded ready.reserveRoom
  have candidate : At query pre child.source key :=
    NativeUseSearchKey14.key_frame ready.candidate (fun p live => frameReserve p (ready.candidateApart p live))
  obtain ⟨actual,ran,after,appendOwners,frameAppend⟩ :=
    NativeUseSearchAppend14.table_append nodes loaded ready.appendRoom candidate ready.payloads ready.retain
  obtain ⟨v,decoded,len,_,_⟩ := nodes.keys.entries
  have headerLength : newHeader.len = store.nodes.length :=
    (congrArg Header.len (Option.some.inj (loaded.symm.trans decoded))).trans len
  have ran' : NativeUseSearchAppend14.append query pre table child = some (newHeader.len,middle) := by
    simp [NativeUseSearchAppend14.append,loaded,NativeUseSearchKey14.read_exact candidate,
      ready.appendRoom,guard,middle,pre,newHeader]
  have isMiddle : actual = middle := congrArg Prod.snd (Option.some.inj (ran.symm.trans
    (by rw [ran',headerLength])))
  subst actual
  have ringStill : NativeUseSearchQueue14.At middle.bytes (layout64 queue) q store.queue := by
    by_cases positive : 0 < q.capacity
    · exact NativeUseSearchEnqueue14.ring_frame ready.ring positive (fun p live =>
        (frameAppend p (ready.ringApart p live).2).trans (frameReserve p (ready.ringApart p live).1))
    · have empty : q.len = 0 := by have bound := ready.ring.legal.1; omega
      have save (off : Nat) (fits : off+8 ≤ 32) :
          NativeUseSearchMemory14.SameBytes s.bytes middle.bytes (queue+off) 8 := by
        intro p lo hi
        have ⟨before,after⟩ := ready.ringApart p (Or.inl ⟨by omega,by omega⟩)
        exact (frameAppend p after).trans (frameReserve p before)
      refine ⟨(save 8 (by decide)).word ready.ring.data,(save 0 (by decide)).word ready.ring.capacity,
        (save 16 (by decide)).word ready.ring.head,(save 24 (by decide)).word ready.ring.len,
        ready.ring.legal,ready.ring.length,?_⟩
      intro i id found
      have index := (List.getElem?_eq_some_iff.mp found).1
      have size := ready.ring.length
      omega
  have fits : store.nodes.length < 2^64 := by
    have ⟨_,_,_,valid⟩ := VecHeader14.read_valid _ _ _ loaded
    have span := valid.2.2.2.1
    have len := valid.1
    change 8*newHeader.capacity < 2^63 at span
    change newHeader.len ≤ newHeader.capacity at len
    omega
  obtain ⟨t,queued,queueAt,queueOwners,frameQueue⟩ := QueuePlan.push_exact ringStill ready.queueRoom fits
  have image := NativeUseSearchEnqueue14.extended_frame after (fun p live => frameQueue p (ready.nodesApart p live))
  refine ⟨t,?_,⟨⟨image.keys.entries⟩,⟨image.parents.header⟩⟩,queueAt,
    queueOwners.trans (appendOwners.trans owners),?_⟩
  · simp [run,reserved,ran',headerLength,queued,pre,middle]
  · intro p away
    exact (frameQueue p away.2.2).trans ((frameAppend p away.2.1).trans (frameReserve p away.1))

end RegexRel.SourceMatch.Trust.NativeUseSearchPublish14
