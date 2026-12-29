module

public import RegexRel.SourceMatch.Trust.NativeUseSearchPublish14

/-! Check the successor's separation geometry by enumerating the
    finite reservations and initialized key ranges. The check
    discharges the byte-wise frame premises of physical publication. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchLayoutCheck14

open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchAppend14 (Child Extended SafePayloads keySize)
open NativeUseSearchEnqueue14 (ParentByte RingByte)
open NativeUseSearchKey14 (At KeyByte TableByte address stride)
open NativeUseSearchPublish14 (NodePlan Plan QueuePlan)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchQueueStore14 (layout64 lenAddress)
open NativeUseSearchTableGrow14 (parentLayout)
open RustSearchMachine (Key Query)
open RustSearchStorage (Store)
open VecHeader14 (Header)

structure Range where
  base : Nat
  width : Nat

def Range.Contains (r : Range) (p : Nat) : Prop := r.base ≤ p ∧ p < r.base+r.width

def Range.Outside (r : Range) (p : Nat) : Prop := p < r.base ∨ r.base+r.width ≤ p

def Covered (regions : List Range) (p : Nat) : Prop := ∃ r ∈ regions, r.Contains p

def Avoids (regions : List Range) (p : Nat) : Prop := ∀ r ∈ regions, r.Outside p

def separated (writes reads : List Range) : Bool :=
  writes.all (fun a => reads.all (fun b => decide (disjoint a.base a.width b.base b.width)))

theorem avoids_of_separated {writes reads : List Range} {p : Nat}
    (checked : separated writes reads = true) (covered : Covered reads p) : Avoids writes p := by
  obtain ⟨r,member,lo,hi⟩ := covered
  intro w written
  have proved : disjoint w.base w.width r.base r.width :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked w written) r member)
  unfold disjoint at proved
  unfold Range.Outside
  omega

theorem Avoids.left {a b : List Range} {p : Nat} (away : Avoids (a++b) p) : Avoids a p :=
  fun r member => away r (List.mem_append_left _ member)

theorem Avoids.right {a b : List Range} {p : Nat} (away : Avoids (a++b) p) : Avoids b p :=
  fun r member => away r (List.mem_append_right _ member)

def offsets : Query → List Nat
  | .single _ => [0]
  | .product _ _ _ => [0,24]

theorem field_offset {query : Query} {off : Nat}
    (field : off = 0 ∨ ∃ kind left right, query = .product kind left right ∧ off = 24) :
    off ∈ offsets query := by
  rcases field with rfl | ⟨_,_,_,rfl,rfl⟩
  · cases query <;> simp [offsets]
  · simp [offsets]

def payloads (query : Query) (s : State) (base : Nat) : List Range :=
  (offsets query).filterMap (fun off =>
    (VecHeader14.read s.bytes (base+off)).map (fun h => ⟨h.data,8*h.len⟩))

theorem payload_member {query : Query} {s : State} {base off : Nat} {h : Header}
    (field : off ∈ offsets query) (seen : VecHeader14.read s.bytes (base+off) = some h) :
    (⟨h.data,8*h.len⟩ : Range) ∈ payloads query s base := by
  exact List.mem_filterMap.mpr ⟨off,field,by rw [seen]; rfl⟩

def tablePayloads (query : Query) (s : State) (h : Header) : List Range :=
  (List.range h.len).flatMap (fun id => payloads query s (address query h id))

theorem table_payload_member {query : Query} {s : State} {h : Header} {id off : Nat} {v : Header}
    (inside : id < h.len) (field : off ∈ offsets query)
    (seen : VecHeader14.read s.bytes (address query h id+off) = some v) :
    (⟨v.data,8*v.len⟩ : Range) ∈ tablePayloads query s h :=
  List.mem_flatMap.mpr ⟨id,List.mem_range.mpr inside,payload_member field seen⟩

def keyRegions (query : Query) (s : State) (base : Nat) : List Range :=
  ⟨base,keySize query⟩::payloads query s base

private theorem subset_covered {query : Query} {s : State} {base off p : Nat}
    (field : off ∈ offsets query) (width : off+24 ≤ keySize query)
    (live : NativeUseSearchKey14.SubsetByte s (base+off) p) :
    Covered (keyRegions query s base) p := by
  rcases live with ⟨lo,hi⟩ | ⟨v,loaded,lo,hi⟩
  · refine ⟨⟨base,keySize query⟩,by simp [keyRegions],?_⟩
    change base ≤ p ∧ p < base+keySize query
    omega
  · exact ⟨⟨v.data,8*v.len⟩,List.mem_cons_of_mem _ (payload_member field loaded),lo,hi⟩

theorem key_covered {query : Query} {s : State} {base p : Nat} (live : KeyByte query s base p) :
    Covered (keyRegions query s base) p := by
  cases query with
  | single nfa =>
    exact subset_covered (off := 0) (by simp [offsets]) (by simp [keySize]) live
  | product kind left right =>
    rcases live with first | second
    · exact subset_covered (off := 0) (by simp [offsets]) (by simp [keySize]) first
    · exact subset_covered (off := 24) (by simp [offsets]) (by simp [keySize]) second

def keyCells (query : Query) (s : State) (addresses : List Nat) : List Range :=
  addresses.flatMap (keyRegions query s)

theorem cell_covered {query : Query} {s : State} {addresses : List Nat} {base p : Nat}
    (member : base ∈ addresses) (live : KeyByte query s base p) :
    Covered (keyCells query s addresses) p := by
  obtain ⟨r,inside,contains⟩ := key_covered live
  exact ⟨r,List.mem_flatMap.mpr ⟨base,member,inside⟩,contains⟩

def tableRegions (query : Query) (s : State) (table : Nat) : List Range :=
  ⟨table,24⟩::((VecHeader14.read s.bytes table).toList.flatMap fun h =>
    ⟨h.data,stride query*h.len⟩::tablePayloads query s h)

theorem table_covered {query : Query} {s : State} {table p : Nat}
    (live : TableByte query s table p ∨ ParentByte s query table p) :
    Covered (tableRegions query s table) p := by
  have header (lo : table ≤ p) (hi : p < table+24) :
      Covered (tableRegions query s table) p := ⟨⟨table,24⟩,by simp [tableRegions],lo,hi⟩
  have record {h : Header} {id : Nat} (loaded : VecHeader14.read s.bytes table = some h)
      (inside : id < h.len) (lo : address query h id ≤ p) (hi : p < address query h id+stride query) :
      Covered (tableRegions query s table) p := by
    have perSlot := Nat.mul_le_mul_left (stride query) (Nat.succ_le_of_lt inside)
    rw [Nat.mul_succ] at perSlot
    refine ⟨⟨h.data,stride query*h.len⟩,by simp [tableRegions,loaded],?_⟩
    change h.data ≤ p ∧ p < h.data+stride query*h.len
    unfold address at lo hi
    omega
  rcases live with key | parent
  · rcases key with ⟨lo,hi⟩ | ⟨h,id,loaded,inside,key⟩
    · exact header lo hi
    · obtain ⟨r,listed,within⟩ := key_covered key
      rcases List.mem_cons.mp listed with rfl | payload
      · have width : keySize query ≤ stride query := by cases query <;> simp [keySize,stride]
        exact record loaded inside within.1 (within.2.trans_le (Nat.add_le_add_left width _))
      · have member : r ∈ tablePayloads query s h :=
          List.mem_flatMap.mpr ⟨id,List.mem_range.mpr inside,payload⟩
        exact ⟨r,by simp [tableRegions,loaded,member],within⟩
  · rcases parent with ⟨lo,hi⟩ | ⟨h,id,loaded,inside,lo,hi⟩
    · exact header lo hi
    · have offset : NativeUseSearchWitness14.parentAddress (parentLayout query table) h id =
          address query h id+keySize query := by cases query <;> rfl
      have fits : keySize query+12 ≤ stride query := by cases query <;> simp [keySize,stride]
      rw [offset] at lo hi
      exact record loaded inside (by omega) (by omega)

def ringRegions (queue : Nat) (q : Descriptor) : List Range :=
  [⟨queue,32⟩,⟨q.data,8*q.capacity⟩]

theorem ring_covered {queue : Nat} {q : Descriptor} {p : Nat} :
    RingByte queue q p ↔ Covered (ringRegions queue q) p := by
  simp [RingByte,Covered,ringRegions,Range.Contains]

def nodeWrites (plan : NodePlan) (query : Query) (table : Nat) (h : Header) : List Range :=
  match plan with
  | .spare => []
  | .grow data capacity =>
    [⟨table,24⟩,⟨h.data,stride query*h.capacity⟩,⟨data,stride query*capacity⟩]

def appendWrites (query : Query) (table : Nat) (h : Header) : List Range :=
  [⟨table,24⟩,⟨address query h h.len,stride query⟩]

def queueWrites (plan : QueuePlan) (queue : Nat) (q : Descriptor) : List Range :=
  match plan with
  | .spare => [⟨q.position q.len,8⟩,⟨lenAddress (layout64 queue),8⟩]
  | .grow reply => ringRegions queue q ++ ringRegions queue (NativeUseSearchQueueGrow14.descriptor q reply)

theorem avoids_node {plan : NodePlan} {query : Query} {table p : Nat} {h : Header}
    (away : Avoids (nodeWrites plan query table h) p) : plan.Outside query table h p := by
  cases plan with
  | spare => trivial
  | grow data capacity =>
    exact ⟨away ⟨table,24⟩ (by simp [nodeWrites]),
      away ⟨h.data,stride query*h.capacity⟩ (by simp [nodeWrites]),
      away ⟨data,stride query*capacity⟩ (by simp [nodeWrites])⟩

theorem avoids_append {query : Query} {table p : Nat} {h : Header}
    (away : Avoids (appendWrites query table h) p) : NativeUseSearchAppend14.Outside query table h p :=
  ⟨away ⟨table,24⟩ (by simp [appendWrites]),
    away ⟨address query h h.len,stride query⟩ (by simp [appendWrites])⟩

theorem avoids_ring {queue : Nat} {q : Descriptor} {p : Nat}
    (away : Avoids (ringRegions queue q) p) : ¬RingByte queue q p := by
  intro live
  obtain ⟨r,member,lo,hi⟩ := ring_covered.mp live
  have outside := away r member
  unfold Range.Outside at outside
  omega

theorem avoids_queue {plan : QueuePlan} {queue p : Nat} {q : Descriptor}
    (away : Avoids (queueWrites plan queue q) p) : plan.Outside queue q p := by
  cases plan with
  | spare => exact ⟨away ⟨q.position q.len,8⟩ (by simp [queueWrites]),
      away ⟨lenAddress (layout64 queue),8⟩ (by simp [queueWrites])⟩
  | grow reply => exact ⟨avoids_ring away.left,avoids_ring away.right⟩

def successorWrites (plan : Plan) (query : Query) (table queue : Nat) (h : Header)
    (q : Descriptor) : List Range :=
  (nodeWrites plan.nodes query table h ++ appendWrites query table (plan.nodes.header h)) ++
    queueWrites plan.queue queue q

theorem avoids_successor {plan : Plan} {query : Query} {table queue p : Nat} {h : Header}
    {q : Descriptor} (away : Avoids (successorWrites plan query table queue h q) p) :
    plan.Outside query table queue h q p :=
  ⟨avoids_node away.left.left,avoids_append away.left.right,avoids_queue away.right⟩

def NodeShape (plan : NodePlan) (query : Query) (table : Nat) (h : Header) : Prop :=
  match plan with
  | .spare => h.len < h.capacity
  | .grow data capacity => NativeUseSearchTableGrow14.Geometry query table h
      (NativeUseSearchTableGrow14.grown h data capacity)

instance (plan : NodePlan) (query : Query) (table : Nat) (h : Header) :
    Decidable (NodeShape plan query table h) := by
  cases plan <;> unfold NodeShape <;> infer_instance

instance (plan : QueuePlan) (queue : Nat) (q : Descriptor) : Decidable (plan.Legal queue q) := by
  cases plan <;> unfold QueuePlan.Legal <;> infer_instance

structure Checks (query : Query) (s : State) (table queue : Nat) (plan : Plan)
    (h : Header) (q : Descriptor) (child : Child) : Prop where
  geometry : NodeShape plan.nodes query table h
  appendRoom : NativeUseSearchAppend14.Geometry query table (plan.nodes.header h) child
  queueRoom : plan.queue.Legal queue q
  oldPayloads : separated (nodeWrites plan.nodes query table h) (tablePayloads query s h) = true
  candidate : separated (nodeWrites plan.nodes query table h) (keyRegions query s child.source) = true
  appends : let pre := plan.nodes.state query s table h
    let hdr := plan.nodes.header h
    separated (appendWrites query table hdr)
      (payloads query pre child.source ++ tablePayloads query pre hdr) = true
  ring : separated (nodeWrites plan.nodes query table h ++ appendWrites query table (plan.nodes.header h))
    (ringRegions queue q) = true
  published : let pre := plan.nodes.state query s table h
    let hdr := plan.nodes.header h
    let middle := NativeUseSearchAppend14.install query pre table hdr child
    separated (queueWrites plan.queue queue q) (tableRegions query middle table) = true

def check (query : Query) (s : State) (table queue : Nat) (plan : Plan)
    (h : Header) (q : Descriptor) (child : Child) : Bool :=
  let pre := plan.nodes.state query s table h
  let hdr := plan.nodes.header h
  let reserve := nodeWrites plan.nodes query table h
  let append := appendWrites query table hdr
  let middle := NativeUseSearchAppend14.install query pre table hdr child
  decide (NodeShape plan.nodes query table h) &&
  decide (NativeUseSearchAppend14.Geometry query table hdr child) &&
  decide (plan.queue.Legal queue q) &&
  separated reserve (tablePayloads query s h) &&
  separated reserve (keyRegions query s child.source) &&
  separated append (payloads query pre child.source ++ tablePayloads query pre hdr) &&
  separated (reserve++append) (ringRegions queue q) &&
  separated (queueWrites plan.queue queue q) (tableRegions query middle table)

theorem check_sound {query : Query} {s : State} {table queue : Nat} {plan : Plan}
    {h : Header} {q : Descriptor} {child : Child}
    (checked : check query s table queue plan h q child = true) :
    Checks query s table queue plan h q child := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨geometry,appendRoom⟩,queueRoom⟩,old⟩,candidate⟩,appends⟩,ring⟩,published⟩ := checked
  exact ⟨geometry,appendRoom,queueRoom,old,candidate,appends,ring,published⟩

theorem node_ready {query : Query} {s : State} {table : Nat} {h : Header} {plan : NodePlan}
    (shape : NodeShape plan query table h)
    (oldPayloads : separated (nodeWrites plan query table h) (tablePayloads query s h) = true) :
    plan.Legal query s table h := by
  cases plan with
  | spare => exact shape
  | grow data capacity =>
    refine ⟨shape,?_⟩
    intro id inside off field v seen p lo hi
    have read : Covered (tablePayloads query s h) p :=
      ⟨⟨v.data,8*v.len⟩,table_payload_member inside (field_offset field) seen,lo,hi⟩
    exact avoids_node (avoids_of_separated oldPayloads read)

theorem ready {query : Query} {s : State} {table queue : Nat} {plan : Plan} {h : Header}
    {q : Descriptor} {child : Child} {key : Key query} {store : Store query}
    (loaded : VecHeader14.read s.bytes table = some h) (nodes : Extended s table store)
    (candidate : At query s child.source key)
    (ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q store.queue)
    (checks : Checks query s table queue plan h q child) :
    NativeUseSearchPublish14.Ready s table queue plan h q child key store := by
  refine ⟨loaded,nodes,node_ready checks.geometry checks.oldPayloads,candidate,
    (fun _ live => avoids_node (avoids_of_separated checks.candidate (key_covered live))),
    checks.appendRoom,?_,?_,ring,checks.queueRoom,?_,?_⟩
  · intro off field v seen p lo hi
    have covered : Covered (payloads query (plan.nodes.state query s table h) child.source ++
        tablePayloads query (plan.nodes.state query s table h) (plan.nodes.header h)) p :=
      ⟨⟨v.data,8*v.len⟩,List.mem_append_left _ (payload_member (field_offset field) seen),lo,hi⟩
    exact avoids_append (avoids_of_separated checks.appends covered)
  · intro id inside off field v seen p lo hi
    have covered : Covered (payloads query (plan.nodes.state query s table h) child.source ++
        tablePayloads query (plan.nodes.state query s table h) (plan.nodes.header h)) p :=
      ⟨⟨v.data,8*v.len⟩,List.mem_append_right _ (table_payload_member inside (field_offset field) seen),lo,hi⟩
    exact avoids_append (avoids_of_separated checks.appends covered)
  · intro p live
    have away := avoids_of_separated checks.ring (ring_covered.mp live)
    exact ⟨avoids_node away.left,avoids_append away.right⟩
  · dsimp only
    intro p live
    exact avoids_queue (avoids_of_separated checks.published (table_covered live))

theorem run_checked {query : Query} {s : State} {table queue : Nat} {plan : Plan} {h : Header}
    {q : Descriptor} {child : Child} {key : Key query} {store : Store query}
    (loaded : VecHeader14.read s.bytes table = some h) (nodes : Extended s table store)
    (candidate : At query s child.source key)
    (ring : NativeUseSearchQueue14.At s.bytes (layout64 queue) q store.queue)
    (checks : check query s table queue plan h q child = true) :
    ∃ t, NativeUseSearchPublish14.run query s table queue child plan = some (store.nodes.length,t) ∧
      Extended t table {store with
        nodes := store.nodes++[⟨key,some (child.parent,child.scalar)⟩]
        queue := store.queue++[store.nodes.length]} ∧
      NativeUseSearchQueue14.At t.bytes (layout64 queue)
        (NativeUseSearchQueuePush14.extended (plan.queue.descriptor q)) (store.queue++[store.nodes.length]) ∧
      t.owners = s.owners ∧ ∀ p, Avoids (successorWrites plan query table queue h q) p → t.bytes p = s.bytes p := by
  obtain ⟨t,ran,extended,queued,owners,frame⟩ :=
    NativeUseSearchPublish14.run_exact (ready loaded nodes candidate ring (check_sound checks))
  exact ⟨t,ran,extended,queued,owners,fun p outside => frame p (avoids_successor outside)⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchLayoutCheck14
