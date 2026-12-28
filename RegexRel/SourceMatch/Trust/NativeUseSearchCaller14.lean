module

public import RegexRel.SourceMatch.Trust.NativeUseSearchAccept14
public import RegexRel.SourceMatch.Trust.NativeUseSearchFrames14

/-! One search-head iteration reaches its real continuation. The deque
supplies the ID before the clock comparison. On the live arm, the
same ID supplies acceptance, witness reconstruction and the next
candidate transition. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchCaller14

open NativeDomainOwners14 (State)
open NativeUseSearchAccept14 (NeedlesAt witnessLayout acceptAddress)
open NativeUseSearchFrames14 (OwnedByte GraphsByte)
open NativeUseSearchKey14 (TableByte)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (Views GraphsAt)
open NativeUseSearchSupply14 (Current QueueAt LettersAt LetterByte take)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchQueueStore14 (Outside layout64)
open NativeUseSearchWitness14 (ParentAt parentAddress)
open NativeHeapGuard14 (Valid)
open NativeSuffix14 (Fence)
open NativeLoan14 (Place)
open RustSearchMachine (Query Profile)
open RustSearchStorage (Store Node StoreWF nodeAt)

def NeedleByte : (query : Query) → Views query → Nat → Prop
  | .single _, v, p => acceptAddress v ≤ p ∧ p < acceptAddress v+8
  | .product _ _ _, (a,b), p =>
      (acceptAddress a ≤ p ∧ p < acceptAddress a+8) ∨ (acceptAddress b ≤ p ∧ p < acceptAddress b+8)

theorem needles_frame {s t : State} {query : Query} {views : Views query}
    (needles : NeedlesAt s query views)
    (same : ∀ p, NeedleByte query views p → t.bytes p = s.bytes p) : NeedlesAt t query views := by
  cases query with
  | single g =>
    exact SameBytes.word (fun p lo hi => same p ⟨lo,hi⟩) needles
  | product kind left right =>
    obtain ⟨a,b⟩ := views
    exact ⟨SameBytes.word (fun p lo hi => same p (Or.inl ⟨lo,hi⟩)) needles.1,
      SameBytes.word (fun p lo hi => same p (Or.inr ⟨lo,hi⟩)) needles.2⟩

def ParentByte (s : State) (query : Query) (table p : Nat) : Prop :=
  (table ≤ p ∧ p < table+24) ∨
    ∃ h id, VecHeader14.read s.bytes table = some h ∧ id < h.len ∧
      let address := parentAddress (witnessLayout query table) h id
      address ≤ p ∧ p < address+12

theorem parent_frame {s t : State} {address : Nat} {incoming : Option (Nat × Scalar)}
    (known : ParentAt s.bytes address incoming) (same : SameBytes s.bytes t.bytes address 12) :
    ParentAt t.bytes address incoming := by
  have character : SameBytes s.bytes t.bytes (address+8) 4 := same.part (by omega) (by omega)
  cases known with
  | root scalar => exact .root (character.read_bytes.trans scalar)
  | child word scalar =>
    exact .child ((same.part (by omega) (by omega)).word word) (character.read_bytes.trans scalar)

theorem parents_frame {s t : State} {query : Query} {table : Nat} {store : Store query}
    (parents : NativeUseSearchWitness14.TableAt s (witnessLayout query table) store)
    (same : ∀ p, ParentByte s query table p → t.bytes p = s.bytes p) :
    NativeUseSearchWitness14.TableAt t (witnessLayout query table) store := by
  obtain ⟨h,loaded,size,fits,entries⟩ := parents.header
  have atTable : (witnessLayout query table).header = table := by cases query <;> rfl
  rw [atTable] at loaded
  have sameHeader : SameBytes s.bytes t.bytes table 24 := fun p lo hi => same p (Or.inl ⟨lo,hi⟩)
  have saved := sameHeader.read_header.trans loaded
  refine ⟨⟨h,atTable.symm ▸ saved,size,fits,?_⟩⟩
  intro id node selected
  have bound : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  exact parent_frame (entries id node selected) (fun p lo hi => same p (Or.inr ⟨h,id,loaded,bound,lo,hi⟩))

structure Deadline where
  config : Nat
  timeoutOffset : Nat

def Deadline.address (d : Deadline) : Nat := d.config+d.timeoutOffset

/-- Instant sampling is an external service. The comparison reads the
    configured timeout and uses the service's elapsed nanoseconds. -/
def Deadline.expired (d : Deadline) (s : State) (elapsed : Nat) : Option Bool := do
  let timeout ← NativeReceiverBytesLayout14.readWord s.bytes d.address
  return decide (1000000*timeout ≤ elapsed)

theorem Deadline.expired_exact {d : Deadline} {s : State} {timeout : Nat}
    (config : WordAt s.bytes d.address timeout) (elapsed : Nat) :
    d.expired s elapsed = some (decide (1000000*timeout ≤ elapsed)) := by
  simp [Deadline.expired,config.loaded]

def exhaustedBlock : Query → Nat
  | .single _ => 65
  | .product _ _ _ => 77

def timeoutBlock : Query → Nat
  | .single _ => 15
  | .product _ _ _ => 16

inductive Dispatch where
  | exhausted (block : Nat)
  | timeout (current : Current) (block : Nat)
  | expand (current : Current) (block : Nat)
  | found (current : Current) (word : String) (block : Nat)

def dispatch {rows} (cert : Accepting.Certificate rows) (s : State) (queue table : Nat)
    (d : Deadline) (elapsed : Nat) (query : Query) (views : Views query) : Option Dispatch := do
  match ← take s queue with
  | none => return .exhausted (exhaustedBlock query)
  | some current =>
    if ← d.expired current.state elapsed then return .timeout current (timeoutBlock query)
    else
      match ← NativeUseSearchAccept14.gate cert current.state table current.id query views with
      | .expand block => return .expand current block
      | .found word block => return .found current word block

theorem dispatch_empty {rows} (cert : Accepting.Certificate rows)
    {s : State} {queue table elapsed : Nat} {d : Deadline} {query : Query} {views : Views query}
    (empty : QueueAt s queue []) :
    dispatch cert s queue table d elapsed query views = some (.exhausted (exhaustedBlock query)) := by
  simp [dispatch,NativeUseSearchSupply14.take_empty empty]

structure HeadAt (s : State) (queue table : Nat) (d : Deadline) (timeout : Nat)
    (query : Query) (views : Views query) (store : Store query) : Prop where
  ring : QueueAt s queue store.queue
  keys : NativeUseSearchKey14.TableAt s table store
  needles : NeedlesAt s query views
  parents : NativeUseSearchWitness14.TableAt s (witnessLayout query table) store
  clock : WordAt s.bytes d.address timeout

structure Apart (s : State) (queue table : Nat) (d : Deadline)
    (query : Query) (views : Views query) : Prop where
  keys : ∀ p, TableByte query s table p → Outside (layout64 queue) p
  needles : ∀ p, NeedleByte query views p → Outside (layout64 queue) p
  parents : ∀ p, ParentByte s query table p → Outside (layout64 queue) p
  clock : ∀ p, d.address ≤ p → p < d.address+8 → Outside (layout64 queue) p

theorem head_some {rows} (cert : Accepting.Certificate rows)
    {s : State} {queue table timeout elapsed id : Nat} {d : Deadline} {query : Query} {views : Views query}
    {store : Store query} {reserve : RustSearchStorage.Reserve} {rest : List Nat}
    (atHead : HeadAt s queue table d timeout query views store)
    (apart : Apart s queue table d query views) (wf : StoreWF reserve store none)
    (pending : store.queue = id::rest) :
    ∃ current node, current.id = id ∧ nodeAt store id = some node ∧
      take s queue = some (some current) ∧
      HeadAt current.state queue table d timeout query views {store with queue := rest} ∧
      current.state.owners = s.owners ∧
      (∀ p, Outside (layout64 queue) p → current.state.bytes p = s.bytes p) ∧
      dispatch cert s queue table d elapsed query views =
        (if 1000000*timeout ≤ elapsed then some (.timeout current (timeoutBlock query))
        else (RustSearchMachine.queryBad query node.key).bind (fun bit =>
          if bit then (RustSearchWitness.witnessText store id).map
            (fun word => .found current word (NativeUseSearchAccept14.foundBlock query))
          else some (.expand current (NativeUseSearchAccept14.expandBlock query)))) := by
  obtain ⟨current,node,taken,isId,picked,keys,_,ring,owners,frame⟩ :=
    NativeUseSearchSupply14.take_current pending wf atHead.ring atHead.keys apart.keys
  have needles := needles_frame atHead.needles (fun p hit => frame p (apart.needles p hit))
  have parents := parents_frame atHead.parents (fun p hit => frame p (apart.parents p hit))
  have clock := SameBytes.word (fun p lo hi => frame p (apart.clock p lo hi)) atHead.clock
  have valid : RustSearchMachine.Valid query node.key := by
    apply wf.admitted
    apply (wf.synchronized node.key).mpr
    exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? picked))
  have freshKeys : NativeUseSearchKey14.TableAt current.state table {store with queue := rest} := ⟨keys.entries⟩
  have freshParents : NativeUseSearchWitness14.TableAt current.state
      (witnessLayout query table) {store with queue := rest} := ⟨parents.header⟩
  refine ⟨current,node,isId,picked,taken,⟨ring,freshKeys,needles,freshParents,clock⟩,owners,frame,?_⟩
  have gate := NativeUseSearchAccept14.gate_exact cert keys picked needles valid parents
  by_cases expired : 1000000*timeout ≤ elapsed
  · simp [dispatch,taken,Deadline.expired_exact clock,expired]
  · cases result : RustSearchMachine.queryBad query node.key with
    | none => simp [dispatch,taken,Deadline.expired_exact clock elapsed,expired,isId,gate,result]
    | some hit =>
      cases hit with
      | false => simp [dispatch,taken,Deadline.expired_exact clock elapsed,expired,isId,gate,result]
      | true =>
        cases text : RustSearchWitness.witnessText store id <;>
          simp [dispatch,taken,Deadline.expired_exact clock elapsed,expired,isId,gate,result,text]

theorem popped_graphs {query : Query} {s : State} {queue : Nat} {current : Current}
    {places : List Place} {views : Views query} {limit : Nat}
    (owners : current.state.owners = s.owners)
    (frame : ∀ p, Outside (layout64 queue) p → current.state.bytes p = s.bytes p)
    (heap : Valid s.bytes s.owners places) (fence : Fence s.bytes s.owners places limit)
    (graphs : GraphsAt s places query views)
    (ownersApart : ∀ p, OwnedByte s places p → Outside (layout64 queue) p)
    (graphApart : ∀ p, GraphsByte s query views p → Outside (layout64 queue) p)
    (suffixApart : ∀ p, limit ≤ p → Outside (layout64 queue) p) :
    Valid current.state.bytes current.state.owners places ∧
      Fence current.state.bytes current.state.owners places limit ∧
      GraphsAt current.state places query views := by
  have kept : NativeUseSearchFrames14.Frame s current.state places :=
    ⟨owners,fun p hit => frame p (ownersApart p hit)⟩
  exact ⟨kept.heap heap,kept.fence fence (fun p hi => frame p (suffixApart p hi)),
    NativeUseSearchFrames14.graphs_frame graphs heap kept (fun p hit => frame p (graphApart p hit))⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchCaller14
