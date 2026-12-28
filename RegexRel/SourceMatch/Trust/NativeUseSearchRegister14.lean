module

public import RegexRel.SourceMatch.Trust.NativeUseSearchCommitGrowth14

/-! Materialize a computed key in the temporary field vectors, then
    clone the physical key before invoking the visited continuation.
    The successor proof preserves the original key for node append. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchRegister14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child)
open NativeUseSearchCommit14 (Layout Outcome)
open NativeUseSearchCommitGrowth14 (StateAt After)
open NativeUseSearchEnqueue14 (ParentByte RingByte)
open NativeUseSearchKey14 (At KeyByte TableByte)
open NativeUseSearchKeyClone14 (Room Apart Bounded)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (layout64 slot_inside)
open RustSearchMachine (Key Profile Query)
open RustSearchStorage (Store Node)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Image Program)
open VecHeader14 (Header)

def StateByte (s : State) (l : Layout) (q : Descriptor) (addresses : List Nat)
    (query : Query) (p : Nat) : Prop :=
  TableByte query s l.table p ∨ ParentByte s query l.table p ∨ RingByte l.queue q p ∨
    ∃ a ∈ addresses, KeyByte query s a p

theorem state_frame {query : Query} {s t : State} {l : Layout} {q : Descriptor}
    {addresses : List Nat} {store : Store query} (known : StateAt s l q addresses store)
    (same : ∀ p, StateByte s l q addresses query p → t.bytes p = s.bytes p) :
    StateAt t l q addresses store := by
  refine ⟨NativeUseSearchEnqueue14.extended_frame known.nodes (fun p live => ?_),?_ ,
    known.visited.frame (fun a member p live => same p (Or.inr (Or.inr (Or.inr ⟨a,member,live⟩))))⟩
  · rcases live with key | parent
    · exact same p (Or.inl key)
    · exact same p (Or.inr (Or.inl parent))
  · have save (off : Nat) (fits : off+8 ≤ 32) : SameBytes s.bytes t.bytes (l.queue+off) 8 := by
      intro p lo hi
      exact same p (Or.inr (Or.inr (Or.inl (Or.inl ⟨by omega,by omega⟩))))
    refine ⟨(save 8 (by decide)).word known.ring.data,(save 0 (by decide)).word known.ring.capacity,
      (save 16 (by decide)).word known.ring.head,(save 24 (by decide)).word known.ring.len,
      known.ring.legal,known.ring.length,?_⟩
    intro i id selected
    have index := (List.getElem?_eq_some_iff.mp selected).1
    have size := known.ring.length
    have fit := known.ring.legal.1
    have positive : 0 < q.capacity := by omega
    obtain ⟨lo,hi⟩ := slot_inside positive i
    exact SameBytes.word (fun p start stop =>
      same p (Or.inr (Or.inr (Or.inl (Or.inr ⟨lo.trans start,stop.trans_le hi⟩)))))
      (known.ring.entries i id selected)

structure Layouts where
  temporary : NativeUseSearchKeyClone14.Layout
  visited : NativeUseSearchKeyClone14.Layout
  successor : NativeUseSearchPublish14.Plan

def child (allocation : Layouts) (parent : Nat) (letter : Scalar) : Child :=
  ⟨allocation.temporary.base,parent,letter⟩

def stage (program : Program) (query : Query) (s : State) (allocation : Layouts)
    (key : Key query) : Option State := do
  let published ← NativeUseSearchKeyClone14.publish s allocation.temporary query key
  NativeUseSearchKeyClone14.clone program published allocation.temporary.base allocation.visited query

def run (program : Program) (service : KeyServices14.Service) (query : Query) (s : State)
    (l : Layout) (addresses : List Nat) (allocation : Layouts) (parent : Nat)
    (letter : Scalar) (key : Key query) : Option Outcome := do
  let t ← stage program query s allocation key
  NativeUseSearchCommitGrowth14.commit program service query t l addresses allocation.visited.base
    (child allocation parent letter) allocation.successor

structure WriteRoom {query : Query} (s : State) (allocation : Layouts) (key : Key query) : Prop where
  bounds : Bounded query key
  original : Room allocation.temporary query key
  copy : Room allocation.visited query key
  sourceApart : ∀ t, NativeUseSearchKeyClone14.publish s allocation.temporary query key = some t →
    ∀ p, KeyByte query t allocation.temporary.base p → Apart allocation.visited query key p

theorem stage_exact {rows : List String} (im : Image rows)
    {query : Query} {s : State} {allocation : Layouts} {key : Key query}
    (space : WriteRoom s allocation key) :
    ∃ t, stage im.program query s allocation key = some t ∧
      At query t allocation.temporary.base key ∧ At query t allocation.visited.base key ∧
      t.owners = s.owners ∧ ∀ p, Apart allocation.temporary query key p →
        Apart allocation.visited query key p → t.bytes p = s.bytes p := by
  obtain ⟨published,stored,present,owners,frame⟩ := NativeUseSearchKeyClone14.publish_exact space.original space.bounds
  obtain ⟨t,cloned,copy,original,same,kept⟩ :=
    NativeUseSearchKeyClone14.clone_exact im present space.copy (space.sourceApart published stored)
  exact ⟨t,by simp [stage,stored,cloned],original,copy,same.trans owners,
    fun p forOriginal forCopy => (kept p forCopy).trans (frame p forOriginal)⟩

def Protected (s : State) (l : Layout) (q : Descriptor) (addresses : List Nat)
    (query : Query) (p : Nat) : Prop :=
  StateByte s l q addresses query p ∨ (l.stateLimit ≤ p ∧ p < l.stateLimit+8)

def outcomeState : Outcome → State
  | .duplicate s _ | .limit s _ | .queued _ s _ => s

theorem commit_frame {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header}
    {addresses : List Nat} {store : Store query} {key : Key query} {cloned limit : Nat}
    {child : Child} {plan : NativeUseSearchPublish14.Plan} {outcome : Outcome}
    (candidate : At query s cloned key) (physical : StateAt s l q addresses store)
    (config : WordAt s.bytes l.stateLimit limit) (loaded : VecHeader14.read s.bytes l.table = some h)
    (room : key ∉ store.visited → store.nodes.length < limit →
      NativeUseSearchPublish14.Ready s l.table l.queue plan h q child key store)
    (ran : NativeUseSearchCommitGrowth14.commit im.program service query s l addresses cloned child plan =
      some outcome) :
    ∀ p, plan.Outside query l.table l.queue h q p → (outcomeState outcome).bytes p = s.bytes p := by
  obtain ⟨v,header,size,_,_⟩ := physical.nodes.keys.entries
  have len : h.len = store.nodes.length :=
    (congrArg Header.len (Option.some.inj (loaded.symm.trans header))).trans size
  by_cases seen : key ∈ store.visited
  · have duplicate := NativeUseSearchVisited14.insert_duplicate im service candidate physical.visited seen
    simp [NativeUseSearchCommitGrowth14.commit,duplicate] at ran
    cases ran
    exact fun _ _ => rfl
  · obtain ⟨fresh,_⟩ := NativeUseSearchVisited14.insert_fresh im service candidate physical.visited seen
    by_cases full : limit ≤ store.nodes.length
    · simp [NativeUseSearchCommitGrowth14.commit,fresh,loaded,config.loaded,len,full] at ran
      cases ran
      exact fun _ _ => rfl
    · obtain ⟨t,published,_,_,_,frame⟩ := NativeUseSearchPublish14.run_exact (room seen (Nat.lt_of_not_ge full))
      simp [NativeUseSearchCommitGrowth14.commit,fresh,loaded,config.loaded,len,full,published] at ran
      cases ran
      exact frame

theorem run_refines {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header}
    {limit parent : Nat} {letter : Scalar} {addresses : List Nat} {before : RustSearchInit.State query}
    {node : Node query} {key : Key query} {allocation : Layouts}
    (profile : Profile query) (selected : RustSearchStorage.nodeAt before.store parent = some node)
    (computed : RustSearchMachine.step query profile node.key letter = some key)
    (physical : StateAt s l q addresses before.store) (config : WordAt s.bytes l.stateLimit limit)
    (loaded : VecHeader14.read s.bytes l.table = some h) (space : WriteRoom s allocation key)
    (separate : ∀ p, Protected s l q addresses query p →
      Apart allocation.temporary query key p ∧ Apart allocation.visited query key p)
    (visitedRoom : before.store.visited.length < (RustSearchStorage.forCap limit).visited)
    (queueRoom : before.store.queue.length ≤ before.store.nodes.length)
    (freshGeometry : ∀ t, stage im.program query s allocation key = some t →
      At query t allocation.temporary.base key →
      key ∉ before.store.visited → before.store.nodes.length < limit →
      NativeUseSearchPublish14.Ready t l.table l.queue allocation.successor h q
        (child allocation parent letter) key before.store)
    (retain : ∀ t, stage im.program query s allocation key = some t →
      ∀ a ∈ addresses++[allocation.visited.base], ∀ p, KeyByte query t a p →
        allocation.successor.Outside query l.table l.queue h q p) :
    ∃ outcome, run im.program service query s l addresses allocation parent letter key = some outcome ∧
      RustSearchSuccessor.attempt profile limit before parent letter =
        some (outcome.abstract before (child allocation parent letter) key) ∧
      After l q allocation.successor before (child allocation parent letter) key outcome ∧
      ∀ p, Apart allocation.temporary query key p → Apart allocation.visited query key p →
        allocation.successor.Outside query l.table l.queue h q p →
          (outcomeState outcome).bytes p = s.bytes p := by
  obtain ⟨t,ran,source,copy,_,frame⟩ := stage_exact im space
  have same (p : Nat) (live : Protected s l q addresses query p) : t.bytes p = s.bytes p :=
    frame p (separate p live).1 (separate p live).2
  have kept := state_frame physical (fun p live => same p (Or.inl live))
  have cap : WordAt t.bytes l.stateLimit limit :=
    SameBytes.word (fun p lo hi => same p (Or.inr ⟨lo,hi⟩)) config
  have reads : SameBytes s.bytes t.bytes l.table 24 :=
    fun p lo hi => same p (Or.inl (Or.inl (Or.inl ⟨lo,hi⟩)))
  have header := reads.read_header.trans loaded
  obtain ⟨outcome,committed,semantic,after⟩ :=
    NativeUseSearchCommitGrowth14.commit_refines im service profile selected computed copy kept
      cap header visitedRoom queueRoom
      (freshGeometry t ran source) (retain t ran)
  have afterFrame := commit_frame im service copy kept cap header (freshGeometry t ran source) committed
  exact ⟨outcome,by simp [run,ran,committed],semantic,after,fun p original cloned growth =>
    (afterFrame p growth).trans (frame p original cloned)⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchRegister14
