module

public import RegexRel.SourceMatch.Trust.NativeUseSearchCommit14
public import RegexRel.SourceMatch.Trust.NativeUseSearchPublish14

/-! Refine the successor operation through both allocation branches.
    A fresh key's byte geometry suffices to construct the new node
    and queue image. Duplicate and limit exits use neither reply. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchCommitGrowth14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child Extended)
open NativeUseSearchCommit14 (Layout Outcome)
open NativeUseSearchKey14 (At KeyByte)
open NativeUseSearchPublish14 (Plan)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (layout64)
open NativeUseSearchVisited14 (VisitedAt)
open RustSearchMachine (Key Profile Query)
open RustSearchStorage (Store Node)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Image Program)
open VecHeader14 (Header)

def commit (program : Program) (service : KeyServices14.Service) (query : Query)
    (s : State) (l : Layout) (addresses : List Nat) (cloned : Nat) (child : Child)
    (plan : Plan) : Option Outcome := do
  let (fresh,after) ← NativeUseSearchVisited14.insert program service s query cloned addresses
  if !fresh then return .duplicate s after
  else
    let nodes ← VecHeader14.read s.bytes l.table
    let limit ← NativeReceiverBytesLayout14.readWord s.bytes l.stateLimit
    if limit ≤ nodes.len then return .limit s after
    else
      let (id,next) ← NativeUseSearchPublish14.run query s l.table l.queue child plan
      return .queued id next after

structure StateAt {query : Query} (s : State) (l : Layout) (q : Descriptor)
    (addresses : List Nat) (store : Store query) : Prop where
  nodes : Extended s l.table store
  ring : NativeUseSearchQueue14.At s.bytes (layout64 l.queue) q store.queue
  visited : VisitedAt s query addresses store.visited

def Attempt.store {query : Query} : RustSearchSuccessor.Attempt query → Store query
  | .duplicate after | .limit after | .queued _ after => after.store

def After {query : Query} (l : Layout) (q : Descriptor) (plan : Plan) (before : RustSearchInit.State query)
    (child : Child) (key : Key query) (outcome : Outcome) : Prop :=
  let store := Attempt.store (outcome.abstract before child key)
  match outcome with
  | .duplicate s addresses | .limit s addresses => StateAt s l q addresses store
  | .queued _ s addresses =>
    StateAt s l (NativeUseSearchQueuePush14.extended (plan.queue.descriptor q)) addresses store

theorem commit_refines {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header}
    {cloned limit : Nat} {addresses : List Nat} {before : RustSearchInit.State query}
    {node : Node query} {key : Key query} {child : Child} {plan : Plan}
    (profile : Profile query)
    (selected : RustSearchStorage.nodeAt before.store child.parent = some node)
    (computed : RustSearchMachine.step query profile node.key child.scalar = some key)
    (held : At query s cloned key) (physical : StateAt s l q addresses before.store)
    (config : WordAt s.bytes l.stateLimit limit) (loaded : VecHeader14.read s.bytes l.table = some h)
    (visitedRoom : before.store.visited.length < (RustSearchStorage.forCap limit).visited)
    (queueRoom : before.store.queue.length ≤ before.store.nodes.length)
    (freshGeometry : key ∉ before.store.visited → before.store.nodes.length < limit →
      NativeUseSearchPublish14.Ready s l.table l.queue plan h q child key before.store)
    (retain : ∀ a ∈ addresses++[cloned], ∀ p, KeyByte query s a p →
      plan.Outside query l.table l.queue h q p) :
    ∃ outcome, commit im.program service query s l addresses cloned child plan = some outcome ∧
      RustSearchSuccessor.attempt profile limit before child.parent child.scalar =
        some (outcome.abstract before child key) ∧ After l q plan before child key outcome := by
  let reserve := RustSearchStorage.forCap limit
  obtain ⟨v,header,size,_,_⟩ := physical.nodes.keys.entries
  have len : h.len = before.store.nodes.length :=
    (congrArg Header.len (Option.some.inj (loaded.symm.trans header))).trans size
  by_cases seen : key ∈ before.store.visited
  · have already := NativeUseSearchVisited14.insert_duplicate im service held physical.visited seen
    have duplicate := (RustSearchStorage.visited_insert_contract reserve before.store key).1 seen
    refine ⟨.duplicate s addresses,by simp [commit,already],?_,physical⟩
    simp only [RustSearchSuccessor.attempt,selected,computed,Bind.bind,Option.bind_some]
    rw [duplicate]
    rfl
  · let inserted := {before.store with visited := before.store.visited++[key]}
    have insert : RustSearchStorage.visitedInsert reserve before.store key = some (true,inserted) :=
      (RustSearchStorage.visited_insert_contract reserve before.store key).2.1 seen visitedRoom
    obtain ⟨didInsert,insertedAt⟩ := NativeUseSearchVisited14.insert_fresh im service held physical.visited seen
    by_cases full : limit ≤ before.store.nodes.length
    · refine ⟨.limit s (addresses++[cloned]),
        by simp [commit,didInsert,loaded,config.loaded,len,full],?_,?_⟩
      · simp only [RustSearchSuccessor.attempt,selected,computed,Option.bind_some,Bind.bind]
        rw [insert]
        simp [inserted,full,Outcome.abstract]
      · exact ⟨⟨⟨physical.nodes.keys.entries⟩,⟨physical.nodes.parents.header⟩⟩,
          physical.ring,insertedAt⟩
    · have spare : before.store.nodes.length < limit := Nat.lt_of_not_ge full
      obtain ⟨t,published,nodes,ring,_,frame⟩ :=
        NativeUseSearchPublish14.run_exact (freshGeometry seen spare)
      let childNode : Node query := ⟨key,some (child.parent,child.scalar)⟩
      let appended : Store query := {inserted with nodes := inserted.nodes++[childNode]}
      have written : RustSearchStorage.nodeAppend reserve inserted childNode =
          some (before.store.nodes.length,appended) := by
        simp [RustSearchStorage.nodeAppend,reserve,RustSearchStorage.forCap,inserted,appended,spare]
      have bound : before.store.nodes.length < appended.nodes.length := by simp [appended,inserted]
      have room : appended.queue.length < reserve.queue := queueRoom.trans_lt spare
      have pending := (RustSearchStorage.queue_push_pop_contract reserve appended before.store.nodes.length).1 bound room
      have below : ¬ limit ≤ inserted.nodes.length := full
      refine ⟨.queued before.store.nodes.length t (addresses++[cloned]),
        by simp [commit,didInsert,loaded,config.loaded,len,full,published],?_,?_⟩
      · simp only [RustSearchSuccessor.attempt,selected,computed,Bind.bind,Option.bind_some]
        rw [insert]
        change (if limit ≤ inserted.nodes.length then _ else _) = _
        rw [ite_eq_right below,written]
        change (RustSearchStorage.queuePush reserve appended before.store.nodes.length).bind _ = _
        rw [pending]
        rfl
      · exact ⟨⟨⟨nodes.keys.entries⟩,⟨nodes.parents.header⟩⟩,ring,
          insertedAt.frame (fun a member p live => frame p (retain a member p live))⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchCommitGrowth14
