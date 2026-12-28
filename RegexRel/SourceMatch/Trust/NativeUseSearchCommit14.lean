module

public import RegexRel.SourceMatch.Trust.NativeUseSearchEnqueue14
public import RegexRel.SourceMatch.Trust.NativeUseSearchKeyClone14
public import RegexRel.SourceMatch.Trust.NativeUseSearchVisited14
public import RegexRel.RustSearchSuccessor

/-! The successor continuation clones the generated key for the visited
    service. A duplicate rejoins the scan. A fresh key reaches the
    configured state bound before the original key can enter the node
    vector. A successful append publishes its ID to the deque. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchCommit14

open NativeDomainOwners14 (State)
open NativeUseSearchAppend14 (Child)
open NativeUseSearchKey14 (At KeyByte)
open NativeUseSearchKeyClone14 (Apart Room)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchVisited14 (VisitedAt)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store)
open SourceRelation.Checked.CapturedKeys14 (Image Program)
open SourceRelation.Checked

structure Layout where
  table : Nat
  queue : Nat
  stateLimit : Nat

inductive Outcome where
  | duplicate (state : State) (addresses : List Nat)
  | limit (state : State) (addresses : List Nat)
  | queued (id : Nat) (state : State) (addresses : List Nat)

def commit (program : Program) (service : KeyServices14.Service) (query : Query) (s : State)
    (l : Layout) (addresses : List Nat) (cloned : Nat) (child : Child)
    (allocation : Option (Nat × Nat)) : Option Outcome := do
  let (fresh,after) ← NativeUseSearchVisited14.insert program service s query cloned addresses
  if !fresh then return .duplicate s after
  else
    let nodes ← VecHeader14.read s.bytes l.table
    let limit ← NativeReceiverBytesLayout14.readWord s.bytes l.stateLimit
    if limit ≤ nodes.len then return .limit s after
    else
      let (id,next) ← NativeUseSearchEnqueue14.runWithGrowth query s l.table l.queue child allocation
      return .queued id next after

def run (program : Program) (service : KeyServices14.Service) (query : Query) (s : State)
    (l : Layout) (addresses : List Nat) (cloned : NativeUseSearchKeyClone14.Layout) (child : Child)
    (allocation : Option (Nat × Nat)) : Option Outcome := do
  let copy ← NativeUseSearchKeyClone14.clone program s child.source cloned query
  commit program service query copy l addresses cloned.base child allocation

theorem clone_ready {rows : List String} (im : Image rows)
    {query : Query} {s : State} {l : Layout} {addresses : List Nat} {store : Store query}
    {cloned : NativeUseSearchKeyClone14.Layout} {child : Child} {key : Key query}
    (present : At query s child.source key) (room : Room cloned query key)
    (separate : ∀ p, KeyByte query s child.source p → Apart cloned query key p)
    (visited : VisitedAt s query addresses store.visited)
    (keep : ∀ a ∈ addresses, ∀ p, KeyByte query s a p → Apart cloned query key p)
    (nodes : NativeUseSearchAppend14.Extended s l.table store)
    (nodesKeep : ∀ p, NativeUseSearchKey14.TableByte query s l.table p ∨
      NativeUseSearchEnqueue14.ParentByte s query l.table p → Apart cloned query key p) :
    ∃ t, NativeUseSearchKeyClone14.clone im.program s child.source cloned query = some t ∧
      At query t cloned.base key ∧ At query t child.source key ∧
      VisitedAt t query addresses store.visited ∧
      NativeUseSearchAppend14.Extended t l.table store ∧ t.owners = s.owners ∧
      ∀ p, Apart cloned query key p → t.bytes p = s.bytes p := by
  obtain ⟨t,ran,new,old,owners,frame⟩ :=
    NativeUseSearchKeyClone14.clone_exact im present room separate
  exact ⟨t,ran,new,old,visited.frame (fun a member p live => frame p (keep a member p live)),
    NativeUseSearchEnqueue14.extended_frame nodes (fun p live => frame p (nodesKeep p live)),
    owners,frame⟩

theorem duplicate_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {cloned : Nat} {addresses : List Nat}
    {store : Store query} {key : Key query} {child : Child} {allocation : Option (Nat × Nat)}
    (held : At query s cloned key) (cells : VisitedAt s query addresses store.visited)
    (duplicate : key ∈ store.visited) :
    commit im.program service query s l addresses cloned child allocation = some (.duplicate s addresses) := by
  simp [commit,NativeUseSearchVisited14.insert_duplicate im service held cells duplicate]

theorem limit_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {cloned limit : Nat} {addresses : List Nat}
    {store : Store query} {key : Key query} {child : Child} {allocation : Option (Nat × Nat)}
    (held : At query s cloned key) (cells : VisitedAt s query addresses store.visited)
    (fresh : key ∉ store.visited) (config : WordAt s.bytes l.stateLimit limit)
    (nodes : NativeUseSearchKey14.TableAt s l.table store) (full : limit ≤ store.nodes.length) :
    commit im.program service query s l addresses cloned child allocation =
      some (.limit s (addresses++[cloned])) ∧
      VisitedAt s query (addresses++[cloned]) (store.visited++[key]) := by
  obtain ⟨ran,visited⟩ := NativeUseSearchVisited14.insert_fresh im service held cells fresh
  obtain ⟨h,loaded,size,_,_⟩ := nodes.entries
  exact ⟨by simp [commit,ran,loaded,config.loaded,size,full],visited⟩

theorem queued_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s t : State} {l : Layout} {cloned limit : Nat} {addresses : List Nat}
    {store : Store query} {key : Key query} {child : Child} {allocation : Option (Nat × Nat)}
    (held : At query s cloned key) (cells : VisitedAt s query addresses store.visited)
    (fresh : key ∉ store.visited) (config : WordAt s.bytes l.stateLimit limit)
    (nodes : NativeUseSearchKey14.TableAt s l.table store) (space : store.nodes.length < limit)
    (pushed : NativeUseSearchEnqueue14.runWithGrowth query s l.table l.queue child allocation =
      some (store.nodes.length,t))
    (same : ∀ a ∈ addresses++[cloned], ∀ p, KeyByte query s a p → t.bytes p = s.bytes p) :
    commit im.program service query s l addresses cloned child allocation =
      some (.queued store.nodes.length t (addresses++[cloned])) ∧
      VisitedAt t query (addresses++[cloned]) (store.visited++[key]) := by
  obtain ⟨ran,visited⟩ := NativeUseSearchVisited14.insert_fresh im service held cells fresh
  obtain ⟨h,loaded,size,_,_⟩ := nodes.entries
  exact ⟨by simp [commit,ran,loaded,config.loaded,size,Nat.not_le_of_gt space,pushed],
    visited.frame same⟩

/-- Forget the byte heap and retain the changes to the logical search
    store. The clock poll has already taken place in the caller. -/
def Outcome.abstract {query : Query} (before : RustSearchInit.State query) (child : Child)
    (key : Key query) (outcome : Outcome) : RustSearchSuccessor.Attempt query :=
  let advanced := {before with generated := before.generated+1}
  let inserted := {before.store with visited := before.store.visited++[key]}
  match outcome with
  | .duplicate _ _ => .duplicate advanced
  | .limit _ _ => .limit {advanced with store := inserted}
  | .queued id _ _ => .queued id {advanced with store := {inserted with
      nodes := inserted.nodes++[⟨key,some (child.parent,child.scalar)⟩]
      queue := inserted.queue++[id]}}

theorem commit_refines {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {cloned limit : Nat} {addresses : List Nat}
    {before : RustSearchInit.State query} {node : RustSearchStorage.Node query}
    {key : Key query} {child : Child} {allocation : Option (Nat × Nat)}
    (profile : RustSearchMachine.Profile query)
    (selected : RustSearchStorage.nodeAt before.store child.parent = some node)
    (computed : RustSearchMachine.step query profile node.key child.scalar = some key)
    (held : At query s cloned key) (cells : VisitedAt s query addresses before.store.visited)
    (config : WordAt s.bytes l.stateLimit limit)
    (nodes : NativeUseSearchKey14.TableAt s l.table before.store)
    (visitedRoom : before.store.visited.length < (RustSearchStorage.forCap limit).visited)
    (queueRoom : before.store.queue.length ≤ before.store.nodes.length)
    (pushFresh : key ∉ before.store.visited → before.store.nodes.length < limit →
      ∃ t, NativeUseSearchEnqueue14.runWithGrowth query s l.table l.queue child allocation =
        some (before.store.nodes.length,t)) :
    ∃ outcome, commit im.program service query s l addresses cloned child allocation = some outcome ∧
      RustSearchSuccessor.attempt profile limit before child.parent child.scalar =
        some (outcome.abstract before child key) := by
  let reserve := RustSearchStorage.forCap limit
  by_cases seen : key ∈ before.store.visited
  · refine ⟨.duplicate s addresses,duplicate_exact im service held cells seen,?_⟩
    have duplicate := (RustSearchStorage.visited_insert_contract reserve before.store key).1 seen
    simp only [RustSearchSuccessor.attempt,selected,computed,Bind.bind,Option.bind_some]
    rw [duplicate]
    rfl
  · let inserted := {before.store with visited := before.store.visited++[key]}
    have insert : RustSearchStorage.visitedInsert reserve before.store key = some (true,inserted) :=
      (RustSearchStorage.visited_insert_contract reserve before.store key).2.1 seen visitedRoom
    by_cases full : limit ≤ before.store.nodes.length
    · refine ⟨.limit s (addresses++[cloned]),(limit_exact im service held cells seen config nodes full).1,?_⟩
      simp only [RustSearchSuccessor.attempt,selected,computed,Option.bind_some,Bind.bind]
      rw [insert]
      simp [inserted,full,Outcome.abstract]
    · have spare : before.store.nodes.length < limit := Nat.lt_of_not_ge full
      obtain ⟨t,pushed⟩ := pushFresh seen spare
      let childNode : RustSearchStorage.Node query := ⟨key,some (child.parent,child.scalar)⟩
      let appended : Store query := {inserted with nodes := inserted.nodes++[childNode]}
      have written : RustSearchStorage.nodeAppend reserve inserted childNode =
          some (before.store.nodes.length,appended) := by
        simp [RustSearchStorage.nodeAppend,reserve,RustSearchStorage.forCap,inserted,appended,spare]
      have bound : before.store.nodes.length < appended.nodes.length := by simp [appended,inserted]
      have room : appended.queue.length < reserve.queue := queueRoom.trans_lt spare
      have pending := (RustSearchStorage.queue_push_pop_contract reserve appended before.store.nodes.length).1 bound room
      have below : ¬limit ≤ inserted.nodes.length := full
      refine ⟨.queued before.store.nodes.length t (addresses++[cloned]),
        ?_,?_⟩
      · obtain ⟨ran,_⟩ := NativeUseSearchVisited14.insert_fresh im service held cells seen
        obtain ⟨h,loaded,size,_,_⟩ := nodes.entries
        simp [commit,ran,loaded,config.loaded,size,full,pushed]
      · simp only [RustSearchSuccessor.attempt,selected,computed,Bind.bind,Option.bind_some]
        rw [insert]
        change (if limit ≤ inserted.nodes.length then _ else _) = _
        rw [ite_eq_right below]
        rw [written]
        change (RustSearchStorage.queuePush reserve appended before.store.nodes.length).bind _ = _
        rw [pending]
        rfl

end RegexRel.SourceMatch.Trust.NativeUseSearchCommit14
