module

public import RegexRel.RustReverseFifoDriver

@[expose] public section

namespace RegexRel.RustReverseFifoLayers

open RustReverseFifo RustReverseFifoDriver
open RustReverseSearch (DagNode addEqualDepth)

theorem register_transport_nodes {S : Type} [DecidableEq S] (cap : Nat)
    (source model after : QueueState S) (depth parent : Nat) (letter : Scalar) (destination : S)
    (same : model.nodes = source.nodes)
    (ran : register cap source depth parent letter destination = .accepted after) :
    ∃ linked, register cap model depth parent letter destination = .accepted linked ∧
      linked.nodes = after.nodes := by
  cases located : locate source.nodes destination with
  | some id =>
    let updated := source.nodes.modify id (fun row => addEqualDepth row depth (parent,letter))
    have result : after.nodes = updated := by
      simp [register,located] at ran
      rw [← ran]
    let linked := {model with nodes := updated,transitions := model.transitions+1}
    exact ⟨linked,by simp [register,same,located,linked,updated],result.symm⟩
  | none =>
    by_cases room : source.nodes.length < cap
    · let updated := source.nodes ++ [⟨destination,depth,[(parent,letter)]⟩]
      have result : after.nodes = updated := by
        simp [register,located,room] at ran
        rw [← ran]
      let linked := {model with
        nodes := updated
        pending := model.pending ++ [source.nodes.length]
        transitions := model.transitions+1}
      exact ⟨linked,by simp [register,same,located,room,linked,updated],result.symm⟩
    · simp [register,located,room] at ran

theorem scan_transport_nodes {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (samples : List (Scalar × Nat))
    (source model after : QueueState S) (same : model.nodes = source.nodes)
    (ran : scanEdges machine cap deadline parent node samples source = .done after) :
    ∃ linked, scanEdges machine cap deadline parent node samples model = .done linked ∧
      linked.nodes = after.nodes := by
  induction samples generalizing source model with
  | nil =>
    obtain rfl := Expansion.done.inj ran
    exact ⟨model,rfl,same⟩
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases observed : register cap source (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit _ => simp [scanEdges,late,observed] at ran
      | accepted middle =>
        obtain ⟨linked,updated,kept⟩ := register_transport_nodes cap source model middle _ _ _ _ same observed
        obtain ⟨final,recorded,exactNodes⟩ := ih middle linked kept
          (by simpa [scanEdges,late,observed] using ran)
        exact ⟨final,by simp [scanEdges,late,updated,recorded],exactNodes⟩

theorem expanding_poll_exact {S : Type} (machine : Machine Scalar S) (deadline elapsed : Nat)
    (before popped : QueueState S) (parent : Nat) (node : DagNode S)
    (ran : poll machine deadline elapsed before = .expand parent node popped) :
    ∃ pending, before.pending = parent :: pending ∧ elapsed < deadline ∧
      before.nodes[parent]? = some node ∧ before.hitDepth = none ∧ machine.accept node.key = false ∧
      popped = {before with pending} := by
  cases fifo : before.pending with
  | nil =>
    by_cases empty : before.targets.isEmpty <;> simp [poll,fifo,empty] at ran
  | cons id rest =>
    by_cases expired : deadline ≤ elapsed
    · simp [poll,fifo,expired] at ran
    · cases stored : before.nodes[id]? with
      | none => simp [poll,fifo,expired,stored] at ran
      | some current =>
        by_cases accepts : machine.accept current.key
        · cases hit : before.hitDepth with
          | none => simp [poll,fifo,expired,stored,accepts,hit] at ran
          | some depth =>
            by_cases beyond : depth < current.depth <;>
              simp [poll,fifo,expired,stored,accepts,hit,beyond] at ran
        · cases hit : before.hitDepth with
          | none =>
            have same : Poll.expand id current {before with pending := rest} = .expand parent node popped := by
              simpa [poll,fifo,expired,stored,accepts,hit] using ran
            obtain ⟨rfl,rfl,rfl⟩ := Poll.expand.inj same
            exact ⟨rest,rfl,Nat.lt_of_not_ge expired,stored,rfl,Bool.eq_false_of_not_eq_true accepts,by simp [hit]⟩
          | some depth =>
            by_cases beyond : depth < current.depth <;>
              simp [poll,fifo,expired,stored,accepts,hit,beyond] at ran

/-- This evidence records actual pops and edge scans for consecutive rejecting
nodes of one depth. The graph projection deliberately ignores pending IDs. -/
inductive ExpandedPops {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) :
    List S → QueueState S → QueueState S → Prop where
  | empty (state : QueueState S) : ExpandedPops machine letters cap deadline depth [] state state
  | pop {parent : Nat} {node : DagNode S} {observed : Observation} {edges : List (Scalar × Nat)}
      {keys : List S} {before popped middle after : QueueState S}
      (labeled : node.depth = depth)
      (observedPop : poll machine deadline observed.popTime before = .expand parent node popped)
      (sampled : sampleEdges (letters node.key) observed.edgeTimes = some edges)
      (expanded : scanEdges machine cap deadline parent node edges popped = .done middle)
      (rest : ExpandedPops machine letters cap deadline depth keys middle after) :
      ExpandedPops machine letters cap deadline depth (node.key :: keys) before after

theorem expanded_pops_construct_layer {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) {keys : List S}
    {source model after : QueueState S}
    (trace : ExpandedPops machine letters cap deadline depth keys source after)
    (same : model.nodes = source.nodes) :
    ∃ linked, ExpandedLayer machine letters cap deadline depth keys model linked ∧
      linked.nodes = after.nodes := by
  induction trace generalizing model with
  | empty state => exact ⟨model,.empty model,same⟩
  | @pop parent node observed edges keys before popped middle after labeled polled sampled expanded rest ih =>
    obtain ⟨pending,_,_,read,_,_,rfl⟩ := expanding_poll_exact machine deadline observed.popTime
      before popped parent node polled
    have observedKey : model.nodes[parent]? = some node := by rw [same]; exact read
    obtain ⟨linked,ran,kept⟩ := scan_transport_nodes machine cap deadline parent node edges
      {before with pending} model middle same expanded
    obtain ⟨final,later,identical⟩ := ih kept
    exact ⟨final,.visited labeled observedKey (sampled_edges_exact sampled).1 ran later,identical⟩

/-- The prefix consumes the same observations as the dispatcher and ends
immediately after the first accepting pop, before draining that depth. -/
inductive FirstHit {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline : Nat) :
    List Observation → QueueState S → List Observation → QueueState S → Prop where
  | hit {observation : Observation} {suffix : List Observation} {state : QueueState S}
      {id : Nat} {node : DagNode S} {rest : List Nat}
      (fifo : state.pending = id :: rest) (row : state.nodes[id]? = some node)
      (onTime : observation.popTime < deadline) (accepts : machine.accept node.key = true) :
      FirstHit machine letters cap deadline (observation :: suffix) state suffix
        {state with pending := rest,hitDepth := some node.depth,targets := state.targets ++ [id]}
  | reject {observation : Observation} {more suffix : List Observation}
      {before popped expanded atHit : QueueState S} {id : Nat} {node : DagNode S}
      {edges : List (Scalar × Nat)}
      (polled : poll machine deadline observation.popTime before = .expand id node popped)
      (sampled : sampleEdges (letters node.key) observation.edgeTimes = some edges)
      (scanned : scanEdges machine cap deadline id node edges popped = .done expanded)
      (later : FirstHit machine letters cap deadline more expanded suffix atHit) :
      FirstHit machine letters cap deadline (observation :: more) before suffix atHit

theorem successful_run_has_first_hit {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline : Nat) (observations : List Observation)
    (state after : QueueState S) (unhit : state.hitDepth = none) (empty : state.targets = [])
    (reported : run machine letters cap deadline observations state = .found after) :
    ∃ suffix atHit, FirstHit machine letters cap deadline observations state suffix atHit ∧
      run machine letters cap deadline suffix atHit = .found after := by
  induction observations generalizing state with
  | nil =>
    cases fifo : state.pending <;> simp [run,fifo,empty] at reported
  | cons observation more ih =>
    cases fifo : state.pending with
    | nil => simp [run,fifo,empty] at reported
    | cons id rest =>
      by_cases expired : deadline ≤ observation.popTime
      · simp [run,poll,fifo,expired] at reported
      · have timely := Nat.lt_of_not_ge expired
        cases stored : state.nodes[id]? with
        | none => simp [run,poll,fifo,expired,stored] at reported
        | some node =>
          cases accepts : machine.accept node.key with
          | true =>
            exact ⟨more,_,.hit fifo stored timely accepts,
              (run_at_first_target machine letters cap deadline state id node rest observation more
                fifo stored timely unhit accepts).symm.trans reported⟩
          | false =>
            let active := {state with pending := rest}
            have polled : poll machine deadline observation.popTime state = .expand id node active := by
              simp [poll,fifo,expired,stored,unhit,accepts,active]
            cases sampled : sampleEdges (letters node.key) observation.edgeTimes with
            | none => simp [run,fifo,polled,sampled] at reported
            | some edges =>
              cases scanned : scanEdges machine cap deadline id node edges active with
              | timedOut stopped => simp [run,fifo,polled,sampled,scanned] at reported
              | stateLimit stopped => simp [run,fifo,polled,sampled,scanned] at reported
              | done next =>
                have reduced : run machine letters cap deadline more next = .found after := by
                  simpa only [run,fifo,polled,sampled,scanned] using reported
                obtain ⟨_,_,sameTargets,sameDepth⟩ :=
                  observed_scan_count machine cap deadline id node edges active next scanned
                obtain ⟨suffix,atHit,earlier,later⟩ := ih next (sameDepth.trans unhit)
                  (sameTargets.trans empty) reduced
                exact ⟨suffix,atHit,.reject polled sampled scanned earlier,later⟩

def RecordedSuccessor {S : Type} (machine : Machine Scalar S)
    (state : QueueState S) (parent : Nat) (node : DagNode S) (letter : Scalar) : Prop :=
  ∃ (id : Nat) (target : DagNode S), state.nodes[id]? = some target ∧
    target.key = machine.step node.key letter ∧ target.depth ≤ node.depth+1 ∧
    (target.depth = node.depth+1 → (parent,letter) ∈ target.incoming)

theorem recorded_successor_retained {S : Type} {machine : Machine Scalar S}
    {state after : QueueState S} {parent : Nat} {node : DagNode S} {letter : Scalar}
    (retained : Retains state after) (known : RecordedSuccessor machine state parent node letter) :
    RecordedSuccessor machine after parent node letter := by
  obtain ⟨id,target,stored,correct,within,shortest⟩ := known
  obtain ⟨saved,read,key,depth,edges⟩ := retained id target stored
  exact ⟨id,saved,read,key.trans correct,by simpa [depth] using within,
    fun arrival => edges _ (shortest (depth.symm.trans arrival))⟩

theorem register_records_successor {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap parent : Nat) (node : DagNode S) (letter : Scalar) (state after : QueueState S)
    (bounded : DepthCeiling state (node.depth+1))
    (ran : register cap state (node.depth+1) parent letter (machine.step node.key letter) = .accepted after) :
    RecordedSuccessor machine after parent node letter := by
  cases found : locate state.nodes (machine.step node.key letter) with
  | none =>
    obtain ⟨_,read,_⟩ := register_fresh cap state after _ _ _ _ found ran
    exact ⟨state.nodes.length,_,read,rfl,Nat.le_refl _,by simp⟩
  | some id =>
    obtain ⟨old,saved,read,stored,known,key,depth,edges,_⟩ :=
      register_existing cap state after _ parent id _ _ found ran
    exact ⟨id,saved,stored,key.trans known,by simpa [depth] using bounded id old read,
      fun shortest => (edges _).mpr (Or.inr ⟨shortest.symm.trans depth,rfl⟩)⟩

theorem expanded_successors {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (samples : List (Scalar × Nat))
    (state after : QueueState S) (ordered : DepthOrdered state)
    (bounded : DepthCeiling state (node.depth+1))
    (ran : scanEdges machine cap deadline parent node samples state = .done after) :
    ∀ letter ∈ samples.map Prod.fst, RecordedSuccessor machine after parent node letter := by
  induction samples generalizing state with
  | nil => intro letter listed; cases listed
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases registered : register cap state (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit _ => simp [scanEdges,late,registered] at ran
      | accepted middle =>
        have rest : scanEdges machine cap deadline parent node tail middle = .done after := by
          simpa [scanEdges,late,registered] using ran
        intro edge listed
        rcases List.mem_cons.mp listed with rfl | later
        · exact recorded_successor_retained (scan_retains_prior_rows machine cap deadline parent node tail
            middle after rest) (register_records_successor machine cap parent node _ state middle bounded registered)
        · obtain ⟨sorted,ceiling⟩ := registration_depth_order cap state middle _ _ _ _ ordered bounded registered
          exact ih middle sorted ceiling rest edge later

def RetiredEdges {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) (next : Nat) : Prop :=
  ∀ (id : Nat) (row : DagNode S), id < next → state.nodes[id]? = some row →
    ∀ letter ∈ letters row.key, RecordedSuccessor machine state id row letter

def RetiredReject {S : Type} (machine : Machine Scalar S) (state : QueueState S) (next : Nat) : Prop :=
  ∀ (id : Nat) (row : DagNode S), id < next → state.nodes[id]? = some row → machine.accept row.key = false

theorem expand_retired_inventory {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline next : Nat) (node : DagNode S)
    (samples : List (Scalar × Nat)) (state after : QueueState S)
    (front : state.nodes[next]? = some node) (miss : machine.accept node.key = false)
    (alphabet : samples.map Prod.fst = letters node.key) (ordered : DepthOrdered state)
    (bounded : DepthCeiling state (node.depth+1))
    (ran : scanEdges machine cap deadline next node samples state = .done after)
    (covered : RetiredEdges machine letters state next) (rejected : RetiredReject machine state next) :
    RetiredEdges machine letters after (next+1) ∧ RetiredReject machine after (next+1) := by
  have retained := scan_retains_prior_rows machine cap deadline next node samples state after ran
  have previously (id : Nat) (row : DagNode S) (old : id ≤ next) (read : after.nodes[id]? = some row) :
      ∃ prior : DagNode S, state.nodes[id]? = some prior ∧ row.key = prior.key ∧ row.depth = prior.depth := by
    have inside := (List.getElem?_eq_some_iff.mp front).1
    have inRange : id < state.nodes.length := by omega
    obtain ⟨saved,observed,key,depth,_⟩ := retained id state.nodes[id] (List.getElem?_eq_getElem inRange)
    have same := Option.some.inj (read.symm.trans observed)
    subst row
    exact ⟨state.nodes[id],List.getElem?_eq_getElem inRange,key,depth⟩
  refine ⟨?_,?_⟩
  · intro id row past stored letter allowed
    obtain ⟨prior,before,key,depth⟩ := previously id row (by omega) stored
    have priorLetter : letter ∈ letters prior.key := by simpa [key] using allowed
    have present : RecordedSuccessor machine after id prior letter := by
      by_cases current : id = next
      · subst id
        obtain rfl := Option.some.inj (front.symm.trans before)
        exact expanded_successors machine cap deadline next node samples state after ordered bounded ran
          letter (by rw [alphabet]; exact priorLetter)
      · exact recorded_successor_retained retained (covered id prior (by omega) before letter priorLetter)
    simpa only [RecordedSuccessor,key,depth] using present
  · intro id row past stored
    obtain ⟨prior,before,key,_⟩ := previously id row (by omega) stored
    rw [key]
    by_cases current : id = next
    · subst id
      obtain rfl := Option.some.inj (front.symm.trans before)
      exact miss
    · exact rejected id prior (by omega) before

structure Rooted {S : Type} (machine : Machine Scalar S) (state : QueueState S) : Prop where
  root : ∃ row, state.nodes[0]? = some row ∧ row.key = machine.start ∧ row.depth = 0
  edge : ∀ (id : Nat) (row : DagNode S), id ≠ 0 → state.nodes[id]? = some row → row.incoming ≠ []

theorem register_rooted {S : Type} [DecidableEq S] (machine : Machine Scalar S) (cap depth parent : Nat)
    (letter : Scalar) (destination : S) (state after : QueueState S)
    (rooted : Rooted machine state)
    (ran : register cap state depth parent letter destination = .accepted after) :
    Rooted machine after := by
  have retained := registration_preserves_rows cap state after depth parent letter destination ran
  constructor
  · obtain ⟨row,read,key,number⟩ := rooted.root
    obtain ⟨saved,stored,still,depth,_⟩ := retained 0 row read
    exact ⟨saved,stored,still.trans key,depth.trans number⟩
  · intro id row nonroot read empty
    by_cases prior : id < state.nodes.length
    · obtain ⟨saved,stored,_,_,edges⟩ := retained id state.nodes[id] (List.getElem?_eq_getElem prior)
      have same := Option.some.inj (read.symm.trans stored)
      subst saved
      have nonempty := rooted.edge id state.nodes[id] nonroot (List.getElem?_eq_getElem prior)
      cases old : (state.nodes[id]).incoming with
      | nil => exact nonempty old
      | cons head tail => simpa [empty] using edges head (by simp [old])
    · cases found : locate state.nodes destination with
      | none =>
        obtain ⟨_,fresh,_,size,_⟩ := register_fresh cap state after depth parent letter destination found ran
        have inside := (List.getElem?_eq_some_iff.mp read).1
        have atEnd : id = state.nodes.length := by omega
        subst id
        obtain rfl := Option.some.inj (read.symm.trans fresh)
        simp at empty
      | some old =>
        obtain ⟨_,_,_,_,_,_,_,_,_,size,_⟩ := register_existing cap state after depth parent old letter destination found ran
        have inside := (List.getElem?_eq_some_iff.mp read).1
        omega

theorem expansion_rooted {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (samples : List (Scalar × Nat))
    (state after : QueueState S) (rooted : Rooted machine state)
    (ran : scanEdges machine cap deadline parent node samples state = .done after) : Rooted machine after := by
  induction samples generalizing state with
  | nil => obtain rfl := Expansion.done.inj ran; exact rooted
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases registered : register cap state (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit _ => simp [scanEdges,late,registered] at ran
      | accepted middle =>
        exact ih middle (register_rooted machine cap _ _ _ _ state middle rooted registered)
          (by simpa [scanEdges,late,registered] using ran)

structure ActiveFrontier {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) (next : Nat) : Prop where
  queue : QueueImage state next
  ordered : DepthOrdered state
  size : ∀ (id : Nat) (row : DagNode S), id ∈ state.pending → state.nodes[id]? = some row →
    DepthCeiling state (row.depth+1)
  rooted : Rooted machine state
  unique : KeysUnique state.nodes
  sound : SoundEdges machine letters state
  covered : RetiredEdges machine letters state next
  rejected : RetiredReject machine state next
  searching : state.hitDepth = none
  noTargets : state.targets = []

theorem initial_frontier {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar) :
    ActiveFrontier machine letters (start machine) 0 := by
  have one (id : Nat) (row : DagNode S) (read : (start machine).nodes[id]? = some row) :
      id = 0 ∧ row = ⟨machine.start,0,[]⟩ := by
    cases id <;> simp_all [start]
  refine ⟨initial_queue_image machine,?_,?_,⟨⟨_,rfl,rfl,rfl⟩,?_⟩,?_,?_,?_,?_,rfl,rfl⟩
  · intro i j lower upper order readLo readHi
    obtain ⟨_,rfl⟩ := one i lower readLo
    obtain ⟨_,rfl⟩ := one j upper readHi
    rfl
  · intro id row queued stored other known read
    obtain ⟨_,rfl⟩ := one id row stored
    obtain ⟨_,rfl⟩ := one other known read
    exact Nat.zero_le _
  · intro id row nonroot read
    exact (nonroot (one id row read).1).elim
  · intro i j lower upper readLo readHi equal
    exact (one i lower readLo).1.trans (one j upper readHi).1.symm
  · intro id row read parent letter edge
    obtain ⟨_,rfl⟩ := one id row read
    simp at edge
  · intro id row earlier
    omega
  · intro id row earlier
    omega

theorem sampled_expansion_preserves_frontier {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline next id : Nat) (node : DagNode S)
    (obs : Observation) (edges : List (Scalar × Nat)) (before popped after : QueueState S)
    (ready : ActiveFrontier machine letters before next)
    (polled : poll machine deadline obs.popTime before = .expand id node popped)
    (sampled : sampleEdges (letters node.key) obs.edgeTimes = some edges)
    (scanned : scanEdges machine cap deadline id node edges popped = .done after) :
    ActiveFrontier machine letters after (next+1) := by
  obtain ⟨rest,fifo,_,read,_,miss,rfl⟩ := expanding_poll_exact machine deadline obs.popTime before popped id
    node polled
  obtain ⟨head,queued⟩ := pop_queue_image ready.queue fifo
  subst id
  let active := {before with pending := rest}
  have ceiling := ready.size next node (by simp [fifo]) read
  have alphabet := (sampled_edges_exact sampled).1
  obtain ⟨ordered,maxDepth⟩ := expansion_depth_order machine cap deadline next node edges active after
    ready.ordered ceiling scanned
  have queue := expansion_queue_image machine cap deadline next node edges active after (next+1) queued scanned
  obtain ⟨covered,rejected⟩ := expand_retired_inventory machine letters cap deadline next node edges active after
    read miss alphabet ready.ordered ceiling scanned ready.covered ready.rejected
  obtain ⟨_,_,sameTargets,sameDepth⟩ := observed_scan_count machine cap deadline next node edges active after scanned
  refine ⟨queue,ordered,?_,expansion_rooted machine cap deadline next node edges active after ⟨ready.rooted.root,ready.rooted.edge⟩ scanned,
    expansion_preserves_unique_keys machine cap deadline next node edges active after ready.unique scanned,
    scan_sound_edges machine letters cap deadline next node edges active after ready.sound read
      (fun c seen => alphabet ▸ seen) scanned,covered,rejected,sameDepth.trans ready.searching,
    sameTargets.trans ready.noTargets⟩
  intro id row listed stored other target observed
  rw [queue.image] at listed
  have bound := (List.mem_range'_1.mp listed).1
  obtain ⟨saved,available,_,sameRank,_⟩ :=
    scan_retains_prior_rows machine cap deadline next node edges active after scanned next node read
  have later := ordered next id saved row (by omega) available stored
  have upper := maxDepth other target observed
  omega

structure AcceptingFrontier {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) : Prop where
  receive : ∃ (before : QueueState S) (next : Nat) (node : DagNode S) (rest : List Nat),
    ActiveFrontier machine letters before next ∧ before.nodes[next]? = some node ∧
    machine.accept node.key = true ∧ before.pending = next :: rest ∧
    state = {before with pending := rest,hitDepth := some node.depth,targets := [next]}

theorem first_hit_has_frontier {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline : Nat) {observations suffix : List Observation}
    {state atHit : QueueState S} (trace : FirstHit machine letters cap deadline observations state suffix atHit)
    (next : Nat) (ready : ActiveFrontier machine letters state next) :
    AcceptingFrontier machine letters atHit := by
  induction trace generalizing next with
  | @hit observation suffix before id node rest fifo row onTime accepts =>
    obtain ⟨head,_⟩ := pop_queue_image ready.queue fifo
    subst id
    exact ⟨⟨before,next,node,rest,ready,row,accepts,fifo,by simp [ready.noTargets]⟩⟩
  | @reject observation more suffix before popped expanded atHit id node edges polled sampled scanned later ih =>
    exact ih (next+1) (sampled_expansion_preserves_frontier machine letters cap deadline next id node
      observation edges before popped expanded ready polled sampled scanned)

open RustReverseSearch (FirstDepth RestrictedPath IndexedCut Layered)

theorem rooted_paths {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) (rooted : Rooted machine state) (sound : SoundEdges machine letters state) :
    ∀ (id : Nat) (row : DagNode S), state.nodes[id]? = some row →
      ∃ word, RestrictedPath machine letters row.key word ∧ word.length = row.depth := by
  have walk (depth : Nat) : ∀ (id : Nat) (row : DagNode S), state.nodes[id]? = some row → row.depth = depth →
      ∃ word, RestrictedPath machine letters row.key word ∧ word.length = row.depth := by
    induction depth using Nat.strongRecOn with
    | ind depth ih =>
      intro id row read number
      by_cases root : id = 0
      · subst id
        obtain ⟨original,stored,key,rank⟩ := rooted.root
        obtain rfl := Option.some.inj (stored.symm.trans read)
        exact ⟨[],key ▸ RestrictedPath.root,rank.symm⟩
      · obtain ⟨⟨parent,label⟩,edge⟩ := List.exists_mem_of_ne_nil _ (rooted.edge id row root read)
        obtain ⟨source,found,prior,allowed,transition⟩ := sound id row read parent label edge
        obtain ⟨word,path,length⟩ := ih source.depth (by omega) parent source found rfl
        exact ⟨word ++ [label],transition ▸ RestrictedPath.extend path allowed,by simp [length,prior]⟩
  intro id row read
  exact walk row.depth id row read rfl

theorem walk_within_retired_depth {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) (next depth : Nat)
    (rooted : Rooted machine state) (covered : RetiredEdges machine letters state next)
    (earlier : ∀ (id : Nat) (row : DagNode S), state.nodes[id]? = some row → row.depth < depth → id < next)
    {key word} (path : RestrictedPath machine letters key word) (within : word.length ≤ depth) :
    ∃ (id : Nat) (row : DagNode S), state.nodes[id]? = some row ∧ row.key = key ∧ row.depth ≤ word.length := by
  induction path with
  | root =>
    obtain ⟨row,read,key,rank⟩ := rooted.root
    exact ⟨0,row,read,key,by simp [rank]⟩
  | @extend source word letter walked allowed ih =>
    have shorter : word.length < depth := by
      simp only [List.length_append,List.length_singleton] at within
      omega
    obtain ⟨id,row,read,key,rank⟩ := ih (Nat.le_of_lt shorter)
    obtain ⟨child,target,stored,correct,bound,_⟩ :=
      covered id row (earlier id row read (by omega)) read letter (by simpa [key] using allowed)
    refine ⟨child,target,stored,by simpa [key] using correct,?_⟩
    simp only [List.length_append,List.length_singleton]
    omega

theorem frontier_first_depth {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) (next : Nat) (hit : DagNode S) (selected : state.nodes[next]? = some hit)
    (ready : ActiveFrontier machine letters state next) (first : next ∈ state.pending)
    (id : Nat) (row : DagNode S) (read : state.nodes[id]? = some row) :
    FirstDepth machine letters row.key row.depth := by
  refine ⟨rooted_paths machine letters state ready.rooted ready.sound id row read,?_⟩
  intro word path
  by_contra! short
  have bound := ready.size next hit first selected id row read
  have earlier (other : Nat) (candidate : DagNode S) (stored : state.nodes[other]? = some candidate)
      (smaller : candidate.depth < hit.depth) : other < next := by
    by_contra! late
    have order := ready.ordered next other hit candidate late selected stored
    omega
  obtain ⟨other,candidate,stored,equal,depth⟩ :=
    walk_within_retired_depth machine letters state next hit.depth ready.rooted ready.covered earlier path (by omega)
  have same := ready.unique id other row candidate read stored equal.symm
  subst other
  have identical := Option.some.inj (read.symm.trans stored)
  subst candidate
  omega

def AcceptsAt {S : Type} (machine : Machine Scalar S) (state : QueueState S) (depth id : Nat) : Prop :=
  ∃ row : DagNode S, state.nodes[id]? = some row ∧ row.depth = depth ∧ machine.accept row.key = true

theorem drained_target_inventory {S : Type} {machine : Machine Scalar S} {deadline depth : Nat}
    {state after : QueueState S} {rows : List (Nat × Nat)} {boundary : Option Nat}
    (trace : Drain machine deadline depth state rows boundary after)
    (next : Nat) (queue : QueueImage state next) (ordered : DepthOrdered state) :
    ∀ id, id ∈ after.targets ↔ id ∈ state.targets ∨ id ∈ state.pending ∧ AcceptsAt machine state depth id := by
  induction trace generalizing next with
  | empty fifo witnessed =>
    intro id
    simp [fifo]
  | @deeper state head time rest node fifo read deep onTime =>
    obtain ⟨first,_⟩ := pop_queue_image queue fifo
    subst head
    intro id
    have absent : ¬ (id ∈ state.pending ∧ AcceptsAt machine state depth id) := by
      rintro ⟨pending,row,stored,rank,hit⟩
      rw [queue.image] at pending
      have progress := (List.mem_range'_1.mp pending).1
      have order := ordered next id node row progress read stored
      omega
    simp only [absent,or_false]
  | @inspect state after head time rest node rows boundary fifo read same onTime later ih =>
    obtain ⟨first,tailQueue⟩ := pop_queue_image queue fifo
    subst head
    let active := {state with
      pending := rest
      targets := if machine.accept node.key then state.targets ++ [next] else state.targets}
    have recorded := ih (next+1) ⟨tailQueue.bound,tailQueue.image⟩ ordered
    intro id
    rw [recorded id]
    change id ∈ active.targets ∨ id ∈ rest ∧ AcceptsAt machine state depth id ↔
      id ∈ state.targets ∨ id ∈ state.pending ∧ AcceptsAt machine state depth id
    by_cases first : id = next
    · subst id
      cases accepts : machine.accept node.key <;> simp [active,accepts,fifo,AcceptsAt,read,same]
    · cases accepts : machine.accept node.key <;> simp [active,accepts,fifo,first]

theorem layered_from_rooted {S : Type} {machine : Machine Scalar S} {letters : S → List Scalar}
    {state : QueueState S} (rooted : Rooted machine state) (sound : SoundEdges machine letters state) :
    Layered (fifoIncoming state) (fifoDepth state) := by
  obtain ⟨root,readRoot,_,atZero⟩ := rooted.root
  have labeled : fifoDepth state 0 = some 0 := by simp [fifoDepth,readRoot,atZero]
  refine ⟨labeled,?_,?_,?_,?_⟩
  · intro id atRoot
    by_contra! nonRoot
    obtain ⟨row,read,rank⟩ := Option.map_eq_some_iff.mp atRoot
    obtain ⟨⟨parent,letter⟩,edge⟩ := List.exists_mem_of_ne_nil _ (rooted.edge id row nonRoot read)
    obtain ⟨source,_,one,_,_⟩ := sound id row read parent letter edge
    omega
  · intro id previous successor parent letter edge
    obtain ⟨row,read,rank⟩ := Option.map_eq_some_iff.mp successor
    have observed : (parent,letter) ∈ row.incoming := by simpa [fifoIncoming,read] using edge
    obtain ⟨source,stored,one,_,_⟩ := sound id row read parent letter observed
    have earlier : source.depth = previous := by omega
    simp [fifoDepth,stored,earlier]
  · intro id current successor
    have nonroot : id ≠ 0 := by
      intro atRoot
      subst id
      rw [labeled] at successor
      simp at successor
    obtain ⟨row,read,rank⟩ := Option.map_eq_some_iff.mp successor
    obtain ⟨edge,known⟩ := List.exists_mem_of_ne_nil _ (rooted.edge id row nonroot read)
    exact ⟨edge,by simpa [fifoIncoming,read] using known⟩
  · by_contra! nonempty
    have available : root.incoming ≠ [] := by simpa [fifoIncoming,readRoot] using nonempty
    obtain ⟨⟨parent,letter⟩,edge⟩ := List.exists_mem_of_ne_nil _ available
    obtain ⟨source,stored,one,_,_⟩ := sound 0 root readRoot parent letter edge
    omega

theorem frontier_cut {S : Type} {machine : Machine Scalar S} {letters : S → List Scalar}
    (before after : QueueState S) (next : Nat) (hit : DagNode S)
    (ready : ActiveFrontier machine letters before next)
    (selected : before.nodes[next]? = some hit) (first : next ∈ before.pending)
    (nodes : after.nodes = before.nodes)
    (targets : ∀ id, id ∈ after.targets ↔ AcceptsAt machine before hit.depth id) (nonempty : after.targets ≠ []) :
    IndexedCut machine letters (fifoKey machine after) (fifoIncoming after) (fifoDepth after)
      hit.depth after.targets := by
  have earlier (other : Nat) (candidate : DagNode S) (stored : before.nodes[other]? = some candidate)
      (smaller : candidate.depth < hit.depth) : other < next := by
    by_contra! late
    have order := ready.ordered next other hit candidate late selected stored
    omega
  have labeled (id depth : Nat) (read : fifoDepth after id = some depth) :
      ∃ row : DagNode S, before.nodes[id]? = some row ∧ row.depth = depth := by
    simpa only [fifoDepth,nodes,Option.map_eq_some_iff] using read
  have sameKey (id : Nat) (row : DagNode S) (stored : before.nodes[id]? = some row) :
      fifoKey machine after id = row.key := by simp [fifoKey,nodes,stored]
  have incoming (id : Nat) (row : DagNode S) (stored : before.nodes[id]? = some row) :
      fifoIncoming after id = row.incoming := by simp [fifoIncoming,nodes,stored]
  have sameGraph : Rooted machine after := by
    refine ⟨?_,?_⟩
    · simpa only [nodes] using ready.rooted.root
    · simpa only [nodes] using ready.rooted.edge
  have sound : SoundEdges machine letters after := by
    simpa only [SoundEdges,nodes] using ready.sound
  refine ⟨layered_from_rooted sameGraph sound,?_,?_,?_,?_,?_,?_,?_,nonempty⟩
  · obtain ⟨root,read,key,_⟩ := ready.rooted.root
    exact (sameKey 0 root read).trans key
  · intro id depth named
    obtain ⟨row,stored,label⟩ := labeled id depth named
    rw [sameKey id row stored,← label]
    exact frontier_first_depth machine letters before next hit selected ready first id row stored
  · intro key depth within path
    obtain ⟨word,walk,length⟩ := path.1
    obtain ⟨id,row,stored,wordKey,bound⟩ := walk_within_retired_depth
      machine letters before next hit.depth ready.rooted ready.covered earlier walk (length.symm ▸ within)
    have minimum := frontier_first_depth machine letters before next hit selected ready first id row stored
    obtain ⟨least,reachable,measure⟩ := minimum.1
    rw [wordKey] at reachable
    have lower := path.2 least reachable
    have rank : row.depth = depth := by omega
    exact ⟨id,by simp [fifoDepth,nodes,stored,rank],(sameKey id row stored).trans wordKey⟩
  · intro id parent letter edge
    cases stored : before.nodes[id]? with
    | none => simp [fifoIncoming,nodes,stored] at edge
    | some row =>
      rw [incoming id row stored] at edge
      obtain ⟨source,available,rank,allowed,destination⟩ := ready.sound id row stored parent letter edge
      simpa only [sameKey parent source available,sameKey id row stored] using And.intro allowed destination
  · intro id parent depth letter shallower old new allowed transition
    obtain ⟨source,stored,label⟩ := labeled parent depth old
    obtain ⟨target,hasTarget,targetLabel⟩ := labeled id (depth+1) new
    rw [sameKey parent source stored] at allowed transition
    rw [sameKey id target hasTarget] at transition
    obtain ⟨other,recorded,read,key,rank,edge⟩ :=
      ready.covered parent source (earlier parent source stored (by omega)) stored letter allowed
    have matchId := ready.unique id other target recorded hasTarget read (transition.symm.trans key.symm)
    subst other
    have same := Option.some.inj (read.symm.trans hasTarget)
    subst recorded
    rw [incoming id target hasTarget]
    exact edge (by omega)
  · intro id depth shallow read
    obtain ⟨row,stored,rank⟩ := labeled id depth read
    rw [sameKey id row stored]
    exact ready.rejected id row (earlier id row stored (by omega)) stored
  · intro id
    rw [targets id]
    constructor
    · rintro ⟨row,read,rank,accepts⟩
      exact ⟨by simp [fifoDepth,nodes,read,rank],by simpa [sameKey id row read] using accepts⟩
    · intro reported
      obtain ⟨row,read,rank⟩ := labeled id hit.depth reported.1
      exact ⟨row,read,rank,by simpa [sameKey id row read] using reported.2⟩

theorem successful_driver_builds_cut {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline : Nat) (observations : List Observation) (after : QueueState S)
    (reported : run machine letters cap deadline observations (start machine) = .found after) :
    ∃ depth, after.hitDepth = some depth ∧
      IndexedCut machine letters (fifoKey machine after) (fifoIncoming after) (fifoDepth after)
        depth after.targets := by
  obtain ⟨suffix,atHit,firstHit,last⟩ := successful_run_has_first_hit machine letters cap deadline
    observations (start machine) after rfl rfl reported
  obtain ⟨before,next,node,rest,ready,selected,accepts,first,rfl⟩ :=
    (first_hit_has_frontier machine letters cap deadline firstHit 0 (initial_frontier machine letters)).receive
  obtain ⟨_,queued⟩ := pop_queue_image ready.queue first
  have queueRange : rest = List.range' (next+1) (before.nodes.length-(next+1)) := queued.image
  have subsequent : ∀ id ∈ rest, ∃ row, before.nodes[id]? = some row ∧ node.depth ≤ row.depth := by
    intro id remaining
    rw [queueRange] at remaining
    have ⟨lower,upper⟩ := List.mem_range'_1.mp remaining
    have inside : id < before.nodes.length := by have := queued.bound; omega
    have read : before.nodes[id]? = some before.nodes[id] := List.getElem?_eq_getElem inside
    exact ⟨_,read,ready.ordered next id node _ (by omega) selected read⟩
  obtain ⟨rows,boundary,drain⟩ := found_run_yields_drain machine letters cap deadline node.depth suffix _ after
    rfl (by simp) subsequent last
  obtain ⟨nodes,depth,_⟩ := drain_preserves_graph drain
  have sameQueue : QueueImage {before with pending := rest,hitDepth := some node.depth,targets := [next]} (next+1) :=
    ⟨queued.bound,queued.image⟩
  have targets := drained_target_inventory drain (next+1) sameQueue ready.ordered
  have complete (id : Nat) : id ∈ after.targets ↔ AcceptsAt machine before node.depth id := by
    have image : id ∈ after.targets ↔ id = next ∨ id ∈ rest ∧ AcceptsAt machine before node.depth id := by
      simpa only [List.mem_singleton,AcceptsAt] using targets id
    rw [image]
    constructor
    · rintro (rfl | ⟨_,positive⟩)
      · exact ⟨node,selected,rfl,accepts⟩
      · exact positive
    · rintro positive
      by_cases firstHit : id = next
      · exact Or.inl firstHit
      · obtain ⟨row,read,rank,accepted⟩ := positive
        have notRetired : next ≤ id := by
          by_contra! old
          rw [ready.rejected id row old read] at accepted
          contradiction
        have inside := (List.getElem?_eq_some_iff.mp read).1
        have queuedId : id ∈ rest := by
          rw [queueRange]
          apply List.mem_range'_1.mpr
          have bound := queued.bound
          omega
        exact Or.inr ⟨queuedId,row,read,rank,accepted⟩
  have populated : after.targets ≠ [] := by
    apply List.ne_nil_of_mem
    exact (complete next).mpr ⟨node,selected,rfl,accepts⟩
  exact ⟨node.depth,depth,frontier_cut before after next node ready selected (by simp [first]) nodes complete populated⟩

open RustReverseSearch (AdmittedKey ReverseResult reverseMachine reversedNfa reverseColumns reconstruct)
open RustNfaArena (Nfa)
open RustSearchMachine (Side ProductQuery)
open RustSearchFound (RelationTag witnessLanguage)
open WordOrder (IsMinimum)

def finishDriver (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (state : QueueState (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right)))) : ReverseResult :=
  match state.hitDepth with
  | none => .inconclusive
  | some depth =>
    match reconstruct (fifoIncoming state) depth state.targets with
    | none => .inconclusive
    | some word =>
      match RustNfaBackend.replayTag (.product kind left right) (a,b) word with
      | none => .inconclusive
      | some tag => .found word tag

def reverseDriver (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right)) (cap deadline : Nat)
    (observations : List Observation) : ReverseResult :=
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  match run machine reverseColumns cap deadline observations (start machine) with
  | .found state => finishDriver kind left right a b state
  | .timedOut _ => .timeout
  | .stateLimit _ => .stateLimit
  | .exhausted _ | .incomplete => .inconclusive

theorem actual_fifo_reconstructs_original_shortlex (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (cap deadline : Nat) (observations : List Observation)
    (state : QueueState (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right))))
    (reported : let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
      run machine reverseColumns cap deadline observations (start machine) = .found state) :
    ∃ word tag, finishDriver kind left right a b state = .found word tag ∧
      IsMinimum (witnessLanguage (.product kind left right) (a,b)) word ∧
      RustNfaBackend.replayTag (.product kind left right) (a,b) word = some tag := by
  let query := RustSearchMachine.Query.product kind (reversedNfa left) (reversedNfa right)
  let machine := reverseMachine query (ar,br)
  have observed : run machine reverseColumns cap deadline observations (start machine) = .found state := reported
  obtain ⟨depth,found,cut⟩ := successful_driver_builds_cut machine reverseColumns cap deadline observations state observed
  have reversed (word : List Scalar) : machine.accept (machine.run word.reverse) = true ↔
      word ∈ witnessLanguage (.product kind left right) (a,b) :=
    (RustReverseSearch.reverse_word_exact query (ar,br) word.reverse).trans
      (RustReverseSearch.reverse_product_witness_exact kind left right a b ar br word)
  obtain ⟨word,reconstructed,minimum⟩ := RustReverseSearch.original_shortlex_from_layer machine
    (RustReverseSearch.sinkingKey query) reverseColumns (RustReverseSearch.reverse_columns_cover query (ar,br))
    (RustReverseSearch.reverse_sink query (ar,br)).2 (RustReverseSearch.reverse_sink query (ar,br)).1
    (witnessLanguage (.product kind left right) (a,b)) reversed (fifoIncoming state) (fifoDepth state)
    depth state.targets (RustReverseSearch.completed_cut _ _ cut)
  have classified := RustNfaBackend.tag_replay_exact (.product kind left right) (a,b) word
  have accepts := RustSearchFound.tag_exact (.product kind left right) (a,b)
    (RustSearchFound.queryEvaluation (.product kind left right) (a,b) word)
  rw [← classified] at accepts
  cases relation : RustNfaBackend.replayTag (.product kind left right) (a,b) word with
  | none =>
    have admitted := minimum.1
    change RustSearchMachine.semanticBad (.product kind left right) (a,b)
      (RustSearchFound.queryEvaluation (.product kind left right) (a,b) word) = true at admitted
    simp [relation,admitted] at accepts
  | some tag =>
    exact ⟨word,tag,by simp [finishDriver,found,reconstructed,relation],minimum,relation⟩

theorem reverse_driver_report_sound (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (cap deadline : Nat) (observations : List Observation) (word : List Scalar) (tag : RelationTag)
    (reported : reverseDriver kind left right a b ar br cap deadline observations = .found word tag) :
    IsMinimum (witnessLanguage (.product kind left right) (a,b)) word ∧
      RustNfaBackend.replayTag (.product kind left right) (a,b) word = some tag := by
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  change (match run machine reverseColumns cap deadline observations (start machine) with
    | .found state => finishDriver kind left right a b state
    | .timedOut _ => .timeout
    | .stateLimit _ => .stateLimit
    | .exhausted _ | .incomplete => .inconclusive) = .found word tag at reported
  cases emitted : run machine reverseColumns cap deadline observations (start machine) with
  | found state =>
    obtain ⟨actual,classification,finished,minimum,replayed⟩ :=
      actual_fifo_reconstructs_original_shortlex kind left right a b ar br cap deadline observations state emitted
    have equal : ReverseResult.found actual classification = .found word tag := by
      simpa only [emitted,finished] using reported
    obtain ⟨rfl,rfl⟩ := ReverseResult.found.inj equal
    exact ⟨minimum,replayed⟩
  | timedOut _ | stateLimit _ | exhausted _ | incomplete =>
    simp [emitted] at reported

namespace Controls

open RustReverseSearch.Controls (a b z reversedExample columns)

theorem fifo_reconstructs_original_order :
    (match run reversedExample columns 4 1 [⟨0,[0,0]⟩,⟨0,[0]⟩,⟨0,[0]⟩,⟨0,[]⟩]
        (start reversedExample) with
      | .found state => reconstruct (fifoIncoming state) 2 state.targets
      | _ => none) = some [a,z] := by decide +kernel

def boundaryMachine : Machine Scalar Nat where
  start := 0
  step key letter := if key = 0 then if letter = a then 1 else 2 else 3
  accept key := key == 2

def boundaryColumns : Nat → List Scalar
  | 0 => [a,z]
  | 1 => [a]
  | _ => []

theorem fifo_expired_next_depth_refuses_known_hit :
    (match run boundaryMachine boundaryColumns 4 1 [⟨0,[0,0]⟩,⟨0,[0]⟩,⟨0,[]⟩,⟨1,[]⟩]
        (start boundaryMachine) with
      | .timedOut stopped => stopped.targets == [2]
      | _ => false) = true := by decide +kernel

end Controls

end RegexRel.RustReverseFifoLayers
