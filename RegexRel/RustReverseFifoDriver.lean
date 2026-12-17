module

public import RegexRel.RustReverseFifo

@[expose] public section

namespace RegexRel.RustReverseFifoDriver

open RustReverseFifo
open RustReverseSearch (DagNode collectTargets)

structure Observation where
  popTime : Nat
  edgeTimes : List Nat

def sampleEdges : List Scalar → List Nat → Option (List (Scalar × Nat))
  | [], [] => some []
  | letter :: letters, time :: times => (sampleEdges letters times).map ((letter,time) :: ·)
  | _, _ => none

theorem sampled_edges_exact {letters : List Scalar} {times : List Nat} {samples : List (Scalar × Nat)}
    (observed : sampleEdges letters times = some samples) :
    samples.map Prod.fst = letters ∧ samples.map Prod.snd = times := by
  induction letters generalizing times samples with
  | nil =>
    cases times with
    | nil => simp [sampleEdges] at observed; subst samples; exact ⟨rfl,rfl⟩
    | cons => simp [sampleEdges] at observed
  | cons letter letters ih =>
    cases times with
    | nil => simp [sampleEdges] at observed
    | cons time times =>
      obtain ⟨tail,read,rfl⟩ := Option.map_eq_some_iff.mp
        (show (sampleEdges letters times).map ((letter,time) :: ·) = some samples from observed)
      obtain ⟨left,right⟩ := ih read
      simp [left,right]

inductive Result (S : Type) where
  | exhausted (state : QueueState S)
  | timedOut (state : QueueState S)
  | found (state : QueueState S)
  | stateLimit (state : QueueState S)
  | incomplete

/-- A sampled expansion supplies one time for each representative. The edge
scanner still stops on the first deadline or state-limit event. -/
def run {S : Type} [DecidableEq S] (machine : Machine Scalar S) (letters : S → List Scalar)
    (cap deadline : Nat) : List Observation → QueueState S → Result S
  | observations, state =>
    match state.pending with
    | [] => if state.targets.isEmpty then .exhausted state else .found state
    | _ :: _ =>
      match observations with
      | [] => .incomplete
      | sample :: tail =>
        match poll machine deadline sample.popTime state with
        | .exhausted done => .exhausted done
        | .timedOut stopped => .timedOut stopped
        | .finished done => .found done
        | .invalid => .incomplete
        | .skipped next => run machine letters cap deadline tail next
        | .expand id node popped =>
          match sampleEdges (letters node.key) sample.edgeTimes with
          | none => .incomplete
          | some edges =>
            match scanEdges machine cap deadline id node edges popped with
            | .timedOut stopped => .timedOut stopped
            | .stateLimit stopped => .stateLimit stopped
            | .done next => run machine letters cap deadline tail next
termination_by observations _ => observations.length

theorem run_before_target_expands {S : Type} [DecidableEq S]
    (machine : Machine Scalar S) (letters : S → List Scalar) (cap deadline : Nat)
    (state next : QueueState S) (id : Nat) (node : DagNode S) (pending : List Nat)
    (sample : Observation) (tail : List Observation) (edges : List (Scalar × Nat))
    (fifo : state.pending = id :: pending)
    (row : state.nodes[id]? = some node) (before : sample.popTime < deadline)
    (searching : state.hitDepth = none) (miss : machine.accept node.key = false)
    (recorded : sampleEdges (letters node.key) sample.edgeTimes = some edges)
    (expanded : scanEdges machine cap deadline id node edges {state with pending} = .done next) :
    run machine letters cap deadline (sample :: tail) state =
      run machine letters cap deadline tail next := by
  have observed : poll machine deadline sample.popTime state = .expand id node {state with pending} := by
    simp [poll,fifo,row,Nat.not_le_of_gt before,searching,miss]
  rw [run]
  simp only [fifo,observed,recorded,expanded]

theorem run_at_first_target {S : Type} [DecidableEq S]
    (machine : Machine Scalar S) (letters : S → List Scalar) (cap deadline : Nat)
    (state : QueueState S) (id : Nat) (node : DagNode S) (pending : List Nat)
    (sample : Observation) (tail : List Observation)
    (fifo : state.pending = id :: pending)
    (row : state.nodes[id]? = some node) (before : sample.popTime < deadline)
    (searching : state.hitDepth = none) (accepts : machine.accept node.key = true) :
    run machine letters cap deadline (sample :: tail) state =
      run machine letters cap deadline tail
        {state with pending,hitDepth := some node.depth,targets := state.targets ++ [id]} := by
  rw [run]
  simp [poll,fifo,row,Nat.not_le_of_gt before,searching,accepts]

/-- Node IDs are allocated once in order. The queue is precisely the
unvisited suffix of those IDs. -/
structure QueueImage {S : Type} (state : QueueState S) (next : Nat) : Prop where
  bound : next ≤ state.nodes.length
  image : state.pending = List.range' next (state.nodes.length - next)

theorem initial_queue_image {S : Type} (machine : Machine Scalar S) : QueueImage (start machine) 0 :=
  ⟨by simp [start],rfl⟩

theorem pop_queue_image {S : Type} {state : QueueState S} {next id : Nat} {rest : List Nat}
    (image : QueueImage state next) (popped : state.pending = id :: rest) :
    id = next ∧ QueueImage {state with pending := rest} (next+1) := by
  have nonempty : next < state.nodes.length := by
    by_contra! empty
    have impossible : state.nodes.length - next = 0 := by omega
    have contents := popped.symm.trans image.image
    simp [impossible] at contents
  have width : state.nodes.length-next = (state.nodes.length-(next+1))+1 := by omega
  have contents := popped.symm.trans image.image
  rw [width,List.range'_succ] at contents
  obtain ⟨rfl,tail⟩ := List.cons.inj contents
  exact ⟨rfl,⟨Nat.succ_le_of_lt nonempty,tail⟩⟩

theorem register_queue_image {S : Type} [DecidableEq S] (cap : Nat)
    (state after : QueueState S) (next depth parent : Nat) (letter : Scalar) (key : S)
    (image : QueueImage state next) (ran : register cap state depth parent letter key = .accepted after) :
    QueueImage after next := by
  cases found : locate state.nodes key with
  | some id =>
    obtain ⟨_,_,_,_,_,_,_,_,_,length,pending,_⟩ := register_existing cap state after depth parent id letter key
      found ran
    exact ⟨length.symm ▸ image.bound,by rw [pending,length]; exact image.image⟩
  | none =>
    obtain ⟨_,_,_,length,pending,_⟩ := register_fresh cap state after depth parent letter key found ran
    refine ⟨by rw [length]; exact image.bound.trans (Nat.le_succ _),?_⟩
    rw [pending,image.image,length]
    have last : next+(state.nodes.length-next) = state.nodes.length := Nat.add_sub_of_le image.bound
    rw [show state.nodes.length+1-next = state.nodes.length-next+1 by have := image.bound; omega]
    simpa only [last,List.range'_one] using
      (List.range'_append_1 (s := next) (m := state.nodes.length-next) (n := 1))

theorem expansion_queue_image {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (samples : List (Scalar × Nat))
    (state after : QueueState S) (next : Nat) (image : QueueImage state next)
    (ran : scanEdges machine cap deadline parent node samples state = .done after) :
    QueueImage after next := by
  induction samples generalizing state with
  | nil => obtain rfl := Expansion.done.inj ran; exact image
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases registered : register cap state (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit _ => simp [scanEdges,late,registered] at ran
      | accepted middle =>
        exact ih middle (register_queue_image cap state middle next _ _ _ _ image registered)
          (by simpa [scanEdges,late,registered] using ran)

def DepthOrdered {S : Type} (state : QueueState S) : Prop :=
  ∀ (i j : Nat) (lower upper : DagNode S), i ≤ j → state.nodes[i]? = some lower →
    state.nodes[j]? = some upper → lower.depth ≤ upper.depth

def DepthCeiling {S : Type} (state : QueueState S) (bound : Nat) : Prop :=
  ∀ (id : Nat) (node : DagNode S), state.nodes[id]? = some node → node.depth ≤ bound

theorem registration_depth_order {S : Type} [DecidableEq S] (cap : Nat)
    (state after : QueueState S) (depth parent : Nat) (letter : Scalar) (key : S)
    (ordered : DepthOrdered state) (bounded : DepthCeiling state depth)
    (ran : register cap state depth parent letter key = .accepted after) :
    DepthOrdered after ∧ DepthCeiling after depth := by
  have image i node read := registration_depth_inventory cap state after depth parent letter key i node read ran
  refine ⟨?_,?_⟩
  · intro i j lower upper order leftRead rightRead
    rcases image i lower leftRead with ⟨oldLow,oldLowRead,_,lowDepth⟩ | ⟨iNew,_,lowDepth⟩ <;>
      rcases image j upper rightRead with ⟨oldHigh,oldHighRead,_,highDepth⟩ | ⟨jNew,_,highDepth⟩
    · simpa [lowDepth,highDepth] using ordered i j oldLow oldHigh order oldLowRead oldHighRead
    · simpa [lowDepth,highDepth] using bounded i oldLow oldLowRead
    · have highIndex := (List.getElem?_eq_some_iff.mp oldHighRead).1
      omega
    · simp [lowDepth,highDepth]
  · intro id node read
    rcases image id node read with ⟨prior,stored,_,oldDepth⟩ | ⟨_,_,newDepth⟩
    · simpa [oldDepth] using bounded id prior stored
    · simp [newDepth]

theorem expansion_depth_order {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (cap deadline parent : Nat) (node : DagNode S) (samples : List (Scalar × Nat))
    (state after : QueueState S) (ordered : DepthOrdered state) (bounded : DepthCeiling state (node.depth+1))
    (ran : scanEdges machine cap deadline parent node samples state = .done after) :
    DepthOrdered after ∧ DepthCeiling after (node.depth+1) := by
  induction samples generalizing state with
  | nil => obtain rfl := Expansion.done.inj ran; exact ⟨ordered,bounded⟩
  | cons head tail ih =>
    obtain ⟨letter,time⟩ := head
    by_cases late : deadline ≤ time
    · simp [scanEdges,late] at ran
    · cases registered : register cap state (node.depth+1) parent letter (machine.step node.key letter) with
      | stateLimit _ => simp [scanEdges,late,registered] at ran
      | accepted middle =>
        obtain ⟨sorted,bounds⟩ := registration_depth_order cap state middle _ _ _ _ ordered bounded registered
        exact ih middle sorted bounds (by simpa [scanEdges,late,registered] using ran)

theorem new_frontier_is_bounded {S : Type} {state : QueueState S} (node : DagNode S)
    (next : Nat) (first : state.nodes[next]? = some node) (ordered : DepthOrdered state)
    (bounded : DepthCeiling state (node.depth+1)) (image : QueueImage state (next+1)) :
    ∀ id ∈ state.pending, ∃ row, state.nodes[id]? = some row ∧
      node.depth ≤ row.depth ∧ row.depth ≤ node.depth+1 := by
  intro id queued
  rw [image.image] at queued
  have ⟨lower,upper⟩ := List.mem_range'_1.mp queued
  have inside : id < state.nodes.length := by have := image.bound; omega
  have read : state.nodes[id]? = some state.nodes[id] := List.getElem?_eq_getElem inside
  exact ⟨_,read,ordered _ _ _ _ (by omega) first read,bounded _ _ read⟩

/-- Once a hit is recorded, this is the exact trace of the remaining
same-depth pops followed by the empty or deeper queue exit. -/
inductive Drain {S : Type} (machine : Machine Scalar S) (deadline depth : Nat) :
    QueueState S → List (Nat × Nat) → Option Nat → QueueState S → Prop where
  | empty {state : QueueState S} (empty : state.pending = []) (targets : state.targets ≠ []) :
      Drain machine deadline depth state [] none state
  | deeper {state : QueueState S} {id time : Nat} {rest : List Nat} {node : DagNode S}
      (fifo : state.pending = id :: rest) (row : state.nodes[id]? = some node)
      (nextDepth : depth < node.depth) (before : time < deadline) :
      Drain machine deadline depth state [] (some time) {state with pending := rest}
  | inspect {state after : QueueState S} {id time : Nat} {rest : List Nat} {node : DagNode S}
      {rows : List (Nat × Nat)} {boundary : Option Nat}
      (fifo : state.pending = id :: rest) (row : state.nodes[id]? = some node)
      (sameDepth : node.depth = depth) (before : time < deadline)
      (later : Drain machine deadline depth
        {state with pending := rest,targets := if machine.accept node.key then state.targets ++ [id]
          else state.targets} rows boundary after) :
      Drain machine deadline depth state ((id,time) :: rows) boundary after

theorem drain_preserves_graph {S : Type} {machine : Machine Scalar S} {deadline depth : Nat}
    {state after : QueueState S} {rows : List (Nat × Nat)} {boundary : Option Nat}
    (trace : Drain machine deadline depth state rows boundary after) :
    after.nodes = state.nodes ∧ after.hitDepth = state.hitDepth ∧ after.transitions = state.transitions := by
  induction trace with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | deeper => exact ⟨rfl,rfl,rfl⟩
  | inspect _ _ _ _ _ ih => exact ih

theorem drain_collects_exact_targets {S : Type} {machine : Machine Scalar S} {deadline depth : Nat}
    {state after : QueueState S} {rows : List (Nat × Nat)} {boundary : Option Nat}
    (trace : Drain machine deadline depth state rows boundary after) :
    ∃ added, collectTargets deadline (fun id => machine.accept (fifoKey machine state id)) rows boundary =
      some added ∧ after.targets = state.targets ++ added := by
  induction trace with
  | empty =>
    exact ⟨[],by simp [collectTargets],by simp⟩
  | deeper _ _ _ before =>
    exact ⟨[],by simp [collectTargets,Nat.not_le_of_gt before],by simp⟩
  | @inspect state after id time rest node rows boundary fifo row sameDepth before later ih =>
    obtain ⟨added,collected,stored⟩ := ih
    change collectTargets deadline (fun id => machine.accept (fifoKey machine state id)) rows boundary =
      some added at collected
    have actual : machine.accept (fifoKey machine state id) = machine.accept node.key := by
      simp [fifoKey,row]
    cases accept : machine.accept node.key with
    | false =>
      refine ⟨added,?_,?_⟩
      · simp [collectTargets,Nat.not_le_of_gt before,actual,accept,collected]
      · simpa [accept] using stored
    | true =>
      refine ⟨id :: added,?_,?_⟩
      · simp [collectTargets,Nat.not_le_of_gt before,actual,accept,collected]
      · simpa [accept,List.append_assoc] using stored

/-- A successful post-hit driver run yields the exact accepting-depth
observations, including the optional clock sample at the next depth. -/
theorem found_run_yields_drain {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) (observations : List Observation)
    (state after : QueueState S)
    (hit : state.hitDepth = some depth) (witnessed : state.targets ≠ [])
    (order : ∀ id ∈ state.pending, ∃ node, state.nodes[id]? = some node ∧ depth ≤ node.depth)
    (reported : run machine letters cap deadline observations state = .found after) :
    ∃ rows boundary, Drain machine deadline depth state rows boundary after := by
  induction observations generalizing state with
  | nil =>
    cases fifo : state.pending with
    | nil =>
      have identical : state = after := by simpa [run,fifo,witnessed] using reported
      subst after
      exact ⟨[],none,Drain.empty fifo witnessed⟩
    | cons id rest => simp [run,fifo] at reported
  | cons sample tail ih =>
    cases fifo : state.pending with
    | nil =>
      have identical : state = after := by simpa [run,fifo,witnessed] using reported
      cases identical
      exact ⟨[],none,Drain.empty fifo witnessed⟩
    | cons id rest =>
      obtain ⟨node,selected,notEarlier⟩ := order id (by simp [fifo])
      by_cases expired : deadline ≤ sample.popTime
      · simp [run,poll,fifo,expired] at reported
      · have before := Nat.lt_of_not_ge expired
        by_cases deeper : depth < node.depth
        · have identical : {state with pending := rest} = after := by
            simpa [run,poll,fifo,expired,selected,hit,deeper] using reported
          subst after
          exact ⟨[],some sample.popTime,Drain.deeper fifo selected deeper before⟩
        · have same : node.depth = depth := by omega
          let next := {state with pending := rest,targets := if machine.accept node.key
              then state.targets ++ [id] else state.targets}
          have reduced : run machine letters cap deadline tail next = .found after := by
            rw [run] at reported
            simpa only [fifo,after_hit_only_collect_acceptors machine deadline sample.popTime id depth
              state rest node fifo selected before hit same,next] using reported
          have still : next.targets ≠ [] := by
            by_cases accepts : machine.accept node.key
            · simp [next,accepts]
            · simpa [next,accepts] using witnessed
          have nextOrder : ∀ target ∈ next.pending, ∃ node, next.nodes[target]? = some node ∧ depth ≤ node.depth := by
            intro target remaining
            exact order target (by rw [fifo]; exact List.mem_cons_of_mem _ remaining)
          obtain ⟨rows,boundary,later⟩ := ih next hit still nextOrder reduced
          exact ⟨(id,sample.popTime)::rows,boundary,.inspect fifo selected same before later⟩

end RegexRel.RustReverseFifoDriver
