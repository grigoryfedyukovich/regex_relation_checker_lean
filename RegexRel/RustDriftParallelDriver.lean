module

public import RegexRel.RustDriftParallelCollapse
public import RegexRel.RustDriftParallelReplay

@[expose] public section

/-!
# Independent numeric outer run discovery

The executable state contains only the paired arrays, active count, previous
run descriptor, and scan position. Each iteration constructs the next run from
the actual remaining suffix, computes the depth from the numeric coordinates,
and invokes the independent array collapse-and-push operation. No merge tree,
semantic stack, or discovery trace is an executable input.

The loop is structurally recursive on fuel. Its correspondence theorem proves
that the remaining suffix length is sufficient fuel, and gives exact agreement
with the accepted semantic discovery and its paired-array writes. Semantic
states and traces occur only in the specification and proofs.

This is ordinary discovery, before the final root collapse. The run creator
is the existing pure callback model. Element transfers, raw memory accesses,
stateful comparators, and unwinding remain separate refinements.
-/

namespace RegexRel.RustDriftParallelDriver

open RustDriftDriver RustDriftOuter RustDriftDiscovery
open RustDriftParallelStack
open RustDriftParallelOps (Arrays)

universe u v
variable {T : Type u} {K : Type v} [LinearOrder K]

/-- The entire executable outer-loop state, without semantic trees. -/
structure State where
  arrays : Arrays
  active : Nat
  prev : RustDriftScheduler.Run
  scan : Nat

/-- Initial empty arrays and the source's zero-length sorted previous run. -/
def initial : State :=
  ⟨RustDriftParallelOps.empty, 0, ⟨0, true⟩, 0⟩

/-- Specification-only projection of a represented semantic state. -/
def stateView (scratch : Nat) (arrays : Arrays) (state : TreeState T) : State :=
  ⟨arrays, state.stack.length, MergeTree.descriptor scratch state.prev, state.scan⟩

/-- Compute the desired depth from the actual numeric split coordinates.
A zero word rejects the call before constructing a `Fin 64` depth. -/
def checkedDepth (wholeLength scan : Nat) (prev next : RustDriftScheduler.Run) :
    Option RustDriftScheduler.Depth :=
  let left := scan - prev.length
  let right := scan + next.length
  let scale := RustDriftScheduler.mergeTreeScaleFactor wholeLength
  if nonzero : RustDriftScheduler.mergeTreeWord left scan right scale ≠ 0 then
    some (RustDriftScheduler.mergeTreeDepth left scan right scale nonzero)
  else none

/-- Ordinary numeric iteration: compute depth, collapse and push, install the
newly discovered descriptor, and advance the scan. -/
def step (wholeLength scratch : Nat) (state : State)
    (next : RustDriftScheduler.Run) : Option State :=
  match checkedDepth wholeLength state.scan state.prev next with
  | none => none
  | some depth =>
      match RustDriftParallelCollapse.collapseAndPush scratch depth state.arrays
          state.active state.prev with
      | none => none
      | some (arrays, active) =>
          some ⟨arrays, active, next, state.scan + next.length⟩

/-- The descriptor is obtained by running the accepted source-policy run
creator on the actual suffix, without first constructing a merge tree. -/
def nextRun (key : T → K) (smallElement eager : Bool) (wholeLength : Nat)
    (remaining : List T) : RustDriftScheduler.Run :=
  RustDriftScheduler.runOfCreate
    (RustDriftCreateRun.create (RustInsertionSort.keyLess key)
      (RustStableSmallSort.generalModel (RustInsertionSort.keyLess key) smallElement)
      (minGoodRunLen wholeLength) RustStableSmallSort.generalThreshold eager remaining)

/-- A successful iteration consumes the length that its run creator returned.
Empty suffixes return immediately; exhausted fuel rejects a nonempty suffix. -/
def loop (key : T → K) (smallElement eager : Bool) (wholeLength scratch : Nat) :
    Nat → State → List T → Option State
  | _, state, [] => some state
  | 0, _, _ :: _ => none
  | fuel + 1, state, item :: tail =>
      let remaining := item :: tail
      let next := nextRun key smallElement eager wholeLength remaining
      match step wholeLength scratch state next with
      | none => none
      | some stepped =>
          loop key smallElement eager wholeLength scratch fuel stepped
            (remaining.drop next.length)

/-- The public ordinary-discovery entry supplies one unit of fuel per input
element. The contract below proves that this budget cannot be exhausted. -/
def run (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) : Option State :=
  loop key smallElement eager entries.length scratch entries.length initial entries

@[simp] theorem stateView_initial (scratch : Nat) :
    stateView scratch RustDriftParallelOps.empty (initialTreeState (T := T)) = initial := rfl

/-- Legal source coordinates discharge the runtime word check and produce
exactly the accepted source depth; proof certificates do not affect the value. -/
theorem checkedDepth_eq_stepDepth (wholeLength scratch : Nat) (state : TreeState T)
    (next : MergeTree T) (bounds : StepBounds wholeLength scratch state next) :
    checkedDepth wholeLength state.scan (MergeTree.descriptor scratch state.prev)
        (MergeTree.descriptor scratch next) =
      some (stepDepth wholeLength scratch state next bounds) := by
  let left := splitLeft scratch state
  let right := state.scan + (MergeTree.descriptor scratch next).length
  let scale := RustDriftScheduler.mergeTreeScaleFactor wholeLength
  have nonzero : RustDriftScheduler.mergeTreeWord left state.scan right scale ≠ 0 :=
    bounds.word_ne_zero
  change (if h : RustDriftScheduler.mergeTreeWord left state.scan right scale ≠ 0 then
    some (RustDriftScheduler.mergeTreeDepth left state.scan right scale h)
    else none) =
      some (RustDriftScheduler.mergeTreeDepth left state.scan right scale nonzero)
  exact dif_pos nonzero

/-- The independent checked iteration agrees with one semantic driver step,
including both arrays and every scalar field of the numeric state. -/
theorem step_eq_driverStep (wholeLength scratch : Nat) (state : TreeState T)
    (next : MergeTree T) (arrays : Arrays)
    (bounds : StepBounds wholeLength scratch state next)
    (valid : state.Valid scratch)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    let depth := stepDepth wholeLength scratch state next bounds
    let collapsed := collapseTrees scratch depth state.stack state.prev
    step wholeLength scratch (stateView scratch arrays state)
        (MergeTree.descriptor scratch next) =
      some (stateView scratch (RustDriftParallelOps.push scratch arrays collapsed depth)
        (driverStep wholeLength scratch next state bounds)) := by
  dsimp only
  let emit : Option (Arrays × Nat) → Option State := fun result =>
    match result with
    | none => none
    | some (updated, active) =>
        some ⟨updated, active, MergeTree.descriptor scratch next,
          state.scan + (MergeTree.descriptor scratch next).length⟩
  let dispatch : Option RustDriftScheduler.Depth → Option State := fun result =>
    match result with
    | none => none
    | some depth =>
        emit (RustDriftParallelCollapse.collapseAndPush scratch depth arrays
          state.stack.length (MergeTree.descriptor scratch state.prev))
  have depthEq := checkedDepth_eq_stepDepth wholeLength scratch state next bounds
  have pushEq := RustDriftParallelCollapse.ordinary_state scratch
    (stepDepth wholeLength scratch state next bounds) arrays state valid initialized
  exact (congrArg dispatch depthEq).trans (congrArg emit pushEq)

/-- The array state produced by that iteration represents the next semantic
stack. This uses initialization and scheduler validity at the current head. -/
theorem step_initialized (wholeLength scratch : Nat) (state : TreeState T)
    (next : MergeTree T) (arrays : Arrays)
    (bounds : StepBounds wholeLength scratch state next)
    (valid : state.Valid scratch)
    (initialized : ParallelInitialized scratch arrays.1 arrays.2 state.stack) :
    let depth := stepDepth wholeLength scratch state next bounds
    let collapsed := collapseTrees scratch depth state.stack state.prev
    let pushed := RustDriftParallelOps.push scratch arrays collapsed depth
    ParallelInitialized scratch pushed.1 pushed.2
      (driverStep wholeLength scratch next state bounds).stack := by
  dsimp only
  let depth := stepDepth wholeLength scratch state next bounds
  have survived := RustDriftParallelCollapse.collapse_initialized scratch depth arrays
    state.stack state.prev initialized
  have room : (collapseTrees scratch depth state.stack state.prev).1.length < 66 :=
    Nat.lt_of_le_of_lt
      (RustDriftParallelCollapse.collapse_stack_length_le scratch depth arrays
        state.stack state.prev initialized)
      (RustDriftStackAccess.stack_capacity scratch state valid)
  exact RustDriftParallelOps.push_preserves
    (collapseTrees scratch depth state.stack state.prev) depth survived room

/-- Independent run creation has the descriptor of the accepted run leaf. -/
theorem nextRun_eq_descriptor (key : T → K) (smallElement eager : Bool)
    (wholeLength scratch : Nat) (remaining : List T) :
    nextRun key smallElement eager wholeLength remaining =
      MergeTree.descriptor scratch
        (createRunTree key smallElement wholeLength eager remaining) := by
  exact (createRunTree_descriptor key smallElement wholeLength scratch eager remaining).symm

/-- A nonempty suffix strictly advances the independent run descriptor. -/
theorem nextRun_positive (key : T → K) (smallElement eager : Bool)
    (wholeLength : Nat) (remaining : List T) (positive : 0 < remaining.length) :
    0 < (nextRun key smallElement eager wholeLength remaining).length := by
  rw [nextRun_eq_descriptor key smallElement eager wholeLength 0 remaining]
  exact createRunTree_length_pos key smallElement wholeLength 0 eager remaining positive

/-- The independent run descriptor never extends past the supplied suffix. -/
theorem nextRun_bounded (key : T → K) (smallElement eager : Bool)
    (wholeLength : Nat) (remaining : List T) :
    (nextRun key smallElement eager wholeLength remaining).length ≤ remaining.length := by
  rw [nextRun_eq_descriptor key smallElement eager wholeLength 0 remaining]
  exact createRunTree_length_le key smallElement wholeLength 0 eager remaining

@[simp] theorem loop_nil (key : T → K) (smallElement eager : Bool)
    (wholeLength scratch fuel : Nat) (state : State) :
    loop key smallElement eager wholeLength scratch fuel state [] = some state := by
  cases fuel <;> rfl

@[simp] theorem loop_zero_cons (key : T → K) (smallElement eager : Bool)
    (wholeLength scratch : Nat) (state : State) (item : T) (tail : List T) :
    loop key smallElement eager wholeLength scratch 0 state (item :: tail) = none := rfl

/-- The semantic loop-head invariant advances over the exact suffix consumed
by this iteration. It is used only to state and prove correspondence. -/
theorem next_head (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) (state : TreeState T) (remaining : List T)
    (head : LoopHead key entries scratch state remaining)
    (bounds : StepBounds entries.length scratch state
      (createRunTree key smallElement entries.length eager remaining)) :
    let tree := createRunTree key smallElement entries.length eager remaining
    let stepped := driverStep entries.length scratch tree state bounds
    LoopHead key entries scratch stepped
      (remaining.drop (MergeTree.descriptor scratch tree).length) := by
  dsimp only
  let tree := createRunTree key smallElement entries.length eager remaining
  refine {
    valid := driverStep_valid entries.length scratch tree state bounds head.valid
    leaves := normalStep_forestValid key scratch _ tree state head.leaves
      (createRunTree_valid key smallElement entries.length eager remaining)
    bottom := Or.inr (normalStep_hasSentinel scratch _ tree state head.bottom)
    partition := ?_
  }
  rw [driverStep_source entries.length scratch tree state bounds,
    createRunTree_source key smallElement entries.length scratch eager remaining]
  rw [List.append_assoc, List.take_append_drop]
  exact head.partition

/-- Expose one accepted discovery iteration while allowing any proofs of its
step bounds and next loop head. Proof irrelevance identifies those certificates
with the ones constructed inside `RustDriftDiscovery.discover`. -/
theorem discover_cons_eq (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) (fits : entries.length < scaleBase) (state : TreeState T)
    (item : T) (tail : List T)
    (head : LoopHead key entries scratch state (item :: tail))
    (bounds : StepBounds entries.length scratch state
      (createRunTree key smallElement entries.length eager (item :: tail)))
    (nextHead : LoopHead key entries scratch
      (driverStep entries.length scratch
        (createRunTree key smallElement entries.length eager (item :: tail)) state bounds)
      ((item :: tail).drop (MergeTree.descriptor scratch
        (createRunTree key smallElement entries.length eager (item :: tail))).length)) :
    RustDriftDiscovery.discover key smallElement eager entries scratch fits state
        (item :: tail) head =
      let tree := createRunTree key smallElement entries.length eager (item :: tail)
      let result := RustDriftDiscovery.discover key smallElement eager entries scratch fits
        (driverStep entries.length scratch tree state bounds)
        ((item :: tail).drop (MergeTree.descriptor scratch tree).length) nextHead
      ⟨result.finish, .step tree bounds result.trace, result.closed⟩ := by
  rw [RustDriftDiscovery.discover]

/-- Remaining-length fuel is sufficient for independent execution. The exact
result agrees with semantic discovery and its paired-array replay, and the
resulting arrays represent every active final cell. -/
theorem loop_discovery_contract (key : T → K) (smallElement eager : Bool)
    (entries : List T) (scratch : Nat) (fits : entries.length < scaleBase) (fuel : Nat) :
    ∀ (state : TreeState T) (remaining : List T)
      (head : LoopHead key entries scratch state remaining) (arrays : Arrays),
      remaining.length ≤ fuel →
      ParallelInitialized scratch arrays.1 arrays.2 state.stack →
      let result := RustDriftDiscovery.discover key smallElement eager entries scratch fits
        state remaining head
      let finalArrays := RustDriftParallelReplay.applyTrace result.trace arrays
      loop key smallElement eager entries.length scratch fuel
          (stateView scratch arrays state) remaining =
        some (stateView scratch finalArrays result.finish) ∧
      ParallelInitialized scratch finalArrays.1 finalArrays.2 result.finish.stack := by
  induction fuel with
  | zero =>
      intro state remaining head arrays enough initialized
      have empty : remaining = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst remaining
      dsimp only
      rw [RustDriftDiscovery.discover]
      exact ⟨rfl, initialized⟩
  | succ fuel ih =>
      intro state remaining head arrays enough initialized
      cases remaining with
      | nil =>
          dsimp only
          rw [RustDriftDiscovery.discover]
          exact ⟨rfl, initialized⟩
      | cons item tail =>
          let suffix := item :: tail
          let tree := createRunTree key smallElement entries.length eager suffix
          have positive : 0 < suffix.length := Nat.succ_pos _
          have total : state.scan + suffix.length = entries.length := head.scan_add_remaining
          let bounds : StepBounds entries.length scratch state tree :=
            createRunTree_stepBounds key smallElement entries.length scratch eager
              suffix state fits positive total.le
          let stepped := driverStep entries.length scratch tree state bounds
          let rest := suffix.drop (MergeTree.descriptor scratch tree).length
          have nextHead : LoopHead key entries scratch stepped rest :=
            next_head key smallElement eager entries scratch state suffix head bounds
          let depth := stepDepth entries.length scratch state tree bounds
          let pushed := RustDriftParallelOps.push scratch arrays
            (collapseTrees scratch depth state.stack state.prev) depth
          have nextInitialized : ParallelInitialized scratch pushed.1 pushed.2 stepped.stack :=
            step_initialized entries.length scratch state tree arrays bounds head.valid initialized
          have runPositive : 0 < (MergeTree.descriptor scratch tree).length :=
            createRunTree_length_pos key smallElement entries.length scratch eager suffix positive
          have restFuel : rest.length ≤ fuel := by
            change (suffix.drop (MergeTree.descriptor scratch tree).length).length ≤ fuel
            rw [List.length_drop]
            change suffix.length ≤ fuel + 1 at enough
            omega
          have accepted := ih stepped rest nextHead pushed restFuel nextInitialized
          have descriptor : nextRun key smallElement eager entries.length suffix =
              MergeTree.descriptor scratch tree :=
            nextRun_eq_descriptor key smallElement eager entries.length scratch suffix
          have stepAccepted : step entries.length scratch (stateView scratch arrays state)
              (nextRun key smallElement eager entries.length suffix) =
                some (stateView scratch pushed stepped) := by
            rw [descriptor]
            exact step_eq_driverStep entries.length scratch state tree arrays bounds
              head.valid initialized
          let result := RustDriftDiscovery.discover key smallElement eager entries scratch fits
            stepped rest nextHead
          let finalArrays := RustDriftParallelReplay.applyTrace result.trace pushed
          have continued :
              loop key smallElement eager entries.length scratch fuel
                  (stateView scratch pushed stepped) rest =
                some (stateView scratch finalArrays result.finish) ∧
              ParallelInitialized scratch finalArrays.1 finalArrays.2 result.finish.stack :=
            accepted
          let complete : Discovery key entries scratch state → Prop := fun found =>
            let foundArrays := RustDriftParallelReplay.applyTrace found.trace arrays
            loop key smallElement eager entries.length scratch (fuel + 1)
                (stateView scratch arrays state) suffix =
              some (stateView scratch foundArrays found.finish) ∧
            ParallelInitialized scratch foundArrays.1 foundArrays.2 found.finish.stack
          have completeStep :
              complete ⟨result.finish, .step tree bounds result.trace, result.closed⟩ := by
            change loop key smallElement eager entries.length scratch (fuel + 1)
                (stateView scratch arrays state) (item :: tail) =
              some (stateView scratch finalArrays result.finish) ∧
              ParallelInitialized scratch finalArrays.1 finalArrays.2 result.finish.stack
            constructor
            · rw [loop]
              dsimp only
              rw [stepAccepted, descriptor]
              exact continued.1
            · exact continued.2
          exact Eq.mpr
            (congrArg complete
              (discover_cons_eq key smallElement eager entries scratch fits state
                item tail head bounds nextHead))
            completeStep

/-- The entry with input-length fuel computes exactly the accepted discovery
finish and its actual paired-array writes. -/
theorem run_eq_discover (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) (fits : entries.length < scaleBase) :
    let result := RustDriftDiscovery.discover key smallElement eager entries scratch fits
      initialTreeState entries (initial_head key entries scratch)
    run key smallElement eager entries scratch =
      some (stateView scratch
        (RustDriftParallelReplay.applyTrace result.trace RustDriftParallelOps.empty)
        result.finish) := by
  exact (loop_discovery_contract key smallElement eager entries scratch fits entries.length
    initialTreeState entries (initial_head key entries scratch) RustDriftParallelOps.empty
    (Nat.le_refl _) (RustDriftParallelOps.empty_initialized scratch)).1

/-- Complete ordinary discovery succeeds, ends at the whole input length,
retains both 66-slot capacities, and respects the active-stack capacity. -/
theorem run_contract (key : T → K) (smallElement eager : Bool) (entries : List T)
    (scratch : Nat) (fits : entries.length < scaleBase) :
    ∃ finish,
      run key smallElement eager entries scratch = some finish ∧
      finish.scan = entries.length ∧
      finish.arrays.1.length = 66 ∧ finish.arrays.2.length = 66 ∧
      finish.active < 66 := by
  let result := RustDriftDiscovery.discover key smallElement eager entries scratch fits
    initialTreeState entries (initial_head key entries scratch)
  let finalArrays := RustDriftParallelReplay.applyTrace result.trace RustDriftParallelOps.empty
  have accepted := loop_discovery_contract key smallElement eager entries scratch fits
    entries.length initialTreeState entries (initial_head key entries scratch)
    RustDriftParallelOps.empty (Nat.le_refl _) (RustDriftParallelOps.empty_initialized scratch)
  refine ⟨stateView scratch finalArrays result.finish, accepted.1, ?_,
    accepted.2.runCapacity, accepted.2.depthCapacity, ?_⟩
  · have scanned := result.closed.scan_add_remaining
    simpa only [stateView, List.length_nil, Nat.add_zero] using scanned
  · exact RustDriftStackAccess.stack_capacity scratch result.finish result.closed.valid

end RegexRel.RustDriftParallelDriver
