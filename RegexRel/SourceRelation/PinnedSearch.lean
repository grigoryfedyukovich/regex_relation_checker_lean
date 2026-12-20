module

public import RegexRel.SourceRelation.SourceBridgeSearch
public import RegexRel.SourceRelation.Analysis

/-! The full forward product loop uses the decoded insertion and capacity
slice for each timely representative. Root allocation, FIFO reads,
acceptance, representative generation and reconstruction retain the
reviewed source models. -/

@[expose] public section
namespace RegexRel.SourceRelation.PinnedSearch

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchExpand (ObservationSupply)
open RustSearchSuccessor (Attempt)
open RustNfaArena (Nfa)
open RegexAbsenceCertificate (Prepared)
open RustNfaBackend (BackendReport)

abbrev Step (query : Query) :=
  State query → Nat → Scalar → Option (Attempt query)

def expandWith {query : Query} (attempt : Step query) (parent deadline : Nat)
    (clock : ObservationSupply) : List Scalar → State query → Option (RustSearchExpand.Result query)
  | [], before => some (.complete before)
  | letter :: remaining, before =>
    let polled := RustSearchExpand.poll before
    if deadline ≤ clock before.observations then
      some (.timeout polled (letter :: remaining))
    else do
      let outcome ← attempt polled parent letter
      match outcome with
      | .duplicate after | .queued _ after => expandWith attempt parent deadline clock remaining after
      | .limit after => some (.limit after remaining)

def expandAtWith {query : Query} (attempt : Step query) (parent deadline : Nat)
    (clock : ObservationSupply) (state : State query) : Option (RustSearchExpand.Result query) := do
  let node ← nodeAt state.store parent
  let labels ← RustSearchExpand.outgoing query node.key
  expandWith attempt parent deadline clock (RustSearchExpand.representatives labels) state

def driveWith {query : Query} (attempt : Step query) (deadline : Nat)
    (clock : ObservationSupply) : Nat → State query → Option (RustSearchDriver.Report query)
  | fuel, before =>
    match queuePop before.store with
    | none => some ⟨.exhausted, before⟩
    | some (id, poppedStore) =>
      match fuel with
      | 0 => none
      | gas + 1 => do
        let state := RustSearchExpand.poll {before with store := poppedStore}
        if deadline ≤ clock before.observations then
          pure ⟨.timeoutHead id, state⟩
        else
          let current ← nodeAt state.store id
          let hit ← queryBad query current.key
          if hit then
            let word ← Search.sourceReconstruct state.store id
            pure ⟨.found word, state⟩
          else
            let result ← expandAtWith attempt id deadline clock state
            match result with
            | .complete after => driveWith attempt deadline clock gas after
            | .timeout after suffix => pure ⟨.timeoutExpansion id suffix, after⟩
            | .limit after suffix => pure ⟨.stateLimit id suffix, after⟩

theorem expand_source {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (letters : List Scalar) (before : State query) :
    expandWith (Search.attempt profile cap) parent deadline clock letters before =
      Search.expand profile cap parent deadline clock letters before := by
  induction letters generalizing before with
  | nil => rfl
  | cons letter remaining ih =>
    rw [expandWith, Search.expand]
    simp only [ih]
    rfl

theorem expandAt_source {query : Query} (profile : Profile query) (cap parent deadline : Nat)
    (clock : ObservationSupply) (before : State query) :
    expandAtWith (Search.attempt profile cap) parent deadline clock before =
      Search.expandAt profile cap parent deadline clock before := by
  simp only [expandAtWith, Search.expandAt, expand_source]

theorem drive_source {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (fuel : Nat) (before : State query) :
    driveWith (Search.attempt profile cap) deadline clock fuel before =
      Search.drive profile cap deadline clock fuel before := by
  induction fuel generalizing before with
  | zero =>
    rw [driveWith, Search.drive]
    cases queuePop before.store <;> rfl
  | succ fuel ih =>
    rw [driveWith, Search.drive]
    simp only [expandAt_source, ih]
    rfl

/-- The pinned slice can replace the source attempt at any product state
and any representative suffix. This includes refusals with a pending key
and equality of the complete store after every completed expansion. -/
theorem expand_exact {mir : String} (pin : Pin.check mir = true)
    (kind : ProductQuery) (left right : Nfa) (profile : Profile (.product kind left right))
    (cap parent deadline : Nat) (clock : ObservationSupply) (letters : List Scalar)
    (before : State (.product kind left right)) :
    expandWith (SourceBridgeSearch.run mir profile cap) parent deadline clock letters before =
      Search.expand profile cap parent deadline clock letters before := by
  have exactAttempt : SourceBridgeSearch.run mir profile cap = Search.attempt profile cap := by
    funext state node letter
    exact SourceBridgeSearch.run_exact pin kind left right profile cap state node letter
  rw [exactAttempt]
  exact expand_source profile cap parent deadline clock letters before

theorem drive_exact {mir : String} (pin : Pin.check mir = true)
    (kind : ProductQuery) (left right : Nfa) (profile : Profile (.product kind left right))
    (cap deadline : Nat) (clock : ObservationSupply) (fuel : Nat)
    (before : State (.product kind left right)) :
    driveWith (SourceBridgeSearch.run mir profile cap) deadline clock fuel before =
      Search.drive profile cap deadline clock fuel before := by
  have exactAttempt : SourceBridgeSearch.run mir profile cap = Search.attempt profile cap := by
    funext state node letter
    exact SourceBridgeSearch.run_exact pin kind left right profile cap state node letter
  rw [exactAttempt]
  exact drive_source profile cap deadline clock fuel before

/-- The decoder supplies the successor operation that the loop executes.
The outer gate rejects a changed pin even on runs that stop at the root. -/
def run {kind : ProductQuery} {left right : Nfa} (mir : String)
    (profile : Profile (.product kind left right)) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (RustSearchDriver.Report (.product kind left right)) := do
  if Pin.check mir then
    let key ← start (.product kind left right) profile
    driveWith (SourceBridgeSearch.run mir profile cap) deadline clock (max 1 cap)
      ⟨rootStore key, 0, 0⟩
  else none

theorem run_exact {mir : String} (pin : Pin.check mir = true)
    (kind : ProductQuery) (left right : Nfa) (profile : Profile (.product kind left right))
    (cap deadline : Nat) (clock : ObservationSupply) :
    run mir profile cap deadline clock = Search.run profile cap deadline clock := by
  simp only [run, Search.run, pin, ↓reduceIte, drive_exact pin kind left right profile cap deadline clock]

theorem rejects_changed_pin {mir : String} (changed : Pin.check mir = false)
    {kind : ProductQuery} {left right : Nfa} (profile : Profile (.product kind left right))
    (cap deadline : Nat) (clock : ObservationSupply) :
    run mir profile cap deadline clock = none := by
  simp [run, changed]

def runQuery (mir : String) (cap deadline : Nat) (clock : ObservationSupply) :
    (query : Query) → Profile query → Option (RustSearchDriver.Report query)
  | .single _, profile => Search.run profile cap deadline clock
  | .product kind left right, profile => run (kind := kind) (left := left) (right := right) mir profile cap deadline clock

theorem run_query_exact {mir : String} (pin : Pin.check mir = true)
    (cap deadline : Nat) (clock : ObservationSupply) (query : Query) (profile : Profile query) :
    runQuery mir cap deadline clock query profile = Search.run profile cap deadline clock := by
  cases query with
  | single => rfl
  | product kind left right => exact run_exact pin kind left right profile cap deadline clock

def runPrepared (mir : String) (built : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (RustSearchDriver.Report built.query) :=
  runQuery mir cap deadline clock built.query built.profile

theorem run_prepared_exact {mir : String} (pin : Pin.check mir = true)
    (built : Prepared) (cap deadline : Nat) (clock : ObservationSupply) :
    runPrepared mir built cap deadline clock = Search.run built.profile cap deadline clock :=
  run_query_exact pin cap deadline clock built.query built.profile

def attemptPrepared (mir : String) (built : Prepared) (cap deadline : Nat)
    (clock : ObservationSupply) : Option (Except String BackendReport) := do
  let result ← runPrepared mir built cap deadline clock
  pure (Validation.validate built.profile (beforeValidation result))

theorem attempt_prepared_exact {mir : String} (pin : Pin.check mir = true)
    (built : Prepared) (cap deadline : Nat) (clock : ObservationSupply) :
    attemptPrepared mir built cap deadline clock =
      RegexRel.SourceRelation.attemptPrepared built cap deadline clock := by
  simp only [attemptPrepared, RegexRel.SourceRelation.attemptPrepared, run_prepared_exact pin]

end RegexRel.SourceRelation.PinnedSearch
