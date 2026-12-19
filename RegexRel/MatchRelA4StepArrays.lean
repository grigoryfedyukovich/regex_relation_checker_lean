module

public import RegexRel.MatchRelA4ClosureArrays
public import RegexRel.MatchRelA4Linked

@[expose] public section
namespace RegexRel.MatchRelA4StepArrays

open RustNfaArena (Nfa Transition readState)
open MatchRelA4StepDecode (Plan ClosureCall)
open MatchRelA4ClosureStorage (Live offer offer_exact arrays arrayLaws captured_arrays_exact)
open MatchRelA1Image (RawImage)

abbrev Scratch := Live (Array Bool) (Array Nat)

def scanRow (p : Plan) (lookup : RawImage) (capacity : Nat) (scalar : Scalar) :
    List Transition → Scratch → Option Scratch
  | [], work => some work
  | edge :: more, work => do
    let hit ← (MatchRelA1Execute.run 7 lookup edge.label.val scalar).toOption
    if hit == p.testSeenOnHit then
      let moved ← offer arrays (!p.pushOnSeen) p.writtenSeen capacity edge.target work
      scanRow p lookup capacity scalar more moved
    else scanRow p lookup capacity scalar more work

def scanSubset (p : Plan) (lookup : RawImage) (g : Nfa) (capacity : Nat) (scalar : Scalar) :
    List Nat → Scratch → Option Scratch
  | [], work => some work
  | id :: more, work => do
    let state ← readState g.states id
    let moved ← scanRow p lookup capacity scalar state.transitions work
    scanSubset p lookup g capacity scalar more moved

def targets (p : Plan) (lookup : RawImage) (g : Nfa) (capacity : Nat) (subset : List Nat) (scalar : Scalar) :
    Option (List Nat) :=
  (scanSubset p lookup g capacity scalar subset ⟨Array.replicate g.states.length p.initialSeen, #[]⟩).map
    (fun work => work.pending.toList)

def execute (p : Plan) (lookup : RawImage) (close : ClosureCall) (g : Nfa) (capacity : Nat)
    (subset : List Nat) (scalar : Scalar) : Option (List Nat) :=
  (targets p lookup g capacity subset scalar).bind (close g capacity)

theorem visit_exact (p : Plan) (capacity id : Nat) (work : Scratch) :
    (offer arrays (!p.pushOnSeen) p.writtenSeen capacity id work).map (Live.view arrayLaws) =
      p.visit capacity id (work.view arrayLaws) := by
  rw [offer_exact]
  unfold MatchRelA4Closure.offer Plan.visit
  cases tested : (work.view arrayLaws).marks[id]? with
  | none => rfl
  | some bit =>
    cases bit <;> cases polarity : p.pushOnSeen <;> rfl

theorem scan_row_exact (p : Plan) (lookup : RawImage) (capacity : Nat) (scalar : Scalar)
    (edges : List Transition) (work : Scratch) :
    (scanRow p lookup capacity scalar edges work).map (Live.view arrayLaws) =
      p.scanRow lookup capacity scalar edges (work.view arrayLaws) := by
  induction edges generalizing work with
  | nil => rfl
  | cons edge rest ih =>
    rw [scanRow, Plan.scanRow]
    cases lookupResult : (MatchRelA1Execute.run 7 lookup edge.label.val scalar).toOption with
    | none => rfl
    | some hit =>
      by_cases read : (hit == p.testSeenOnHit) = true
      · simp only [bind, Option.bind, read, ite_true]
        rw [← visit_exact]
        cases offer arrays (!p.pushOnSeen) p.writtenSeen capacity edge.target work with
        | none => rfl
        | some moved => exact ih moved
      · simp only [bind, Option.bind, read]
        exact ih work

theorem scan_subset_exact (p : Plan) (lookup : RawImage) (g : Nfa) (capacity : Nat) (scalar : Scalar)
    (subset : List Nat) (work : Scratch) :
    (scanSubset p lookup g capacity scalar subset work).map (Live.view arrayLaws) =
      p.scanSubset lookup g capacity scalar subset (work.view arrayLaws) := by
  induction subset generalizing work with
  | nil => rfl
  | cons id rest ih =>
    rw [scanSubset, Plan.scanSubset]
    cases read : readState g.states id with
    | none => rfl
    | some state =>
      simp only [bind, Option.bind]
      rw [← scan_row_exact]
      cases scanRow p lookup capacity scalar state.transitions work with
      | none => rfl
      | some moved => exact ih moved

theorem targets_exact (p : Plan) (lookup : RawImage) (g : Nfa) (capacity : Nat) (subset : List Nat)
    (scalar : Scalar) :
    targets p lookup g capacity subset scalar = p.targets lookup g capacity subset scalar := by
  let first : Scratch := ⟨Array.replicate g.states.length p.initialSeen, #[]⟩
  have initial : first.view arrayLaws = ⟨List.replicate g.states.length p.initialSeen, []⟩ := by
    simp [first, arrayLaws]
  unfold targets Plan.targets
  rw [← initial, ← scan_subset_exact]
  change (scanSubset p lookup g capacity scalar subset first).map _ =
    ((scanSubset p lookup g capacity scalar subset first).map _).map _
  cases scanSubset p lookup g capacity scalar subset first with
  | none => rfl
  | some work => simp [arrayLaws]

theorem execute_exact (p : Plan) (lookup : RawImage) (close : ClosureCall) (g : Nfa)
    (capacity : Nat) (subset : List Nat) (scalar : Scalar) :
    execute p lookup close g capacity subset scalar = p.run lookup close g capacity subset scalar := by
  rw [execute, Plan.run, targets_exact]

def methods : MatchRelA4Matches.Methods where
  start := fun g slots => MatchRelA4NfaBoundaryCaptured.start.run
    (fun graph => MatchRelA4ClosureStorage.execute arrays MatchRelA4Closure.capturedClosure graph slots) g
  advance := execute MatchRelA4StepCaptured.captured MatchRelA4StepRefine.lookup
    (MatchRelA4ClosureStorage.execute arrays MatchRelA4Closure.capturedClosure)
  accept := MatchRelA4Linked.methods.accept

theorem methods_exact : methods = MatchRelA4Linked.methods := by
  have close : MatchRelA4ClosureStorage.execute arrays MatchRelA4Closure.capturedClosure =
      MatchRelA4Closure.execute MatchRelA4Closure.capturedClosure := by
    funext g capacity seeds
    exact MatchRelA4ClosureStorage.execute_exact arrays arrayLaws _ g capacity seeds
  have advanceExact : execute MatchRelA4StepCaptured.captured MatchRelA4StepRefine.lookup
      (MatchRelA4Closure.execute MatchRelA4Closure.capturedClosure) =
        MatchRelA4StepCaptured.captured.run MatchRelA4StepRefine.lookup
          (MatchRelA4Closure.execute MatchRelA4Closure.capturedClosure) := by
    funext g capacity subset scalar
    exact execute_exact _ _ _ g capacity subset scalar
  simp only [methods, close, advanceExact]
  rfl

end RegexRel.MatchRelA4StepArrays
