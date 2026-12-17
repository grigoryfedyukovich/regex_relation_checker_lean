module

public import RegexRel.RegexWitnessCertificate

@[expose] public section

namespace RegexRel.RegexCanonicalCertificate

open RustSearchMachine (Query Key Profile queryBad)
open RustSearchStorage (Node nodeAt queuePop)
open RustSearchInit (State initSearch)
open RustSearchExpand (ObservationSupply poll)
open RustSearchWitness (reconstruct)

abbrev Entry (query : Query) := Key query × Option (Nat × Scalar)

def entries {query : Query} (state : State query) : List (Entry query) :=
  state.store.nodes.map fun node => (node.key, node.incoming)

/-- The certificate supplies the final allocated prefix, including queued
nodes after the found head. Check each intermediate arena against its
corresponding prefix. Every expansion rechecks all representatives and
the first-discovery insertions in their actual order. -/
def checkCut {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (claimed : List (Entry query)) (foundAt : Nat) (word : List Scalar) :
    Nat → State query → Option (State query)
  | 0, _ => none
  | fuel + 1, before => do
    if entries before = claimed.take before.store.nodes.length then
      let (head, popped) ← queuePop before.store
      if deadline ≤ clock before.observations then none
      else do
        let afterPoll := poll {before with store := popped}
        let node ← nodeAt afterPoll.store head
        let bad ← queryBad query node.key
        if bad then
          if head = foundAt ∧ reconstruct afterPoll.store head = some word ∧ entries afterPoll = claimed then
            some afterPoll
          else none
        else
          match ← RustSearchExpand.expand profile cap head deadline clock afterPoll with
          | .complete after => checkCut profile cap deadline clock claimed foundAt word fuel after
          | _ => none
    else none

theorem checked_cut_sound {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (claimed : List (Entry query)) (foundAt : Nat) (word : List Scalar)
    (fuel : Nat) (before after : State query)
    (checked : checkCut profile cap deadline clock claimed foundAt word fuel before = some after) :
    RustSearchDriver.drive profile cap deadline clock fuel before = some ⟨.found word, after⟩ ∧
      entries after = claimed := by
  induction fuel generalizing before with
  | zero => contradiction
  | succ fuel ih =>
    rw [checkCut] at checked
    split at checked
    · obtain ⟨⟨head, popped⟩, queued, remaining⟩ := Option.bind_eq_some_iff.mp checked
      dsimp only at remaining
      split at remaining
      · contradiction
      next timely =>
        obtain ⟨node, known, tag⟩ := Option.bind_eq_some_iff.mp remaining
        obtain ⟨bad, checkedBad, ending⟩ := Option.bind_eq_some_iff.mp tag
        let scanned := poll {before with store := popped}
        have nodeKnown : nodeAt scanned.store head = some node := known
        cases bad with
        | true =>
          simp only [ite_true] at ending
          split at ending
          next accepted =>
            obtain rfl := (Option.some.inj ending).symm
            have found : reconstruct scanned.store head = some word := accepted.2.1
            exact ⟨by
                rw [RustSearchDriver.drive]
                simp [queued, timely, scanned, nodeKnown, checkedBad, found],
              accepted.2.2⟩
          · contradiction
        | false =>
          simp only [Bool.false_eq_true, ite_false] at ending
          obtain ⟨result, expanded, continued⟩ := Option.bind_eq_some_iff.mp ending
          cases result with
          | timeout state suffix => contradiction
          | limit state suffix => contradiction
          | complete state =>
            obtain ⟨sound, exactNodes⟩ := ih state continued
            exact ⟨by
                rw [RustSearchDriver.drive]
                simp [queued, timely, scanned, nodeKnown, checkedBad, expanded, sound],
              exactNodes⟩
    · contradiction

def checkPrefix {query : Query} (profile : Profile query) (cap deadline : Nat) (clock : ObservationSupply)
    (nodes : List (Entry query)) (foundAt : Nat) (word : List Scalar) : Option (State query) := do
  let initialized ← initSearch profile cap (RustSearchStorage.forCap cap)
  checkCut profile cap deadline clock nodes foundAt word cap initialized

theorem checked_prefix_run {query : Query} (profile : Profile query) (cap deadline : Nat)
    (clock : ObservationSupply) (nodes : List (Entry query)) (foundAt : Nat) (word : List Scalar) (after : State query)
    (accepted : checkPrefix profile cap deadline clock nodes foundAt word = some after) :
    RustSearchDriver.run profile cap deadline clock = some ⟨.found word, after⟩ ∧ entries after = nodes := by
  obtain ⟨initial, started, checked⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ran, exactNodes⟩ := checked_cut_sound profile cap deadline clock nodes foundAt word cap initial after checked
  exact ⟨by simp [RustSearchDriver.run, started, ran], exactNodes⟩

theorem checked_prefix_minimum {query : Query} (profile : Profile query) (cap deadline wordLimit : Nat)
    (clock : ObservationSupply) (nodes : List (Entry query)) (foundAt : Nat) (word : List Scalar) (after : State query)
    (positive : 0 < cap) (room : cap * RustSearchResources.fanout query ≤ wordLimit)
    (accepted : checkPrefix profile cap deadline clock nodes foundAt word = some after) :
    word ∈ RustSearchFound.witnessLanguage query profile ∧
      ∀ other ∈ RustSearchFound.witnessLanguage query profile, RustSearchOrder.Shortlex word other := by
  have ran := (checked_prefix_run profile cap deadline clock nodes foundAt word after accepted).1
  have ⟨member, minimum, _, _, _⟩ := RustSearchFound.run_found_minimum profile cap deadline
    (RustSearchResources.fanout query) wordLimit clock positive room
    (RustSearchResources.outgoing_bound query) ⟨.found word, after⟩ word ran rfl
  exact ⟨member, minimum⟩

structure EncodedNode where
  key : RegexAbsenceCertificate.EncodedKey
  incoming : Option (Nat × Scalar)

def decodeEntry (query : Query) (node : EncodedNode) : Option (Entry query) :=
  (RegexAbsenceCertificate.decodeKey query node.key).map fun key => (key, node.incoming)

structure Certificate where
  found : RegexWitnessCertificate.Certificate
  nodes : List EncodedNode
  cutoff : Nat
  clock : List Nat

structure Budget where
  report : RegexWitnessCertificate.Budget
  nodes : Nat
  observations : Nat
  transitions : Nat

def suppliedClock (deadline : Nat) (values : List Nat) : ObservationSupply := fun i => values[i]?.getD deadline

def verify (resources : RustNfaArena.Resources) (expected : List UInt8)
    (budget : Budget) (certificate : Certificate) : Option RegexWitnessCertificate.CheckedSearch := do
  if certificate.nodes.length ≤ budget.nodes ∧ certificate.clock.length ≤ budget.observations then
    let checked ← RegexWitnessCertificate.verifySearch resources expected budget.report certificate.found
    if checked.input.order = .scalarShortlex then
      let built ← RegexAbsenceCertificate.prepare resources checked.input.query
      let nodes ← certificate.nodes.mapM (decodeEntry built.query)
      let cap := checked.input.config.maxProductStates
      let deadline := checked.input.config.timeoutMs
      let operations := cap * RustSearchResources.fanout built.query
      if 0 < cap ∧ operations ≤ resources.wordMax ∧ operations ≤ budget.transitions then
        let _ ← checkPrefix built.profile cap deadline (suppliedClock deadline certificate.clock)
          nodes certificate.cutoff checked.word
        some checked
      else none
    else none
  else none

theorem check_minimum_sound (resources : RustNfaArena.Resources) (expected : List UInt8)
    (budget : Budget) (certificate : Certificate) (result : RegexWitnessCertificate.CheckedSearch)
    (verified : verify resources expected budget certificate = some result) :
    RegexScalarCodec.decodeInput expected = some result.input ∧ result.input.order = .scalarShortlex ∧
    RegexWitnessCertificate.TagMeaning result.input.query result.word result.relation ∧
    result.word ∈ RegexAbsenceCertificate.counterexampleLanguage result.input.query ∧
    ∀ other ∈ RegexAbsenceCertificate.counterexampleLanguage result.input.query,
      RustSearchOrder.Shortlex result.word other := by
  unfold verify at verified
  split at verified
  · obtain ⟨checked, directReceipt, remaining⟩ := Option.bind_eq_some_iff.mp verified
    split at remaining
    next ordered =>
      obtain ⟨built, prepared, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      obtain ⟨nodes, readNodes, remaining⟩ := Option.bind_eq_some_iff.mp remaining
      dsimp only at remaining
      split at remaining
      next counts =>
        obtain ⟨after, acceptedPrefix, same⟩ := Option.bind_eq_some_iff.mp remaining
        obtain rfl := Option.some.inj same.symm
        have ⟨decoded, _, _, _, _, _, tag, accepted⟩ :=
          RegexWitnessCertificate.verify_search_sound resources expected budget.report certificate.found result directReceipt
        have semantics := (RegexAbsenceCertificate.prepare_exact resources result.input.query built prepared).1
        have ⟨_, smallest⟩ := checked_prefix_minimum built.profile result.input.config.maxProductStates
          result.input.config.timeoutMs resources.wordMax (suppliedClock result.input.config.timeoutMs certificate.clock)
          nodes certificate.cutoff result.word after counts.1 counts.2.1 acceptedPrefix
        exact ⟨decoded, ordered, tag, accepted, fun other member => smallest other (semantics.symm ▸ member)⟩
      · contradiction
    · contradiction
  · contradiction

namespace Controls

open RegexWitnessCertificate.Controls (one oneSide)
open RegexRel.RustSearchExhausted.Controls (crossingEdge)

def ready : List (Entry (.single one)) := [([0], none)]

theorem empty_root_controls :
    (checkPrefix (query := .single one) oneSide 2 1 (fun _ => 0) ready 0 []).isSome = true ∧
    (checkPrefix (query := .single one) oneSide 2 1 (fun _ => 0) ready 0
      [RustNfaStep.Controls.snow]).isSome = false ∧
    (checkPrefix (query := .single one) oneSide 2 1 (suppliedClock 1 []) ready 0 []).isSome = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def crossingSide : RustSearchMachine.Side crossingEdge :=
  ⟨⟨2, 2, 100⟩, 2, (RustNfaArena.checkNfa_iff _ _).mp (by decide +kernel), by decide +kernel⟩

def firstScalar : Scalar := ⟨0xD7FF, by decide +kernel⟩

def crossingPrefix : List (Entry (.single crossingEdge)) := [([0], none), ([1], some (0, firstScalar))]

theorem rejects_missing_child_and_wrong_order :
    (checkPrefix (query := .single crossingEdge) crossingSide 2 1 (fun _ => 0) crossingPrefix 1
      [firstScalar]).isSome = true ∧
    (checkPrefix (query := .single crossingEdge) crossingSide 2 1 (fun _ => 0) (crossingPrefix.take 1) 1
      [firstScalar]).isSome = false ∧
    (checkPrefix (query := .single crossingEdge) crossingSide 2 1 (fun _ => 0) crossingPrefix.reverse 1
      [firstScalar]).isSome = false := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Controls

end RegexRel.RegexCanonicalCertificate
