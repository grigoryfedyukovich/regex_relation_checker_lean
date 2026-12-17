module

public import RegexRel.RustOrientation

@[expose] public section

namespace RegexRel.RustOrientationExhaustion

open RustReverseFifo RustReverseFifoDriver RustReverseFifoLayers
open RustReverseSearch (DagNode RestrictedPath)
open RustOrientation (Outcome Sound reverseResultOutcome)

theorem found_queue_never_exhausts {S : Type} [DecidableEq S] (machine : Machine Scalar S)
    (letters : S → List Scalar) (cap deadline depth : Nat) (obs : List Observation)
    (state after : QueueState S) (hit : state.hitDepth = some depth) (known : state.targets ≠ []) :
    run machine letters cap deadline obs state ≠ .exhausted after := by
  induction obs generalizing state with
  | nil =>
    intro reported
    cases queue : state.pending <;> simp [run,queue,known] at reported
  | cons sample tail ih =>
    intro reported
    cases queue : state.pending with
    | nil => simp [run,queue,known] at reported
    | cons id rest =>
      by_cases late : deadline ≤ sample.popTime
      · simp [run,poll,queue,late] at reported
      · cases stored : state.nodes[id]? with
        | none => simp [run,poll,queue,late,stored] at reported
        | some node =>
          by_cases deeper : depth < node.depth
          · simp [run,poll,queue,late,stored,hit,deeper] at reported
          · cases accepts : machine.accept node.key with
            | false =>
              let next := {state with pending := rest}
              have continued : run machine letters cap deadline tail next = .exhausted after := by
                have polled : poll machine deadline sample.popTime state = .skipped next := by
                  simp [poll,queue,late,stored,hit,deeper,accepts,next]
                simpa only [run,queue,polled] using reported
              exact ih next hit known continued
            | true =>
              let next := {state with
                pending := rest
                hitDepth := some depth
                targets := state.targets ++ [id]}
              have continued : run machine letters cap deadline tail next = .exhausted after := by
                have polled : poll machine deadline sample.popTime state = .skipped next := by
                  simp [poll,queue,late,stored,hit,deeper,accepts,next]
                simpa only [run,queue,polled] using reported
              exact ih next rfl (by simp [next]) continued

theorem exhausted_retired_endpoint {S : Type} (machine : Machine Scalar S) (letters : S → List Scalar)
    (state : QueueState S) (next : Nat) (ready : ActiveFrontier machine letters state next)
    (empty : state.pending = []) :
    ∀ {key word}, RestrictedPath machine letters key word → machine.accept key = false := by
  have span := congrArg List.length ready.queue.image
  rw [empty] at span
  simp at span
  have allRetired : next = state.nodes.length := by have := ready.queue.bound; omega
  have reached : ∀ {key word}, RestrictedPath machine letters key word →
      ∃ (id : Nat) (node : DagNode S), state.nodes[id]? = some node ∧ node.key = key := by
    intro key word trace
    induction trace with
    | root =>
      obtain ⟨row,read,key,_⟩ := ready.rooted.root
      exact ⟨0,row,read,key⟩
    | @extend source word letter earlier allowed ih =>
      obtain ⟨id,node,read,key⟩ := ih
      have retired : id < next := by rw [allRetired]; exact (List.getElem?_eq_some_iff.mp read).1
      obtain ⟨child,destination,stored,step,_,_⟩ :=
        ready.covered id node retired read letter (by simpa [key] using allowed)
      exact ⟨child,destination,stored,by simpa [key] using step⟩
  intro key word path
  obtain ⟨id,node,stored,identical⟩ := reached path
  have prior : id < next := by rw [allRetired]; exact (List.getElem?_eq_some_iff.mp stored).1
  exact identical ▸ ready.rejected id node prior stored

theorem successful_exhaustion_rejects_all_representatives {S : Type} [DecidableEq S]
    (machine : Machine Scalar S) (letters : S → List Scalar) (cap deadline : Nat)
    (obs : List Observation) (state after : QueueState S) (next : Nat)
    (ready : ActiveFrontier machine letters state next)
    (reported : run machine letters cap deadline obs state = .exhausted after) :
    ∀ {key word}, RestrictedPath machine letters key word → machine.accept key = false := by
  induction obs generalizing state next with
  | nil =>
    cases queue : state.pending with
    | nil => exact exhausted_retired_endpoint machine letters state next ready queue
    | cons id rest => simp [run,queue] at reported
  | cons sample tail ih =>
    cases queue : state.pending with
    | nil => exact exhausted_retired_endpoint machine letters state next ready queue
    | cons id rest =>
      by_cases late : deadline ≤ sample.popTime
      · simp [run,poll,queue,late] at reported
      · cases stored : state.nodes[id]? with
        | none => simp [run,poll,queue,late,stored] at reported
        | some node =>
          cases accepts : machine.accept node.key with
          | true =>
            have continued := (run_at_first_target machine letters cap deadline state id node rest sample tail
              queue stored (Nat.lt_of_not_ge late) ready.searching accepts).symm.trans reported
            exact (found_queue_never_exhausts machine letters cap deadline node.depth tail _ after
              rfl (by simp) continued).elim
          | false =>
            let popped := {state with pending := rest}
            have polled : poll machine deadline sample.popTime state = .expand id node popped := by
              simp [poll,queue,late,stored,ready.searching,accepts,popped]
            cases sampled : sampleEdges (letters node.key) sample.edgeTimes with
            | none => simp [run,queue,polled,sampled] at reported
            | some edges =>
              cases scanned : scanEdges machine cap deadline id node edges popped with
              | stateLimit _ | timedOut _ => simp [run,queue,polled,sampled,scanned] at reported
              | done advanced =>
                have nextReady := sampled_expansion_preserves_frontier machine letters cap deadline next id node
                  sample edges state popped advanced ready polled sampled scanned
                have reduced : run machine letters cap deadline tail advanced = .exhausted after := by
                  simpa only [run,queue,polled,sampled,scanned] using reported
                exact ih advanced (next+1) nextReady reduced

open RustReverseSearch (AdmittedKey reversedNfa reverseMachine reverseColumns ReverseResult)
open RustSearchMachine (Side ProductQuery)
open RustNfaArena (Nfa)
open RustSearchFound (witnessLanguage)

theorem exhausted_binary_reverse_rejects_all (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (cap deadline : Nat) (obs : List Observation)
    (after : QueueState (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right))))
    (reported : let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
      run machine reverseColumns cap deadline obs (start machine) = .exhausted after) :
    ∀ word, word ∉ witnessLanguage (.product kind left right) (a,b) := by
  let query := RustSearchMachine.Query.product kind (reversedNfa left) (reversedNfa right)
  let machine := reverseMachine query (ar,br)
  have exhausted : run machine reverseColumns cap deadline obs (start machine) = .exhausted after := reported
  intro word witness
  have accepts : machine.accept (machine.run word.reverse) = true :=
    (RustReverseSearch.reverse_word_exact query (ar,br) word.reverse).mpr
      ((RustReverseSearch.reverse_product_witness_exact kind left right a b ar br word).mpr witness)
  obtain ⟨representative,uses,same,length,order⟩ :=
    RustReverseSearch.reverse_representative_word machine (RustReverseSearch.sinkingKey query) reverseColumns
      (RustReverseSearch.reverse_columns_cover query (ar,br)) (RustReverseSearch.reverse_sink query (ar,br)).2
      (RustReverseSearch.reverse_sink query (ar,br)).1 machine.start word.reverse accepts
  have path : RestrictedPath machine reverseColumns (machine.run representative) representative :=
    (RustReverseSearch.restricted_exact machine reverseColumns _ _).mpr ⟨rfl,uses⟩
  have rejects := successful_exhaustion_rejects_all_representatives machine reverseColumns cap deadline obs
    (start machine) after 0 (initial_frontier machine reverseColumns) exhausted path
  change machine.accept (machine.runFrom machine.start representative) = false at rejects
  rw [same] at rejects
  change machine.accept (machine.runFrom machine.start word.reverse) = true at accepts
  rw [rejects] at accepts
  cases accepts

open RustOrientation (Budget Attempt Engine Request Orientation OrderClaim autoBinary probeBudget)

def checkedReverseOutcome (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right)
    (result : RustReverseFifoDriver.Result
      (AdmittedKey (.product kind (reversedNfa left) (reversedNfa right)))) : Outcome :=
  match result with
  | .found state => reverseResultOutcome (finishDriver kind left right a b state)
  | .exhausted _ => .exhausted
  | .timedOut _ => .timeout
  | .stateLimit _ => .stateLimit
  | .incomplete => .unsupported

def summarizeReverse {S : Type} (result : RustReverseFifoDriver.Result S)
    (outcome : Outcome) (elapsed : Nat) (projectedCost : Nat → Nat → Nat) : Attempt :=
  match result with
  | .found state | .exhausted state | .timedOut state | .stateLimit state =>
    ⟨outcome,state.nodes.length,state.transitions,elapsed,projectedCost state.nodes.length state.transitions⟩
  | .incomplete => ⟨outcome,0,0,elapsed,0⟩

theorem summarize_reverse_outcome {S : Type} (result : RustReverseFifoDriver.Result S)
    (outcome : Outcome) (elapsed : Nat) (projectedCost : Nat → Nat → Nat) :
    (summarizeReverse result outcome elapsed projectedCost).outcome = outcome := by
  cases result <;> rfl

def reverseAttemptFor (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (budget : Budget) (observations : List Observation) (elapsed : Nat) (projectedCost : Nat → Nat → Nat) : Attempt :=
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  let result := run machine reverseColumns budget.states budget.ms observations (start machine)
  summarizeReverse result (checkedReverseOutcome kind left right a b result) elapsed projectedCost

theorem reverseAttemptFor_sound (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (budget : Budget) (observations : List Observation) (elapsed : Nat) (projectedCost : Nat → Nat → Nat) :
    Sound (witnessLanguage (.product kind left right) (a,b)) .originalShortlex
      (reverseAttemptFor kind left right a b ar br budget observations elapsed projectedCost).outcome := by
  simp only [reverseAttemptFor,summarize_reverse_outcome]
  let machine := reverseMachine (.product kind (reversedNfa left) (reversedNfa right)) (ar,br)
  change Sound _ _ (checkedReverseOutcome kind left right a b
    (run machine reverseColumns budget.states budget.ms observations (start machine)))
  cases observed : run machine reverseColumns budget.states budget.ms observations (start machine) with
  | found state =>
    obtain ⟨word,tag,finished,minimum,_⟩ :=
      actual_fifo_reconstructs_original_shortlex kind left right a b ar br
        budget.states budget.ms observations state observed
    simp only [checkedReverseOutcome,finished,reverseResultOutcome]
    exact ⟨⟨minimum.1,fun other member => WordOrder.length_le (minimum.2 other member)⟩,fun _ => minimum⟩
  | exhausted state =>
    exact exhausted_binary_reverse_rejects_all kind left right a b ar br
      budget.states budget.ms observations state observed
  | timedOut _ | stateLimit _ | incomplete => trivial

def forwardAttemptFor {query : RustSearchMachine.Query} (profile : RustSearchMachine.Profile query)
    (budget : Budget) (clock : RustSearchExpand.ObservationSupply) (elapsed : Nat) (projectedCost : Nat → Nat → Nat) : Attempt :=
  match RustSearchDriver.run profile budget.states budget.ms clock with
  | none => ⟨.unsupported,0,0,elapsed,0⟩
  | some report =>
    let states := report.after.store.nodes.length
    let transitions := report.after.generated
    ⟨RustOrientation.forwardReportOutcome report.reason,states,transitions,elapsed,projectedCost states transitions⟩

theorem forwardAttemptFor_sound {query : RustSearchMachine.Query} (profile : RustSearchMachine.Profile query)
    (budget : Budget) (clock : RustSearchExpand.ObservationSupply) (elapsed : Nat) (projectedCost : Nat → Nat → Nat) :
    Sound (witnessLanguage query profile) .originalShortlex (forwardAttemptFor profile budget clock elapsed projectedCost).outcome := by
  unfold forwardAttemptFor
  cases actual : RustSearchDriver.run profile budget.states budget.ms clock with
  | none => trivial
  | some report =>
    have positive : 0 < budget.states := by
      by_contra nonpositive
      have zero : budget.states = 0 := by omega
      simp [RustSearchDriver.run,RustSearchInit.initSearch,zero] at actual
    exact RustOrientation.automata_forward_claim_supported profile budget.states budget.ms
      (budget.states * RustSearchResources.fanout query) clock positive (Nat.le_refl _) report actual

def binaryEngine (kind : ProductQuery) (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (forwardClock : Budget → RustSearchExpand.ObservationSupply)
    (reverseClock : Budget → List Observation)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat) :
    Engine (.binary (witnessLanguage (.product kind left right) (a,b))) .originalShortlex .originalShortlex where
  forward budget := forwardAttemptFor (query := .product kind left right) (a,b)
    budget (forwardClock budget) (spent false budget) (cost false budget)
  reversed budget := reverseAttemptFor kind left right a b ar br
    budget (reverseClock budget) (spent true budget) (cost true budget)
  forwardSound budget := forwardAttemptFor_sound (query := .product kind left right) (a,b)
    budget (forwardClock budget) (spent false budget) (cost false budget)
  reversedSound budget := reverseAttemptFor_sound kind left right a b ar br
    budget (reverseClock budget) (spent true budget) (cost true budget)

open RustSearchMachine (eNfa)

theorem single_driver_language (nfa : Nfa) (profile : Side nfa) :
    witnessLanguage (.single nfa) profile = (eNfa nfa profile).accepts := by
  ext word
  exact RustSearchFound.single_witness_language nfa profile word

def emptyEngine (nfa : Nfa) (forward : Side nfa) (backward : Side (reversedNfa nfa))
    (clock : Bool → Budget → RustSearchExpand.ObservationSupply)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat) :
    Engine (.empty (eNfa nfa forward).accepts) .originalShortlex .originalShortlex where
  forward budget := forwardAttemptFor (query := .single nfa) forward budget
    (clock false budget) (spent false budget) (cost false budget)
  reversed budget := forwardAttemptFor (query := .single (reversedNfa nfa)) backward budget
    (clock true budget) (spent true budget) (cost true budget)
  forwardSound budget := by
    have proved := forwardAttemptFor_sound (query := .single nfa) forward budget
      (clock false budget) (spent false budget) (cost false budget)
    rw [single_driver_language] at proved
    exact proved
  reversedSound budget := by
    have proved := forwardAttemptFor_sound (query := .single (reversedNfa nfa)) backward budget
      (clock true budget) (spent true budget) (cost true budget)
    have languageReversed : (eNfa (reversedNfa nfa) backward).accepts =
        (eNfa nfa forward).accepts.reverse := by
      ext word
      exact RustReverseSearch.nfa_reversal_exact nfa forward backward word
    rw [single_driver_language,languageReversed] at proved
    exact RustOrientation.weaken_order proved (by intro impossible; cases impossible)

def matchOutcome (word : List Scalar) : RustNfaMatch.Stop → Outcome
  | .decided true => .found word
  | .decided false => .exhausted
  | .timeout => .timeout
  | .stateLimit _ => .stateLimit

theorem match_attempt_sound (nfa : Nfa) (profile : Side nfa) (word : List Scalar)
    (budget : Budget) (clock : RustSearchExpand.ObservationSupply)
    (report : RustNfaMatch.Report)
    (ran : RustNfaMatch.run nfa profile.capacity budget.states budget.ms clock word = some report) :
    Sound (Request.membership (eNfa nfa profile).accepts word).witnesses
      .originalShortlex (matchOutcome word report.stop) := by
  obtain ⟨_,_,_,_,_,checked⟩ := RustNfaMatch.match_input_contract profile.wellFormed profile.reserved ran
  cases answer : report.stop with
  | decided flag =>
    cases flag with
    | false =>
      intro candidate accepted
      have member : word ∈ (RustNfaArena.interpret nfa profile.wellFormed).toMathlib.accepts :=
        accepted.2
      cases (checked false answer).1.mpr member
    | true =>
      have member : word ∈ (eNfa nfa profile).accepts := (checked true answer).1.mp rfl
      refine ⟨⟨⟨rfl,member⟩,?_⟩,?_⟩
      · intro other also
        have equal : other = word := also.1
        simp [equal]
      · intro _
        refine ⟨⟨rfl,member⟩,?_⟩
        intro other also
        have equal : other = word := also.1
        subst other
        exact WordOrder.refl word
  | timeout | stateLimit _ => trivial

def matchAttemptFor (nfa : Nfa) (profile : Side nfa) (word : List Scalar)
    (budget : Budget) (clock : RustSearchExpand.ObservationSupply)
    (elapsed : Nat) (projectedCost : Nat → Nat → Nat) : Attempt :=
  match RustNfaMatch.run nfa profile.capacity budget.states budget.ms clock word with
  | none => ⟨.unsupported,0,0,elapsed,0⟩
  | some report =>
    let states := report.position.seen.card
    ⟨matchOutcome word report.stop,states,report.transitions,elapsed,projectedCost states report.transitions⟩

theorem matchAttemptFor_sound (nfa : Nfa) (profile : Side nfa) (word : List Scalar)
    (budget : Budget) (clock : RustSearchExpand.ObservationSupply)
    (elapsed : Nat) (projectedCost : Nat → Nat → Nat) :
    Sound (Request.membership (eNfa nfa profile).accepts word).witnesses .originalShortlex
      (matchAttemptFor nfa profile word budget clock elapsed projectedCost).outcome := by
  unfold matchAttemptFor
  cases ran : RustNfaMatch.run nfa profile.capacity budget.states budget.ms clock word with
  | none => trivial
  | some report => exact match_attempt_sound nfa profile word budget clock report ran

theorem reversed_match_language (nfa : Nfa) (forward : Side nfa) (backward : Side (reversedNfa nfa))
    (word : List Scalar) :
    (Request.membership (eNfa (reversedNfa nfa) backward).accepts word.reverse).witnesses =
      (Request.membership (eNfa nfa forward).accepts word).witnesses.reverse := by
  ext candidate
  change (candidate = word.reverse ∧ word.reverse ∈ (eNfa (reversedNfa nfa) backward).accepts) ↔
    (candidate.reverse = word ∧ word ∈ (eNfa nfa forward).accepts)
  rw [RustReverseSearch.nfa_reversal_exact, List.reverse_reverse]
  have same : candidate = word.reverse ↔ candidate.reverse = word := by
    constructor
    · rintro rfl
      exact List.reverse_reverse word
    · intro equal
      simpa using congrArg List.reverse equal
  rw [same]

def matchEngine (nfa : Nfa) (forward : Side nfa) (backward : Side (reversedNfa nfa))
    (word : List Scalar) (clock : Bool → Budget → RustSearchExpand.ObservationSupply)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat) :
    Engine (.membership (eNfa nfa forward).accepts word) .originalShortlex .originalShortlex where
  forward budget := matchAttemptFor nfa forward word budget (clock false budget)
    (spent false budget) (cost false budget)
  reversed budget := matchAttemptFor (reversedNfa nfa) backward word.reverse budget (clock true budget)
    (spent true budget) (cost true budget)
  forwardSound budget := matchAttemptFor_sound nfa forward word budget (clock false budget)
    (spent false budget) (cost false budget)
  reversedSound budget := by
    have proved := matchAttemptFor_sound (reversedNfa nfa) backward word.reverse budget
      (clock true budget) (spent true budget) (cost true budget)
    rw [reversed_match_language nfa forward] at proved
    exact RustOrientation.weaken_order proved (by intro impossible; cases impossible)

namespace Controls

def exhaustedExample : Machine Scalar Nat where
  start := 0
  step state _ := state
  accept _ := false

theorem finite_nonaccepting_frontier_is_exhausted :
    (match run exhaustedExample (fun _ => []) 2 1 [⟨0,[]⟩] (start exhaustedExample) with
      | .exhausted _ => true
      | _ => false) = true := by decide +kernel

theorem absent_observation_yields_incomplete :
    (match run exhaustedExample (fun _ => []) 2 1 [] (start exhaustedExample) with
      | .incomplete => true
      | _ => false) = true := by decide +kernel

def fallbackFixture (direction : RustOrientation.Direction) (budget : Budget) : Attempt :=
  match direction with
  | .forward => ⟨.timeout,2,7,1,9⟩
  | .reversed =>
    if budget.states = 5 then ⟨.stateLimit,3,4,3,7⟩
    else ⟨.exhausted,budget.states,budget.ms,4,0⟩

theorem both_probes_charge_the_reverse_fallback :
    let result := autoBinary fallbackFixture ⟨100,100⟩ 8
    result.result.outcome.definitive = true ∧
    result.result.states = 100 ∧ result.result.transitions = 103 ∧
    result.telemetry.chosen = some .reversed ∧
    result.telemetry.reason = .forwardTimeout := by decide +kernel

end Controls

end RegexRel.RustOrientationExhaustion
