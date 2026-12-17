module

public import RegexRel.RustReverseFifoLayers
public import RegexRel.Reversal

@[expose] public section

namespace RegexRel.RustOrientation

open WordOrder (IsMinimum)

inductive QueryPath where
  | binary | empty | membership
  deriving DecidableEq

inductive Direction where
  | forward | reversed
  deriving DecidableEq

inductive Orientation where
  | forward | reversed | auto
  deriving DecidableEq

inductive OrderClaim where
  | originalShortlex
  | orientationSpecific
  deriving DecidableEq

def reversedClaim (forward binaryReverse : OrderClaim) : QueryPath → OrderClaim
  | .binary => binaryReverse
  | .empty => .orientationSpecific
  | .membership => forward

def claimFor (path : QueryPath) (orientation : Orientation) (forward binaryReverse : OrderClaim) : OrderClaim :=
  match orientation,path with
  | .forward,_ | .auto,.empty | .auto,.membership => forward
  | .reversed,path => reversedClaim forward binaryReverse path
  | .auto,.binary => if forward = binaryReverse then forward else .orientationSpecific

inductive Outcome where
  | found (word : List Scalar)
  | exhausted
  | timeout
  | stateLimit
  | unsupported

def Shortest (language : Language Scalar) (word : List Scalar) : Prop :=
  word ∈ language ∧ ∀ other ∈ language, word.length ≤ other.length

def Sound (language : Language Scalar) (claim : OrderClaim) : Outcome → Prop
  | .found word => Shortest language word ∧ (claim = .originalShortlex → IsMinimum language word)
  | .exhausted => ∀ word, word ∉ language
  | .timeout | .stateLimit | .unsupported => True

def mapReversed : Outcome → Outcome
  | .found word => .found word.reverse
  | result => result

theorem weaken_order {language : Language Scalar} {outcome : Outcome} {strong weak : OrderClaim}
    (sound : Sound language strong outcome) (admits : weak = .originalShortlex → strong = .originalShortlex) :
    Sound language weak outcome := by
  cases outcome with
  | found word => exact ⟨sound.1,fun used => sound.2 (admits used)⟩
  | exhausted | timeout | stateLimit | unsupported => exact sound

theorem reverse_preserves_shortest (language : Language Scalar) (outcome : Outcome)
    (sound : Sound language.reverse .orientationSpecific outcome) :
    Sound language .orientationSpecific (mapReversed outcome) := by
  cases outcome with
  | found word =>
    have earliest : Shortest language.reverse word := sound.1
    refine ⟨⟨earliest.1,?_⟩,by intro impossible; cases impossible⟩
    intro other member
    simpa only [List.length_reverse] using
      earliest.2 other.reverse (Language.reverse_mem_reverse.mpr member)
  | exhausted =>
    intro word member
    exact sound word.reverse (Language.reverse_mem_reverse.mpr member)
  | timeout | stateLimit | unsupported => trivial

structure Budget where
  states : Nat
  ms : Nat

def probeBudget (budget : Budget) : Budget :=
  ⟨min 512 (max 1 ((budget.states+19)/20)),min 50 (max 1 ((budget.ms+19)/20))⟩

theorem positive_probe_budget (budget : Budget) (states : 0 < budget.states) (ms : 0 < budget.ms) :
    0 < (probeBudget budget).states ∧ (probeBudget budget).states ≤ budget.states ∧
      0 < (probeBudget budget).ms ∧ (probeBudget budget).ms ≤ budget.ms := by
  have floors (cap total : Nat) (capPositive : 0 < cap) (positive : 0 < total) :
      0 < min cap (max 1 ((total+19)/20)) ∧ min cap (max 1 ((total+19)/20)) ≤ total := by
    constructor
    · exact Nat.lt_min.mpr ⟨capPositive,(by decide : 0 < 1).trans_le (Nat.le_max_left _ _)⟩
    · exact (Nat.min_le_right _ _).trans (Nat.max_le.mpr ⟨positive,by omega⟩)
  exact ⟨(floors 512 budget.states (by decide) states).1,(floors 512 budget.states (by decide) states).2,
    (floors 50 budget.ms (by decide) ms).1,(floors 50 budget.ms (by decide) ms).2⟩

structure Attempt where
  outcome : Outcome
  states : Nat
  transitions : Nat
  elapsed : Nat
  cost : Nat

def Outcome.definitive : Outcome → Bool
  | .found _ | .exhausted => true
  | _ => false

def Outcome.isUnsupported : Outcome → Bool
  | .unsupported => true
  | _ => false

def Outcome.isTimeout : Outcome → Bool
  | .timeout => true
  | _ => false

inductive SelectionReason where
  | forwardDefinitive | reversedDefinitive
  | forwardTimeExhausted | forwardStatesExhausted | probeTimeExhausted | probeStatesExhausted
  | forwardUnsupported | reversedUnsupported | forwardTimeout | reversedTimeout
  | reversedCheaper | forwardHysteresis
  deriving DecidableEq

def select (forward reverse : Attempt) : Direction × SelectionReason :=
  if forward.outcome.isUnsupported && !reverse.outcome.isUnsupported then (.reversed,.forwardUnsupported)
  else if reverse.outcome.isUnsupported then (.forward,.reversedUnsupported)
  else if forward.outcome.isTimeout && !reverse.outcome.isTimeout then (.reversed,.forwardTimeout)
  else if reverse.outcome.isTimeout && !forward.outcome.isTimeout then (.forward,.reversedTimeout)
  else if reverse.cost < forward.cost && reverse.cost*100 ≤ forward.cost*80 then (.reversed,.reversedCheaper)
  else (.forward,.forwardHysteresis)

structure Telemetry where
  chosen : Option Direction
  reason : SelectionReason
  forward : Attempt
  reverse : Option Attempt

structure AutoResult where
  result : Attempt
  telemetry : Telemetry

def autoBinary (both : Direction → Budget → Attempt) (cap : Budget) (totalElapsed : Nat) : AutoResult :=
  let small := probeBudget cap
  let forward := both .forward small
  if forward.outcome.definitive then
    ⟨forward,⟨some .forward,.forwardDefinitive,forward,none⟩⟩
  else if cap.ms ≤ forward.elapsed then
    ⟨forward,⟨none,.forwardTimeExhausted,forward,none⟩⟩
  else if cap.states ≤ forward.states then
    ⟨forward,⟨none,.forwardStatesExhausted,forward,none⟩⟩
  else
    let reverse := both .reversed small
    let summed := forward.states + reverse.states
    let transitions := forward.transitions + reverse.transitions
    let report := fun result direction reason => AutoResult.mk result ⟨direction,reason,forward,some reverse⟩
    if reverse.outcome.definitive then
      report {reverse with states := summed,transitions := transitions,elapsed := totalElapsed}
        (some .reversed) .reversedDefinitive
    else if cap.ms ≤ totalElapsed then
      report ⟨.timeout,summed,transitions,totalElapsed,0⟩ none .probeTimeExhausted
    else if cap.states ≤ summed then
      report ⟨.stateLimit,summed,transitions,totalElapsed,0⟩ none .probeStatesExhausted
    else
      let selected := select forward reverse
      let result := both selected.1 ⟨cap.states-summed,cap.ms-totalElapsed⟩
      report {result with states := summed+result.states,transitions := transitions+result.transitions}
        (some selected.1) selected.2

def capToClaims (forward reversed : OrderClaim) : Direction → OrderClaim
  | .forward => forward
  | .reversed => reversed

theorem auto_claim_supported (forward reversed : OrderClaim) (direction : Direction)
    (claim : claimFor .binary .auto forward reversed = .originalShortlex) :
    capToClaims forward reversed direction = .originalShortlex := by
  by_cases equal : forward = reversed
  · cases direction <;> simpa [claimFor,equal,capToClaims] using claim
  · simp [claimFor,equal] at claim

theorem auto_binary_result_sound (language : Language Scalar) (forward reversed : OrderClaim)
    (engine : Direction → Budget → Attempt) (cap : Budget) (elapsed : Nat)
    (capability : ∀ direction budget, Sound language (capToClaims forward reversed direction)
      (engine direction budget).outcome) :
    Sound language (claimFor .binary .auto forward reversed) (autoBinary engine cap elapsed).result.outcome := by
  let f := engine .forward (probeBudget cap)
  let r := engine .reversed (probeBudget cap)
  have forwardSound := weaken_order (capability .forward (probeBudget cap))
    (auto_claim_supported forward reversed .forward)
  have reverseSound := weaken_order (capability .reversed (probeBudget cap))
    (auto_claim_supported forward reversed .reversed)
  by_cases forwardDefinitive : f.outcome.definitive = true
  · simpa [autoBinary,f,forwardDefinitive] using forwardSound
  · by_cases forwardTime : cap.ms ≤ f.elapsed
    · simpa [autoBinary,f,forwardDefinitive,forwardTime] using forwardSound
    · by_cases forwardStates : cap.states ≤ f.states
      · simpa [autoBinary,f,forwardDefinitive,forwardTime,forwardStates] using forwardSound
      · by_cases reversedDefinitive : r.outcome.definitive = true
        · simpa [autoBinary,f,r,forwardDefinitive,forwardTime,forwardStates,reversedDefinitive] using reverseSound
        · by_cases elapsedLimit : cap.ms ≤ elapsed
          · simp [autoBinary,f,r,forwardDefinitive,forwardTime,forwardStates,reversedDefinitive,elapsedLimit,Sound]
          · by_cases stateLimit : cap.states ≤ f.states+r.states
            · simp [autoBinary,f,r,forwardDefinitive,forwardTime,forwardStates,reversedDefinitive,elapsedLimit,stateLimit,Sound]
            · have fallback := weaken_order
                (capability (select f r).1 ⟨cap.states-(f.states+r.states),cap.ms-elapsed⟩)
                (auto_claim_supported forward reversed (select f r).1)
              simpa [autoBinary,f,r,forwardDefinitive,forwardTime,forwardStates,reversedDefinitive,elapsedLimit,stateLimit]
                using fallback

inductive Request where
  | binary (witnessLanguage : Language Scalar)
  | empty (language : Language Scalar)
  | membership (language : Language Scalar) (input : List Scalar)

def Request.path : Request → QueryPath
  | .binary _ => .binary
  | .empty _ => .empty
  | .membership _ _ => .membership

def Request.witnesses : Request → Language Scalar
  | .binary witnesses | .empty witnesses => witnesses
  | .membership language input => {word | word = input ∧ input ∈ language}

theorem match_witness_order (language : Language Scalar) (input : List Scalar) (outcome : Outcome)
    (sound : Sound (Request.membership language input).witnesses .orientationSpecific outcome) (claim : OrderClaim) :
    Sound (Request.membership language input).witnesses claim outcome := by
  cases outcome with
  | found word =>
    refine ⟨sound.1,fun _ => ⟨sound.1.1,?_⟩⟩
    intro other member
    have same : word = other := sound.1.1.1.trans member.1.symm
    subst other
    exact WordOrder.refl word
  | exhausted | timeout | stateLimit | unsupported => exact sound

structure Engine (request : Request) (forwardOrder reverseBinaryOrder : OrderClaim) where
  forward : Budget → Attempt
  reversed : Budget → Attempt
  forwardSound : ∀ budget, Sound request.witnesses forwardOrder (forward budget).outcome
  reversedSound : ∀ budget,
    match request with
    | .binary language => Sound language reverseBinaryOrder (reversed budget).outcome
    | .empty language => Sound language.reverse .orientationSpecific (reversed budget).outcome
    | .membership language input =>
      Sound (Request.membership language input).witnesses.reverse .orientationSpecific (reversed budget).outcome

def reversedAttempt {request forwardOrder reverseBinaryOrder}
    (engine : Engine request forwardOrder reverseBinaryOrder) (budget : Budget) : Attempt :=
  let result := engine.reversed budget
  match request.path with
  | .binary => result
  | .empty | .membership => {result with outcome := mapReversed result.outcome}

def dispatch {request forwardOrder reverseBinaryOrder} (engine : Engine request forwardOrder reverseBinaryOrder)
    (orientation : Orientation) (budget : Budget) (elapsed : Nat) : Attempt × Option Telemetry :=
  match orientation,request.path with
  | .forward,_ | .auto,.empty | .auto,.membership => (engine.forward budget,none)
  | .reversed,_ => (reversedAttempt engine budget,none)
  | .auto,.binary =>
    let dispatched := autoBinary (fun direction => match direction with
      | .forward => engine.forward
      | .reversed => reversedAttempt engine) budget elapsed
    (dispatched.result,some dispatched.telemetry)

theorem dispatch_and_metadata_contract {request forwardOrder reverseBinaryOrder}
    (engine : Engine request forwardOrder reverseBinaryOrder) (orientation : Orientation)
    (budget : Budget) (elapsed : Nat) :
    Sound request.witnesses (claimFor request.path orientation forwardOrder reverseBinaryOrder)
      (dispatch engine orientation budget elapsed).1.outcome := by
  cases orientation with
  | forward => exact engine.forwardSound budget
  | reversed =>
    cases request with
    | binary language => exact engine.reversedSound budget
    | empty language => exact reverse_preserves_shortest language _ (engine.reversedSound budget)
    | membership language input =>
      exact match_witness_order language input _
        (reverse_preserves_shortest (Request.membership language input).witnesses _ (engine.reversedSound budget)) _
  | auto =>
    cases request with
    | empty | membership => exact engine.forwardSound budget
    | binary language =>
      apply auto_binary_result_sound
      intro direction limit
      cases direction with
      | forward => exact engine.forwardSound limit
      | reversed => exact engine.reversedSound limit

theorem explicit_unary_reverse_has_specific_ties (forward binaryReverse : OrderClaim) :
    claimFor .empty .reversed forward binaryReverse = .orientationSpecific := rfl

theorem unary_auto_has_no_probe {language : Language Scalar} {a b : OrderClaim}
    (engine : Engine (.empty language) a b) (budget : Budget) (elapsed : Nat) :
    (dispatch engine .auto budget elapsed).2 = none := rfl

theorem forward_probe_definitive_telemetry (engine : Direction → Budget → Attempt)
    (budget : Budget) (elapsed : Nat)
    (found : (engine .forward (probeBudget budget)).outcome.definitive = true) :
    (autoBinary engine budget elapsed).telemetry =
      ⟨some .forward,.forwardDefinitive,engine .forward (probeBudget budget),none⟩ := by
  simp [autoBinary,found]

theorem both_probe_fallback_exact (engine : Direction → Budget → Attempt) (budget : Budget) (elapsed : Nat) :
    let forward := engine .forward (probeBudget budget)
    let reverse := engine .reversed (probeBudget budget)
    forward.outcome.definitive = false → reverse.outcome.definitive = false →
    forward.elapsed < budget.ms → forward.states < budget.states →
    elapsed < budget.ms → forward.states + reverse.states < budget.states →
    let selected := select forward reverse
    let remaining : Budget := ⟨budget.states-(forward.states+reverse.states),budget.ms-elapsed⟩
    let final := engine selected.1 remaining
    let recorded := autoBinary engine budget elapsed
    0 < remaining.states ∧ 0 < remaining.ms ∧
    recorded.result.outcome = final.outcome ∧
    recorded.result.states = forward.states+reverse.states+final.states ∧
    recorded.result.transitions = forward.transitions+reverse.transitions+final.transitions ∧
    recorded.telemetry = ⟨some selected.1,selected.2,forward,some reverse⟩ := by
  intro forward reverse openForward openReverse firstTime firstStates time states
  simp [autoBinary,forward,reverse,openForward,openReverse,Nat.not_le_of_gt firstTime,
    Nat.not_le_of_gt firstStates,Nat.not_le_of_gt time,Nat.not_le_of_gt states,time,states]

open RustNfaArena (Nfa)
open RustSearchMachine (Side ProductQuery)
open RustReverseSearch (reversedNfa ReverseResult)
open RustReverseFifoDriver (Observation)
open RustSearchFound (witnessLanguage)

def reverseResultOutcome : ReverseResult → Outcome
  | .timeout => .timeout
  | .stateLimit => .stateLimit
  | .inconclusive => .unsupported
  | .found word _ => .found word

theorem automata_reverse_claim_supported (kind : ProductQuery) (left right : Nfa)
    (a : Side left) (b : Side right) (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (budget : Budget) (observations : List Observation) :
    Sound (witnessLanguage (.product kind left right) (a,b)) .originalShortlex
      (reverseResultOutcome (RustReverseFifoLayers.reverseDriver kind left right a b ar br budget.states budget.ms
        observations)) := by
  cases reported : RustReverseFifoLayers.reverseDriver kind left right a b ar br budget.states budget.ms
      observations with
  | found word tag =>
    have minimum := (RustReverseFifoLayers.reverse_driver_report_sound kind left right a b ar br
      budget.states budget.ms observations word tag reported).1
    exact ⟨⟨minimum.1,fun other member => WordOrder.length_le (minimum.2 other member)⟩,fun _ => minimum⟩
  | timeout | stateLimit | inconclusive => trivial

theorem mapped_scalar_order (first second : List Scalar) :
    RustSearchOrder.scalars first ≤ RustSearchOrder.scalars second ↔ first ≤ second := by
  simp only [← not_lt]
  apply not_congr
  change List.Lex (· < ·) (RustSearchOrder.scalars second) (RustSearchOrder.scalars first) ↔
    List.Lex (· < ·) second first
  induction second generalizing first with
  | nil =>
    cases first with
    | nil => exact ⟨(fun impossible => by cases impossible),fun impossible => by cases impossible⟩
    | cons a tail => exact ⟨fun _ => .nil,fun _ => .nil⟩
  | cons a rest ih =>
    cases first with
    | nil => exact ⟨(fun impossible => by cases impossible),fun impossible => by cases impossible⟩
    | cons b tail =>
      change List.Lex (· < ·) (a.val :: RustSearchOrder.scalars rest) (b.val :: RustSearchOrder.scalars tail) ↔
        List.Lex (· < ·) (a :: rest) (b :: tail)
      rw [List.cons_lex_cons_iff,List.cons_lex_cons_iff,ih tail,Subtype.ext_iff]
      rfl

theorem forward_scalar_minimum {language : Language Scalar} {word : List Scalar}
    (member : word ∈ language)
    (minimum : ∀ other ∈ language, RustSearchOrder.Shortlex word other) : IsMinimum language word := by
  refine ⟨member,?_⟩
  intro other accepted
  rcases minimum other accepted with short | ⟨length,ordered⟩
  · exact Or.inl (by simpa [RustSearchOrder.scalars] using short)
  · exact Or.inr ⟨by simpa [RustSearchOrder.scalars] using length,(mapped_scalar_order word other).mp ordered⟩

def forwardReportOutcome : RustSearchDriver.Stop → Outcome
  | .found word => .found word
  | .exhausted => .exhausted
  | .timeoutHead _ | .timeoutExpansion .. => .timeout
  | .stateLimit .. => .stateLimit

theorem automata_forward_claim_supported {query : RustSearchMachine.Query}
    (profile : RustSearchMachine.Profile query) (cap deadline wordLimit : Nat)
    (clock : RustSearchExpand.ObservationSupply) (positive : 0 < cap)
    (fits : cap * RustSearchResources.fanout query ≤ wordLimit)
    (report : RustSearchDriver.Report query) (ran : RustSearchDriver.run profile cap deadline clock = some report) :
    Sound (witnessLanguage query profile) .originalShortlex (forwardReportOutcome report.reason) := by
  have fanout := RustSearchResources.outgoing_bound query
  cases reason : report.reason with
  | found word =>
    obtain ⟨valid,ordered,_,_,_⟩ := RustSearchFound.run_found_minimum profile cap deadline
      (RustSearchResources.fanout query) wordLimit clock positive fits fanout report word ran reason
    exact ⟨⟨valid,fun other member => RustSearchOrder.shortlex_length (ordered other member)⟩,
      fun _ => forward_scalar_minimum valid ordered⟩
  | exhausted =>
    have empty := RustSearchExhausted.run_exhausted_no_witness profile cap deadline
      (RustSearchResources.fanout query) wordLimit clock positive fits fanout report ran reason
    intro word
    rw [empty]
    exact Set.notMem_empty _
  | timeoutHead _ | timeoutExpansion _ _ | stateLimit _ _ => trivial

namespace SourceReversal

open RustAstAdapter (Expr)
open PublicAst (concatLanguages unionLanguages)
open RustNormalization (concatLanguages_append)

mutual
  def reverseExpr : Expr → Expr
    | .empty span => .empty span
    | .literal value span => .literal value span
    | .charSet set span => .charSet set span
    | .concat parts span => .concat (reverseChildren parts).reverse span
    | .alt branches span => .alt (reverseChildren branches) span
    | .repeat body minimum maximum span => .repeat (reverseExpr body) minimum maximum span
    | .anchorStart span => .anchorEnd span
    | .anchorEnd span => .anchorStart span

  def reverseChildren : List Expr → List Expr
    | [] => []
    | expr :: rest => reverseExpr expr :: reverseChildren rest
end

theorem reversed_concat (parts : List (Language Scalar)) :
    concatLanguages (parts.map Language.reverse).reverse = (concatLanguages parts).reverse := by
  induction parts with
  | nil => simp [concatLanguages]
  | cons first rest ih =>
    simp [List.reverse_cons,concatLanguages_append,concatLanguages,ih,Language.reverse_mul]

theorem reversed_union (parts : List (Language Scalar)) :
    unionLanguages (parts.map Language.reverse) = (unionLanguages parts).reverse := by
  induction parts with
  | nil => simp [unionLanguages]
  | cons first rest ih =>
    simp [unionLanguages,ih,Language.reverse_add]

mutual
  theorem denotes_reverse : ∀ expr : Expr, (reverseExpr expr).denote = expr.denote.reverse
    | .empty _ | .anchorStart _ | .anchorEnd _ => by simp [reverseExpr,Expr.denote]
    | .literal value _ => by
      simp only [reverseExpr,Expr.denote]
      ext word
      change word = [value] ↔ word.reverse = [value]
      constructor
      · rintro rfl
        rfl
      · intro reversed
        simpa using congrArg List.reverse reversed
    | .charSet set _ => by
      simp only [reverseExpr,Expr.denote]
      ext word
      change (∃ value, set.val.any (fun interval => interval.contains value) = true ∧ word = [value]) ↔
        (∃ value, set.val.any (fun interval => interval.contains value) = true ∧ word.reverse = [value])
      constructor
      · rintro ⟨value,listed,rfl⟩
        exact ⟨value,listed,rfl⟩
      · rintro ⟨value,listed,reversed⟩
        exact ⟨value,listed,by simpa using congrArg List.reverse reversed⟩
    | .concat parts span => by
      simp only [reverseExpr,Expr.denote,List.map_reverse,denotes_reverse_children]
      exact reversed_concat _
    | .alt branches span => by
      simp only [reverseExpr,Expr.denote,denotes_reverse_children]
      exact reversed_union _
    | .repeat body minimum none span => by
      simp only [reverseExpr,Expr.denote,denotes_reverse body,Language.reverse_mul,Language.reverse_pow,
        Language.reverse_kstar]
      exact ((show Commute (KStar.kstar body.denote.reverse) body.denote.reverse from
        Language.mul_self_kstar_comm _).pow_right minimum).eq.symm
    | .repeat body minimum (some maximum) span => by
      simp only [reverseExpr,Expr.denote,denotes_reverse body,Language.reverse_mul,Language.reverse_pow,
        Language.reverse_add,Language.reverse_one]
      have same : Commute (1 + body.denote.reverse) body.denote.reverse := by
        change (1 + body.denote.reverse) * body.denote.reverse =
          body.denote.reverse * (1 + body.denote.reverse)
        simp [add_mul,mul_add]
      exact (same.pow_pow (maximum-minimum) minimum).eq.symm

  theorem denotes_reverse_children : ∀ parts : List Expr,
      (reverseChildren parts).map Expr.denote = (parts.map Expr.denote).map Language.reverse
    | [] => rfl
    | expr :: rest => by
      simp [reverseChildren,denotes_reverse expr,denotes_reverse_children rest]
end

open RustNfaArena (Nfa)
open RustSearchMachine (Side eNfa)
open RustReverseSearch (reversedNfa nfa_reversal_exact)

theorem reverse_syntax_numeric_nfa_coherent (expr : Expr) (nfa : Nfa) (forward : Side nfa)
    (backward : Side (reversedNfa nfa))
    (linked : (eNfa nfa forward).accepts = expr.denote) :
    (eNfa (reversedNfa nfa) backward).accepts = (reverseExpr expr).denote := by
  ext word
  rw [denotes_reverse]
  exact (nfa_reversal_exact nfa forward backward word).trans (by rw [linked]; rfl)

theorem reversed_match_input_exact (nfa : Nfa) (forward : Side nfa) (backward : Side (reversedNfa nfa))
    (word : List Scalar) (slots cap deadline : Nat) (clock : RustSearchExpand.ObservationSupply)
    (fits : (reversedNfa nfa).states.length ≤ slots) (report : RustNfaMatch.Report)
    (ran : RustNfaMatch.run (reversedNfa nfa) slots cap deadline clock word.reverse = some report)
    (answer : Bool) (decided : report.stop = .decided answer) :
    (answer = true ↔ word ∈ (eNfa nfa forward).accepts) ∧
      (RustNfaMatch.witness word.reverse report).map List.reverse = (if answer then some word else none) := by
  obtain ⟨_,_,_,_,_,selected⟩ := RustNfaMatch.match_input_contract backward.wellFormed fits ran
  obtain ⟨verdict,witness⟩ := selected answer decided
  have orientation := nfa_reversal_exact nfa forward backward word.reverse
  rw [List.reverse_reverse] at orientation
  refine ⟨verdict.trans orientation,?_⟩
  rw [witness]
  cases answer <;> simp

end SourceReversal

end RegexRel.RustOrientation
