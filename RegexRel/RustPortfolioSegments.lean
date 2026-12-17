module

public import RegexRel.RustPortfolioSchedule
public import RegexRel.RustShortestNfaWord
public import RegexRel.RustSeparatorPortfolio

@[expose] public section

namespace RegexRel.RustPortfolioSegments

open RustOrientation (Attempt Budget Engine Outcome OrderClaim Sound)
open RustOrientationExhaustion (binaryEngine)
open RustNfaArena (Nfa)
open RustSearchMachine (Side eNfa)
open RustReverseSearch (reversedNfa)
open RustSearchFound (witnessLanguage)
open WordOrder (IsMinimum)
open MinimumWord (ResultSpec)

def answer : Outcome → Option (Option (List Scalar))
  | .found word => some (some word)
  | .exhausted => some none
  | .timeout | .stateLimit | .unsupported => none

theorem definitive_answer_exact {language : Language Scalar} {status : Outcome}
    (verified : Sound language .originalShortlex status) {result : Option (List Scalar)}
    (reported : answer status = some result) : ResultSpec language result := by
  cases status with
  | found word =>
    have same : result = some word := (Option.some.inj reported).symm
    subst result
    exact verified.2 rfl
  | exhausted =>
    have same : result = none := (Option.some.inj reported).symm
    subst result
    change language = 0
    ext word
    exact ⟨fun member => (verified word member).elim,fun impossible => impossible.elim⟩
  | timeout | stateLimit | unsupported => cases reported

def clampCap (low high «given» : Nat) : Nat := min high (max low «given»)

def separatorBudget (cap : Budget) : Budget :=
  ⟨clampCap 1 8192 cap.states,clampCap 1 250 cap.ms⟩

def segmentForwardBudget (remaining : Budget) : Budget :=
  ⟨clampCap 1 512 ((remaining.states + 3)/4),clampCap 1 25 ((remaining.ms + 3)/4)⟩

def segmentReverseBudget (remaining : Budget) : Budget :=
  ⟨clampCap 1 2048 remaining.states,clampCap 1 100 remaining.ms⟩

theorem subquery_caps_fit (remaining : Budget) (states : 0 < remaining.states) (ms : 0 < remaining.ms) :
    let forward := segmentForwardBudget remaining
    let reverse := segmentReverseBudget remaining
    0 < forward.states ∧ forward.states ≤ remaining.states ∧ 0 < forward.ms ∧ forward.ms ≤ remaining.ms ∧
    0 < reverse.states ∧ reverse.states ≤ remaining.states ∧ 0 < reverse.ms ∧ reverse.ms ≤ remaining.ms := by
  simp [segmentForwardBudget,segmentReverseBudget,clampCap]
  omega

abbrev SegmentWork := RustPortfolioSchedule.Work

def SegmentWork.absorb (prior : SegmentWork) (attempt : Attempt) (extractionMs : Nat) : SegmentWork :=
  prior.add ⟨attempt.states,attempt.transitions,extractionMs⟩

def remaining (cap : Budget) (elapsed : Nat) (spent : SegmentWork) : Option Budget :=
  let cap := separatorBudget cap
  if elapsed < cap.ms ∧ spent.states < cap.states then
    some ⟨cap.states - spent.states,cap.ms - elapsed⟩
  else none

def segmentInclusion (identical : Bool) (cap : Budget) (firstClock secondClock : Nat)
    (prior : SegmentWork) (both : Bool → Budget → Attempt) (extraction : Bool → Budget → Nat) :
    Option (Option (List Scalar)) × SegmentWork :=
  if identical then (some none,prior)
  else
    match remaining cap firstClock prior with
    | none => (none,prior)
    | some available =>
      let budget := segmentForwardBudget available
      let result := both false budget
      let used := prior.absorb result (extraction false budget)
      match result.outcome with
      | .found word => (some (some word),used)
      | .exhausted => (some none,used)
      | .unsupported => (none,used)
      | .timeout | .stateLimit =>
        match remaining cap secondClock used with
        | none => (none,used)
        | some available =>
          let reverse := segmentReverseBudget available
          let result := both true reverse
          (answer result.outcome,used.absorb result (extraction true reverse))

theorem segment_inclusion_exact {language : Language Scalar}
    (identical : Bool) (cap : Budget) (firstClock secondClock : Nat)
    (prior : SegmentWork) (both : Bool → Budget → Attempt) (extraction : Bool → Budget → Nat)
    (equalInputs : identical = true → language = 0)
    (checked : ∀ direction budget, Sound language .originalShortlex (both direction budget).outcome)
    (result : Option (List Scalar))
    (reported : (segmentInclusion identical cap firstClock secondClock prior both extraction).1 = some result) :
    ResultSpec language result := by
  cases identical with
  | true =>
    simp [segmentInclusion] at reported
    subst result
    exact equalInputs rfl
  | false =>
    unfold segmentInclusion at reported
    simp only [Bool.false_eq_true,ite_false] at reported
    cases admitted : remaining cap firstClock prior with
    | none => simp [admitted] at reported
    | some available =>
      let budget := segmentForwardBudget available
      have sound := checked false budget
      have used : let work := prior.absorb (both false budget) (extraction false budget)
          (match (both false budget).outcome with
          | .found word => (some (some word),work)
          | .exhausted => (some none,work)
          | .unsupported => (none,work)
          | .timeout | .stateLimit =>
            match remaining cap secondClock work with
            | none => (none,work)
            | some next => (answer (both true (segmentReverseBudget next)).outcome,
                work.absorb (both true (segmentReverseBudget next)) (extraction true (segmentReverseBudget next)))).1 =
            some result := by simpa only [admitted,budget] using reported
      dsimp only at used
      cases forward : (both false budget).outcome with
      | found word =>
        apply definitive_answer_exact (status := .found word) (forward ▸ sound)
        simpa only [forward,answer] using used
      | exhausted =>
        apply definitive_answer_exact (status := .exhausted) (forward ▸ sound)
        simpa only [forward,answer] using used
      | unsupported => simp [forward] at used
      | timeout | stateLimit =>
        simp only [forward] at used
        cases next : remaining cap secondClock (prior.absorb (both false budget) (extraction false budget)) with
        | none => simp [next] at used
        | some ready =>
          exact definitive_answer_exact (checked true (segmentReverseBudget ready))
            (by simpa only [next] using used)

theorem member_query_contract (nfa : Nfa) (profile : Side nfa) (cap : Budget)
    (live : Nat → Bool) (result : Option (List Scalar))
    (reported : answer
      (match RustShortestNfaWord.searchWord nfa cap.states live with
        | .found word => .found word
        | .exhausted => .exhausted
        | .timedOut => .timeout
        | .stateLimit => .stateLimit
        | .incomplete => .unsupported) = some result) :
    ResultSpec (eNfa nfa profile).accepts result := by
  have confirmed := (RustShortestNfaWord.priority_search_minimum profile.wellFormed cap.states live).2
  cases solved : RustShortestNfaWord.searchWord nfa cap.states live with
  | found word =>
    have equal : some word = result := by simpa [solved,answer] using reported
    subst result
    rw [solved] at confirmed
    exact confirmed
  | exhausted =>
    have equal : none = result := by simpa [solved,answer] using reported
    subst result
    rw [solved] at confirmed
    exact confirmed
  | timedOut | stateLimit | incomplete => simp [solved,answer] at reported

open RustReverseFifoDriver (Observation)

theorem actual_segment_inclusion_contract (left right : Nfa) (a : Side left) (b : Side right)
    (ar : Side (reversedNfa left)) (br : Side (reversedNfa right))
    (identical : Bool) (cap : Budget) (firstClock secondClock : Nat) (prior : SegmentWork)
    (forwardClock : Budget → RustSearchExpand.ObservationSupply) (reverseClock : Budget → List Observation)
    (spent extraction : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat)
    (equalInputs : identical = true → (eNfa left a).accepts = (eNfa right b).accepts)
    (result : Option (List Scalar)) :
    let engine := binaryEngine .inclusion left right a b ar br forwardClock reverseClock spent cost
    let actual := segmentInclusion identical cap firstClock secondClock prior
      (fun backwards budget => if backwards then engine.reversed budget else engine.forward budget) extraction
    actual.1 = some result →
      ResultSpec (RustSeparatorPortfolio.difference (eNfa left a).accepts (eNfa right b).accepts) result := by
  dsimp only
  let engine := binaryEngine .inclusion left right a b ar br forwardClock reverseClock spent cost
  have languageExact : witnessLanguage (.product .inclusion left right) (a,b) =
      RustSeparatorPortfolio.difference (eNfa left a).accepts (eNfa right b).accepts := by
    ext word
    exact RustSearchFound.product_witness_language left right a b .inclusion word
  rw [← languageExact]
  apply segment_inclusion_exact
  · intro same
    rw [languageExact,equalInputs same]
    ext word
    constructor
    · intro contradiction
      exact False.elim (contradiction.2 contradiction.1)
    · intro empty
      exact False.elim (Set.notMem_empty word empty)
  · intro reverse budget
    cases reverse
    · exact engine.forwardSound budget
    · exact engine.reversedSound budget

open RustAstAdapter (Expr)
open PublicAst (concatLanguages)

structure Segment (parts : List Expr) where
  graph : Nfa
  forward : Side graph
  backward : Side (reversedNfa graph)
  language : (eNfa graph forward).accepts = concatLanguages (parts.map Expr.denote)

def minimumOutcome : RustShortestNfaWord.Stop → Outcome
  | .found word => .found word
  | .exhausted => .exhausted
  | .timedOut => .timeout
  | .stateLimit => .stateLimit
  | .incomplete => .unsupported

def compiledMember (compile : ∀ parts, Option (Segment parts))
    (allocation : List Expr → Option Budget) (live : List Expr → Nat → Bool) :
    RustSeparatorPortfolio.QueryMember :=
  fun parts => do
    let segment ← compile parts
    let budget ← allocation parts
    answer (minimumOutcome (RustShortestNfaWord.searchWord segment.graph budget.states (live parts)))

theorem compiled_member_sound (compile : ∀ parts, Option (Segment parts))
    (allocation : List Expr → Option Budget) (live : List Expr → Nat → Bool) :
    RustSeparatorPortfolio.MemberContract (compiledMember compile allocation live) := by
  intro parts result observed
  unfold compiledMember at observed
  cases compiled : compile parts with
  | none => simp [compiled] at observed
  | some segment =>
    cases allotted : allocation parts with
    | none => simp [compiled,allotted] at observed
    | some budget =>
      rw [← segment.language]
      apply member_query_contract segment.graph segment.forward budget (live parts)
      rw [compiled,allotted] at observed
      exact observed

structure InclusionRequest (left right : List Expr) where
  cap : Budget
  firstClock : Nat
  secondClock : Nat
  prior : SegmentWork
  forward : Budget → RustSearchExpand.ObservationSupply
  reverse : Budget → List Observation
  elapsed : Bool → Budget → Nat
  extraction : Bool → Budget → Nat
  cost : Bool → Budget → Nat → Nat → Nat

def compiledInclusion (compile : ∀ parts, Option (Segment parts))
    (request : ∀ left right, InclusionRequest left right) :
    RustSeparatorPortfolio.QueryInclusion :=
  fun left right =>
    if left = right then some none
    else do
      let a ← compile left
      let b ← compile right
      let args := request left right
      let engine := binaryEngine .inclusion a.graph b.graph a.forward b.forward a.backward b.backward
        args.forward args.reverse args.elapsed args.cost
      (segmentInclusion false args.cap args.firstClock args.secondClock args.prior
        (fun backwards budget => if backwards then engine.reversed budget else engine.forward budget)
        args.extraction).1

theorem compiled_inclusion_sound (compile : ∀ parts, Option (Segment parts))
    (request : ∀ left right, InclusionRequest left right) :
    RustSeparatorPortfolio.InclusionContract (compiledInclusion compile request) := by
  intro left right result ran
  by_cases identical : left = right
  · subst right
    have absent : none = result := by simpa [compiledInclusion] using ran
    subst result
    change RustSeparatorPortfolio.difference _ _ = 0
    ext word
    constructor
    · intro member
      exact (member.2 member.1).elim
    · intro impossible
      exact (Set.notMem_empty word impossible).elim
  · simp only [compiledInclusion,identical,ite_false] at ran
    cases first : compile left with
    | none => simp [first] at ran
    | some a =>
      cases second : compile right with
      | none => simp [first,second] at ran
      | some b =>
        let args := request left right
        rw [← a.language,← b.language]
        apply actual_segment_inclusion_contract a.graph b.graph a.forward b.forward a.backward b.backward
          false args.cap args.firstClock args.secondClock args.prior args.forward args.reverse args.elapsed
          args.extraction args.cost (by intro impossible; cases impossible)
        rw [first,second] at ran
        exact ran

theorem separator_inclusion_contract (compile : ∀ parts, Option (Segment parts))
    (allocation : List Expr → Option Budget) (live : List Expr → Nat → Bool)
    (request : ∀ left right, InclusionRequest left right) (left right : Expr) (result : Option (List Scalar))
    (reported : RustSeparatorPortfolio.tryInclusion (compiledMember compile allocation live)
      (compiledInclusion compile request) left right = some result) :
    ResultSpec (RustSeparatorPortfolio.difference left.denote right.denote) result :=
  RustSeparatorPortfolio.try_inclusion_minimum _ _ (compiled_member_sound _ _ _)
    (compiled_inclusion_sound _ _) left right result reported

theorem separator_equivalence_contract (compile : ∀ parts, Option (Segment parts))
    (allocation : List Expr → Option Budget) (live : List Expr → Nat → Bool)
    (request : ∀ left right, InclusionRequest left right) (left right : Expr)
    (result : Option (List Scalar × RustSeparatorPortfolio.Side))
    (reported : RustSeparatorPortfolio.tryEquivalence (compiledMember compile allocation live)
      (compiledInclusion compile request) left right = some result) :
    RustSeparatorPortfolio.TaggedSpec (RustSeparatorPortfolio.difference left.denote right.denote)
      (RustSeparatorPortfolio.difference right.denote left.denote) result :=
  RustSeparatorPortfolio.try_equivalence_minimum _ _ (compiled_member_sound _ _ _)
    (compiled_inclusion_sound _ _) left right result reported

end RegexRel.RustPortfolioSegments
