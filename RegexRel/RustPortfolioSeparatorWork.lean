module

public import RegexRel.RustPortfolioMemberWork

@[expose] public section

namespace RegexRel.RustPortfolioSeparatorWork

open RustOrientation (Budget)
open RustPortfolioSchedule (Work)
open RustPortfolioSegments (Segment answer remaining)
open RustPortfolioMemberWork (memberReport)
open RustAstAdapter (Expr Span)
open RustReverseFifoDriver (Observation)

structure Runner where
  work : Work
  callSite : Nat

/-- Failure returns the ledger reached at the failed call. The outer portfolio
uses this ledger to compute its remaining global budget. -/
abbrev Operation (α : Type) := Runner → Option α × Runner

def Operation.bind (first : Operation α) (thenDo : α → Operation β) : Operation β :=
  fun start =>
    match first start with
    | (none,after) => (none,after)
    | (some output,after) => thenDo output after

def Operation.pure (value : α) : Operation α := fun state => (some value,state)

def Runner.charge (state : Runner) (work : Work) : Runner :=
  ⟨state.work.add work,state.callSite+1⟩

structure Observations where
  elapsed : Nat → Nat
  elapsedAfterForward : Nat → Nat
  memberLive : Nat → Nat → Bool
  forwardClock : Nat → Budget → RustSearchExpand.ObservationSupply
  reverseClock : Nat → Budget → List Observation
  attemptElapsed : Nat → Bool → Budget → Nat
  extraction : Nat → Bool → Budget → Nat
  score : Nat → Bool → Budget → Nat → Nat → Nat

def shortestMember (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (parts : List Expr) :
    Operation (Option (List Scalar)) :=
  fun state =>
    match remaining cap (observations.elapsed state.callSite) state.work,compile parts with
    | some budget,some segment =>
      let report := memberReport segment.graph budget (observations.memberLive state.callSite)
      (answer (RustPortfolioSegments.minimumOutcome report.status),state.charge report.work)
    | _,_ => (none,state)

structure SegmentSite where
  parts : List Expr
  emptySpan : Span

def SegmentSite.syntax (site : SegmentSite) : Expr :=
  match site.parts with
  | [] => .empty site.emptySpan
  | [only] => only
  | first :: second :: rest =>
    let last := (second :: rest).getLast (by simp)
    .concat (first :: second :: rest)
      ⟨min first.span.start last.span.start,max first.span.stop last.span.stop⟩

def beforeSite (split : RustSeparatorPortfolio.Split) : SegmentSite :=
  ⟨split.before,⟨split.atom.span.start,split.atom.span.start⟩⟩

def afterSite (split : RustSeparatorPortfolio.Split) : SegmentSite :=
  ⟨split.after,⟨split.atom.span.stop,split.atom.span.stop⟩⟩

theorem segment_syntax_language (site : SegmentSite) :
    site.syntax.denote = PublicAst.concatLanguages (site.parts.map Expr.denote) := by
  obtain ⟨parts,emptySpan⟩ := site
  cases parts with
  | nil => simp [SegmentSite.syntax,Expr.denote,PublicAst.concatLanguages]
  | cons first more =>
    cases more with
    | nil => simp [SegmentSite.syntax,PublicAst.concatLanguages]
    | cons second rest => simp [SegmentSite.syntax,Expr.denote]

def includeSegment (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (left right : SegmentSite) :
    Operation (Option (List Scalar)) :=
  fun state =>
    if left.syntax = right.syntax then (some none,state)
    else
      match compile left.parts,compile right.parts with
      | some a,some b =>
        let slot := state.callSite
        let engine := RustOrientationExhaustion.binaryEngine .inclusion a.graph b.graph
          a.forward b.forward a.backward b.backward (observations.forwardClock slot)
          (observations.reverseClock slot) (observations.attemptElapsed slot) (observations.score slot)
        let (result,used) := RustPortfolioSegments.segmentInclusion false cap
          (observations.elapsed slot) (observations.elapsedAfterForward slot) state.work
          (fun reversed budget => if reversed then engine.reversed budget else engine.forward budget)
          (observations.extraction slot)
        (result,⟨used,slot+1⟩)
      | _,_ => (none,state)

theorem exhausted_member_budget_preserves_work (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (parts : List Expr) (before : Runner)
    (spent : remaining cap (observations.elapsed before.callSite) before.work = none) :
    shortestMember cap observations compile parts before = (none,before) := by
  simp [shortestMember,spent]

theorem member_query_charges_actual_report (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (parts : List Expr) (before : Runner)
    (segment : Segment parts) (budget : Budget)
    (admitted : remaining cap (observations.elapsed before.callSite) before.work = some budget)
    (compiled : compile parts = some segment) :
    (shortestMember cap observations compile parts before).2.work =
      before.work.add (memberReport segment.graph budget (observations.memberLive before.callSite)).work := by
  simp [shortestMember,admitted,compiled,Runner.charge]

theorem refused_operation_keeps_used_work (first : Operation α)
    (next : α → Operation β) (before after : Runner)
    (denied : first before = (none,after)) :
    first.bind next before = (none,after) := by
  simp [Operation.bind,denied]

open RustSeparatorPortfolio (CommonSplit assembledInclusion chooseDirection joinMin)

def runInclusion (member : List Expr → Operation (Option (List Scalar)))
    (checkInclusion : SegmentSite → SegmentSite → Operation (Option (List Scalar))) (split : CommonSplit) :
    Operation (Option (List Scalar)) :=
  (member split.left.before).bind fun prefixMinimum =>
  (member split.left.after).bind fun suffixMinimum =>
  match prefixMinimum,suffixMinimum with
  | some a,some b =>
    (checkInclusion (beforeSite split.left) (beforeSite split.right)).bind fun prefixBad =>
    (checkInclusion (afterSite split.left) (afterSite split.right)).bind fun suffixBad =>
    .pure (assembledInclusion split.delimiter (some a) (some b) prefixBad suffixBad)
  | _,_ => .pure none

def runEquivalence (member : List Expr → Operation (Option (List Scalar)))
    (checkInclusion : SegmentSite → SegmentSite → Operation (Option (List Scalar))) (split : CommonSplit) :
    Operation (Option (List Scalar × RustSeparatorPortfolio.Side)) :=
  (member split.left.before).bind fun a =>
  (member split.left.after).bind fun b =>
  (member split.right.before).bind fun c =>
  (member split.right.after).bind fun d =>
  let l := joinMin split.delimiter a b
  let r := joinMin split.delimiter c d
  match l,r with
  | some _,some _ =>
    (checkInclusion (beforeSite split.left) (beforeSite split.right)).bind fun ab =>
    (checkInclusion (afterSite split.left) (afterSite split.right)).bind fun de =>
    (checkInclusion (beforeSite split.right) (beforeSite split.left)).bind fun ba =>
    (checkInclusion (afterSite split.right) (afterSite split.left)).bind fun ed =>
    .pure (chooseDirection (assembledInclusion split.delimiter a b ab de)
      (assembledInclusion split.delimiter c d ba ed))
  | _,_ => .pure (chooseDirection l r)

theorem inclusion_second_member_failure_keeps_ledger
    (member : List Expr → Operation (Option (List Scalar)))
    (checkInclusion : SegmentSite → SegmentSite → Operation (Option (List Scalar)))
    (split : CommonSplit) (before middle after : Runner) (minimum : Option (List Scalar))
    (first : member split.left.before before = (some minimum,middle))
    (second : member split.left.after middle = (none,after)) :
    runInclusion member checkInclusion split before = (none,after) := by
  simp [runInclusion,Operation.bind,first,second]

open MinimumWord (ResultSpec)
open PublicAst (concatLanguages)
open RustSeparatorPortfolio (difference beforeLanguage afterLanguage)

theorem member_operation_sound (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (parts : List Expr)
    (before : Runner) (result : Option (List Scalar))
    (reported : (shortestMember cap observations compile parts before).1 = some result) :
    ResultSpec (concatLanguages (parts.map Expr.denote)) result := by
  cases allot : remaining cap (observations.elapsed before.callSite) before.work with
  | none => simp [shortestMember,allot] at reported
  | some budget =>
    cases made : compile parts with
    | none => simp [shortestMember,allot,made] at reported
    | some segment =>
      rw [← segment.language]
      apply RustPortfolioMemberWork.member_report_minimum segment.graph segment.forward budget
        (observations.memberLive before.callSite)
      simpa [shortestMember,allot,made] using reported

theorem inclusion_operation_sound (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (left right : SegmentSite)
    (before : Runner) (result : Option (List Scalar))
    (reported : (includeSegment cap observations compile left right before).1 = some result) :
    ResultSpec (difference (concatLanguages (left.parts.map Expr.denote))
      (concatLanguages (right.parts.map Expr.denote))) result := by
  by_cases same : left.syntax = right.syntax
  · simp [includeSegment,same] at reported
    subst result
    have languages := congrArg Expr.denote same
    rw [segment_syntax_language,segment_syntax_language] at languages
    change difference _ _ = 0
    rw [languages]
    ext word
    constructor
    · intro impossible
      exact False.elim (impossible.2 impossible.1)
    · intro empty
      exact False.elim (Set.notMem_empty word empty)
  · cases first : compile left.parts with
    | none => simp [includeSegment,same,first] at reported
    | some a =>
      cases second : compile right.parts with
      | none => simp [includeSegment,same,first,second] at reported
      | some b =>
        rw [← a.language,← b.language]
        let slot := before.callSite
        apply RustPortfolioSegments.actual_segment_inclusion_contract a.graph b.graph
          a.forward b.forward a.backward b.backward false cap (observations.elapsed slot)
          (observations.elapsedAfterForward slot) before.work (observations.forwardClock slot)
          (observations.reverseClock slot) (observations.attemptElapsed slot)
          (observations.extraction slot) (observations.score slot) (by intro impossible; cases impossible)
        simpa [includeSegment,same,first,second,slot] using reported

def Operation.Valid (operation : Operation α) (claim : α → Prop) : Prop :=
  ∀ state output, (operation state).1 = some output → claim output

theorem Operation.bind_valid (first : Operation α) (next : α → Operation β)
    (firstClaim : α → Prop) (goalClaim : β → Prop)
    (given : first.Valid firstClaim) (later : ∀ value, firstClaim value → (next value).Valid goalClaim) :
    (first.bind next).Valid goalClaim := by
  intro state output accepted
  cases arrived : first state with
  | mk result after =>
    cases result with
    | none => simp [Operation.bind,arrived] at accepted
    | some value =>
      have admitted := given state value (congrArg Prod.fst arrived)
      exact later value admitted after output (by simpa [Operation.bind,arrived] using accepted)

theorem Operation.pure_valid {claim : α → Prop} (value : α) (holds : claim value) :
    (Operation.pure value).Valid claim := by
  intro state output observed
  have equal := Option.some.inj observed
  exact equal ▸ holds

theorem inclusion_ledger_result_sound (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (left right : Expr) (split : CommonSplit)
    (selected : RustSeparatorPortfolio.commonUniqueSeparator left right = some split) :
    (runInclusion (shortestMember cap observations compile)
      (includeSegment cap observations compile) split).Valid (ResultSpec (difference left.denote right.denote)) := by
  obtain ⟨_,_,leftLanguage,rightLanguage,leftAbsent,_,rightAbsent,_⟩ :=
    RustSeparatorPortfolio.split_and_witness_contract left right split selected
  rw [leftLanguage,rightLanguage]
  unfold runInclusion
  apply Operation.bind_valid (firstClaim := ResultSpec (beforeLanguage split.left))
  · exact member_operation_sound cap observations compile split.left.before
  intro a minA
  apply Operation.bind_valid (firstClaim := ResultSpec (afterLanguage split.left))
  · exact member_operation_sound cap observations compile split.left.after
  intro b minB
  let P := Separator.language split.delimiter (beforeLanguage split.left) (afterLanguage split.left)
  let Q := Separator.language split.delimiter (beforeLanguage split.right) (afterLanguage split.right)
  have productLeft : ResultSpec P (joinMin split.delimiter a b) :=
    RustSeparatorPortfolio.join_min_spec split.delimiter minA minB
  cases a with
  | none =>
    have empty : P = 0 := productLeft
    change (Operation.pure none).Valid (ResultSpec (difference P Q))
    rw [empty,RustSeparatorPortfolio.diff_empty_left]
    exact Operation.pure_valid _ rfl
  | some first =>
    cases b with
    | none =>
      have empty : P = 0 := productLeft
      change (Operation.pure none).Valid (ResultSpec (difference P Q))
      rw [empty,RustSeparatorPortfolio.diff_empty_left]
      exact Operation.pure_valid _ rfl
    | some second =>
      apply Operation.bind_valid (firstClaim := ResultSpec (difference
        (beforeLanguage split.left) (beforeLanguage split.right)))
      · exact inclusion_operation_sound cap observations compile (beforeSite split.left) (beforeSite split.right)
      intro prefixBad prefixProof
      apply Operation.bind_valid (firstClaim := ResultSpec (difference
        (afterLanguage split.left) (afterLanguage split.right)))
      · exact inclusion_operation_sound cap observations compile (afterSite split.left) (afterSite split.right)
      intro suffixBad suffixProof
      exact Operation.pure_valid _ (RustSeparatorPortfolio.inclusion_minimum split.delimiter
        leftAbsent rightAbsent minA minB prefixProof suffixProof)

theorem equivalence_ledger_result_sound (cap : Budget) (observations : Observations)
    (compile : ∀ parts, Option (Segment parts)) (left right : Expr) (split : CommonSplit)
    (selected : RustSeparatorPortfolio.commonUniqueSeparator left right = some split) :
    (runEquivalence (shortestMember cap observations compile)
      (includeSegment cap observations compile) split).Valid
      (RustSeparatorPortfolio.TaggedSpec (difference left.denote right.denote)
        (difference right.denote left.denote)) := by
  obtain ⟨_,_,leftLanguage,rightLanguage,leftAbsent,_,rightAbsent,_⟩ :=
    RustSeparatorPortfolio.split_and_witness_contract left right split selected
  rw [leftLanguage,rightLanguage]
  unfold runEquivalence
  apply Operation.bind_valid (firstClaim := ResultSpec (beforeLanguage split.left))
  · exact member_operation_sound cap observations compile split.left.before
  intro a minA
  apply Operation.bind_valid (firstClaim := ResultSpec (afterLanguage split.left))
  · exact member_operation_sound cap observations compile split.left.after
  intro b minB
  apply Operation.bind_valid (firstClaim := ResultSpec (beforeLanguage split.right))
  · exact member_operation_sound cap observations compile split.right.before
  intro c minC
  apply Operation.bind_valid (firstClaim := ResultSpec (afterLanguage split.right))
  · exact member_operation_sound cap observations compile split.right.after
  intro d minD
  let P := Separator.language split.delimiter (beforeLanguage split.left) (afterLanguage split.left)
  let Q := Separator.language split.delimiter (beforeLanguage split.right) (afterLanguage split.right)
  have productLeft : ResultSpec P (joinMin split.delimiter a b) :=
    RustSeparatorPortfolio.join_min_spec split.delimiter minA minB
  have productRight : ResultSpec Q (joinMin split.delimiter c d) :=
    RustSeparatorPortfolio.join_min_spec split.delimiter minC minD
  change (match joinMin split.delimiter a b,joinMin split.delimiter c d with
    | some _,some _ =>
      (includeSegment cap observations compile (beforeSite split.left) (beforeSite split.right)).bind fun ab =>
      (includeSegment cap observations compile (afterSite split.left) (afterSite split.right)).bind fun de =>
      (includeSegment cap observations compile (beforeSite split.right) (beforeSite split.left)).bind fun ba =>
      (includeSegment cap observations compile (afterSite split.right) (afterSite split.left)).bind fun ed =>
      .pure (chooseDirection (assembledInclusion split.delimiter a b ab de)
        (assembledInclusion split.delimiter c d ba ed))
    | _,_ => .pure (chooseDirection (joinMin split.delimiter a b) (joinMin split.delimiter c d))).Valid
      (RustSeparatorPortfolio.TaggedSpec (difference P Q) (difference Q P))
  cases hasLeft : joinMin split.delimiter a b with
  | none =>
    have empty : P = 0 := by simpa only [hasLeft,ResultSpec] using productLeft
    simp only [empty,RustSeparatorPortfolio.diff_empty_left,RustSeparatorPortfolio.diff_empty_right]
    exact Operation.pure_valid _ (RustSeparatorPortfolio.tagged_minimum rfl productRight)
  | some first =>
    cases hasRight : joinMin split.delimiter c d with
    | none =>
      have empty : Q = 0 := by simpa only [hasRight,ResultSpec] using productRight
      simp only [empty,RustSeparatorPortfolio.diff_empty_left,RustSeparatorPortfolio.diff_empty_right]
      exact Operation.pure_valid _ (RustSeparatorPortfolio.tagged_minimum
        (by simpa only [hasLeft] using productLeft) rfl)
    | some second =>
      apply Operation.bind_valid (firstClaim := ResultSpec (difference
        (beforeLanguage split.left) (beforeLanguage split.right)))
      · exact inclusion_operation_sound cap observations compile (beforeSite split.left) (beforeSite split.right)
      intro ab leftPrefix
      apply Operation.bind_valid (firstClaim := ResultSpec (difference
        (afterLanguage split.left) (afterLanguage split.right)))
      · exact inclusion_operation_sound cap observations compile (afterSite split.left) (afterSite split.right)
      intro de leftSuffix
      apply Operation.bind_valid (firstClaim := ResultSpec (difference
        (beforeLanguage split.right) (beforeLanguage split.left)))
      · exact inclusion_operation_sound cap observations compile (beforeSite split.right) (beforeSite split.left)
      intro ba rightPrefix
      apply Operation.bind_valid (firstClaim := ResultSpec (difference
        (afterLanguage split.right) (afterLanguage split.left)))
      · exact inclusion_operation_sound cap observations compile (afterSite split.right) (afterSite split.left)
      intro ed rightSuffix
      exact Operation.pure_valid _ (RustSeparatorPortfolio.equivalence_minimum split.delimiter
        leftAbsent rightAbsent minA minB minC minD leftPrefix leftSuffix rightPrefix rightSuffix)

theorem empty_segments_keep_separator_positions :
    (SegmentSite.mk [] ⟨2,2⟩).syntax ≠ (SegmentSite.mk [] ⟨9,9⟩).syntax := by
  decide +kernel

end RegexRel.RustPortfolioSeparatorWork
