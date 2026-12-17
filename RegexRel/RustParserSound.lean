module

public import RegexRel.RustParserAnchors
public import RegexRel.RustSearchResourceEnvelope

@[expose] public section

namespace RegexRel.RustParserSound

open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed Sequence)
open RustNfaCompile (SourceAdmissible plan plans)
open RegexSourceLanguage (Policy)

def Upper (limit : Nat) (ranges : List Interval) : Prop :=
  ∀ interval ∈ ranges, interval.hi ≤ limit

private theorem push_upper (maximum limit : Nat) (prior : List Interval) (i : Interval)
    (all : Upper limit prior) (fits : i.hi ≤ limit) :
    Upper limit (RustCharsetNormalize.pushMerged maximum prior i) := by
  cases prior with
  | nil => simpa [Upper, RustCharsetNormalize.pushMerged] using fits
  | cons last seen =>
    simp only [RustCharsetNormalize.pushMerged]
    split
    · intro interval member
      rcases List.mem_cons.mp member with rfl | old
      · exact max_le (all last (by simp)) fits
      · exact all interval (List.mem_cons_of_mem _ old)
    · intro interval member
      rcases List.mem_cons.mp member with rfl | old
      · exact fits
      · exact all interval old

private theorem fold_upper (maximum limit : Nat) (items prior : List Interval)
    (source : Upper limit items) (target : Upper limit prior) :
    Upper limit (items.foldl (RustCharsetNormalize.pushMerged maximum) prior) := by
  induction items generalizing prior with
  | nil => exact target
  | cons first rest ih =>
    exact ih _ (fun i member => source i (List.mem_cons_of_mem _ member))
      (push_upper maximum limit prior first target (source first (by simp)))

private theorem union_upper (limit : Nat) (left right : List Interval)
    (leftRoom : Upper limit left) (rightRoom : Upper limit right) :
    Upper limit (RustCharsetUnion.union RustCharsetPrimitives.u32Max left right) := by
  have selects : Upper limit (RustCharsetUnion.selected left right) := by
    intro interval member
    exact (List.mem_append.mp ((RustCharsetUnion.selected_perm left right).mem_iff.mp member)).elim
      (leftRoom interval) (rightRoom interval)
  intro interval member
  exact fold_upper RustCharsetPrimitives.u32Max limit _ [] selects (by simp [Upper])
    interval (List.mem_reverse.mp member)

private theorem inter_upper (limit : Nat) (left right : List Interval) (fits : Upper limit right) :
    Upper limit (RustCharsetIntersection.intersect left right) :=
  match left, right with
  | [], _ => by simp [RustCharsetIntersection.intersect, Upper]
  | _ :: _, [] => by simp [RustCharsetIntersection.intersect, Upper]
  | a :: as, b :: bs => by
    have append (tail : List Interval) (inside : Upper limit tail) :
        Upper limit (RustCharsetIntersection.emit a b tail) := by
      unfold RustCharsetIntersection.emit
      split
      · intro interval member
        rcases List.mem_cons.mp member with rfl | other
        · exact (Nat.min_le_right _ _).trans (fits b (by simp))
        · exact inside interval other
      · exact inside
    rw [RustCharsetIntersection.intersect]
    split
    · exact append _ (inter_upper limit as (b :: bs) fits)
    · exact append _ (inter_upper limit (a :: as) bs (fun i h => fits i (List.mem_cons_of_mem _ h)))
termination_by left.length + right.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

private theorem scan_upper (maximum ending cursor : Nat) (remove : List Interval) :
    Upper ending (RustCharsetSubtract.scan maximum ending cursor remove) := by
  induction remove generalizing cursor with
  | nil =>
    simp only [RustCharsetSubtract.scan, RustCharsetSubtract.remainder]
    split <;> simp [Upper]
  | cons removed rest ih =>
    rw [RustCharsetSubtract.scan]
    split
    · exact ih cursor
    next overlaps =>
      let next := max cursor (RustCharsetNormalize.saturatingSuccessor maximum removed.hi)
      let later := if ending < next then [] else RustCharsetSubtract.scan maximum ending next rest
      have tail : Upper ending later := by
        dsimp only [later]
        split
        · simp [Upper]
        · exact ih next
      change Upper ending (if cursor < removed.lo then ⟨cursor, removed.lo - 1⟩ :: later else later)
      split
      · intro interval member
        rcases List.mem_cons.mp member with rfl | other
        · change removed.lo - 1 ≤ ending
          omega
        · exact tail interval other
      · exact tail

private theorem complement_upper (mode : Alphabet) (ranges : List Interval) :
    Upper 0x10FFFF (RustCharsetAlphabet.complement mode ranges) := by
  intro interval member
  obtain ⟨arena, used, part⟩ := List.mem_flatMap.mp member
  have upper : arena.hi ≤ 0x10FFFF := by
    cases mode <;> simp [RustCharsetPrimitives.alphabetIntervals] at used
    · simp [used]
    · rcases used with same | same <;> simp [same]
  exact (scan_upper RustCharsetPrimitives.u32Max arena.hi arena.lo ranges interval part).trans upper

private theorem alphabet_upper (mode : Alphabet) :
    Upper 0x10FFFF (RustCharsetPrimitives.alphabetIntervals mode) := by
  cases mode <;> simp [Upper, RustCharsetPrimitives.alphabetIntervals]

theorem class_upper (mode : Alphabet) (set : CharClass) :
    Upper 0x10FFFF (RustCharsetAlphabet.encodeClass mode set) := by
  induction set with
  | interval interval =>
    rw [RustCharsetAlphabet.encodeClass]
    split
    · exact inter_upper _ _ _ (alphabet_upper mode)
    · simp [Upper]
  | union a b left right => exact union_upper _ _ _ left right
  | inter a b left right => exact inter_upper _ _ _ right
  | complement a ih => exact complement_upper mode _
  | universal => exact alphabet_upper mode

private theorem label_ok (set : RustAstAdapter.CheckedSet) (valid : Upper 0x10FFFF set.val) :
    RustNfaArena.labelAdmitted set = true := by
  simp only [RustNfaArena.labelAdmitted, List.all_eq_true, decide_eq_true_eq]
  exact valid

theorem parsed_class_label_admitted (policy : Policy) (input : String) (cursor : Nat) (result : Parsed)
    (ok : RustParserRecursive.classNode policy input cursor = .ok result) (limit : Nat) :
    SourceAdmissible limit result.expr := by
  unfold RustParserRecursive.classNode at ok
  split at ok
  · contradiction
  next ranges stop actual =>
    obtain rfl := (Except.ok.inj ok).symm
    have bound : Upper 0x10FFFF ranges := by
      unfold RustParserClass.parseClass at actual
      cases walk : RustParserClass.walk policy input cursor (input.toList.length + 1) false
          (cursor + if RustParserClass.startsNegated input cursor then 2 else 1) with
      | error reason => simp [walk, bind, Except.bind] at actual
      | ok read =>
        simp only [walk, bind, pure, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at actual
        obtain ⟨rfl, _⟩ := actual
        unfold RustParserClass.finish
        split
        · exact complement_upper _ _
        · exact inter_upper _ _ _ (alphabet_upper _)
    simpa [SourceAdmissible, plan] using label_ok _ bound

theorem parsed_escape_label_admitted (policy : Policy) (input : String) (cursor : Nat) (result : Parsed)
    (ok : RustParserRecursive.escapeNode policy input cursor = .ok result) (limit : Nat) :
    SourceAdmissible limit result.expr := by
  unfold RustParserRecursive.escapeNode at ok
  split at ok
  · contradiction
  · obtain rfl := (Except.ok.inj ok).symm
    simp [SourceAdmissible, plan]
  next set span stop parsed =>
    obtain rfl := (Except.ok.inj ok).symm
    simpa [SourceAdmissible, plan] using label_ok _ (class_upper policy.alphabet set)

private theorem dot_admitted (policy : Policy) (span : Span) (limit : Nat) :
    SourceAdmissible limit (RustParserRecursive.dotNode policy span) := by
  have bound : Upper 0x10FFFF (RustCharsetAlphabet.dotIntervals policy.alphabet policy.dotMatchesNewline) := by
    unfold RustCharsetAlphabet.dotIntervals
    split
    · exact alphabet_upper _
    · exact complement_upper _ _
  simpa [RustParserRecursive.dotNode, SourceAdmissible, plan] using label_ok _ bound

theorem leaf_admitted (policy : Policy) (input : String) (cursor limit : Nat) (ch : Char) (result : Parsed)
    (ran : RustParserRecursive.leafNode policy input cursor ch = .ok result) :
    SourceAdmissible limit result.expr := by
  unfold RustParserRecursive.leafNode at ran
  split at ran
  · exact parsed_class_label_admitted _ _ _ _ ran limit
  · obtain rfl := (Except.ok.inj ran).symm
    exact dot_admitted _ _ _
  · exact parsed_escape_label_admitted _ _ _ _ ran limit
  · obtain rfl := (Except.ok.inj ran).symm
    simp [SourceAdmissible, plan]
  · obtain rfl := (Except.ok.inj ran).symm
    simp [SourceAdmissible, plan]
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at ran
    · obtain rfl := (Except.ok.inj ran).symm
      simp [SourceAdmissible, plan]
    · contradiction

private theorem with_span_admitted (limit : Nat) (root : Expr) (span : Span)
    (ok : SourceAdmissible limit root) : SourceAdmissible limit (root.withSpan span) := by
  cases root with
  | concat parts original =>
    cases parts with
    | nil => simp [Expr.withSpan, SourceAdmissible, plan]
    | cons first rest => simpa [Expr.withSpan, SourceAdmissible, plan] using ok
  | «repeat» body lo hi original =>
    cases hi <;> (simp [Expr.withSpan, SourceAdmissible, plan] at ok ⊢; exact ok)
  | _ => simp [Expr.withSpan, SourceAdmissible, plan] at ok ⊢ <;> assumption

private theorem plans_admitted (limit : Nat) (items : List Expr)
    (accepted : ∀ item ∈ items, SourceAdmissible limit item) : (plans limit items).admitted = true := by
  induction items with
  | nil => simp [plans]
  | cons first rest ih =>
    simp only [plans, Bool.and_eq_true]
    exact ⟨accepted first (by simp), ih (fun item mem => accepted item (List.mem_cons_of_mem _ mem))⟩

private theorem concat_admitted (input : String) (start stop limit : Nat) (items : List Expr)
    (accepted : ∀ item ∈ items, SourceAdmissible limit item) :
    SourceAdmissible limit (RustParserRecursive.concatNode input start stop items) := by
  cases items with
  | nil => simp [RustParserRecursive.concatNode, SourceAdmissible, plan]
  | cons first later =>
    cases later with
    | nil => exact accepted first (by simp)
    | cons second rest =>
      simpa only [RustParserRecursive.concatNode, SourceAdmissible, plan] using
        plans_admitted limit (first :: second :: rest) accepted

private theorem alt_admitted (input : String) (start stop limit : Nat) (first : Expr) (rest : List Expr)
    (accepted : ∀ item ∈ first :: rest, SourceAdmissible limit item) :
    SourceAdmissible limit (RustParserRecursive.altNode input start stop first rest) := by
  cases rest with
  | nil => exact accepted first (by simp)
  | cons second rest =>
    simpa only [RustParserRecursive.altNode, SourceAdmissible, plan] using
      plans_admitted limit (first :: second :: rest) accepted

private theorem repetition_admitted (policy : Policy) (input : String) (body : Expr) (cursor limit : Nat)
    (root : SourceAdmissible limit body) (positive : 1 ≤ limit) (fits : policy.maxRepeat ≤ limit)
    (out : Expr) (next : Nat) (repeated : RustParserRepeat.parseRepeat policy input body cursor = .ok (out, next)) :
    SourceAdmissible limit out := by
  rcases RustParserRepeat.parse_repeat_contract policy input body cursor out next repeated with
    ⟨_, rfl, _⟩ | ⟨bounds, quant, _, rfl, _, ordered, _, _⟩
  · exact root
  · obtain ⟨lower, upper⟩ :=
      RustParserRepeat.quantifier_word_bounds policy input cursor limit bounds positive fits quant
    cases hi : bounds.hi with
    | none => simpa [RustParserRepeat.repeated, SourceAdmissible, plan, hi] using And.intro root lower
    | some hiVal =>
      have requirements := And.intro root (And.intro (ordered hiVal hi) (upper hiVal hi))
      simpa [RustParserRepeat.repeated, SourceAdmissible, plan, hi] using requirements

theorem phases_admitted (policy : Policy) (input : String) (fuel limit : Nat)
    (positive : 1 ≤ limit) (fits : policy.maxRepeat ≤ limit) :
    (∀ cursor result, RustParserRecursive.atom policy input fuel cursor = .ok result →
      SourceAdmissible limit result.expr) ∧
    (∀ cursor result, RustParserRecursive.concatenating policy input fuel cursor = .ok result →
      ∀ sub ∈ result.expressions, SourceAdmissible limit sub) ∧
    (∀ cursor result, RustParserRecursive.alternatives policy input fuel cursor = .ok result →
      ∀ sub ∈ result.expressions, SourceAdmissible limit sub) ∧
    (∀ cursor result, RustParserRecursive.alternating policy input fuel cursor = .ok result →
      SourceAdmissible limit result.expr) := by
  induction fuel with
  | zero => simp [RustParserRecursive.atom, RustParserRecursive.concatenating,
      RustParserRecursive.alternatives, RustParserRecursive.alternating]
  | succ fuel ih =>
    obtain ⟨atoms, concats, tails, all⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cursor result ran
      rw [RustParserRecursive.atom] at ran
      split at ran
      · contradiction
      · split at ran
        · contradiction
        · cases plain : RustParserRecursive.alternating policy input fuel (cursor + 1) with
          | error reason => simp [plain, bind, Except.bind] at ran
          | ok inner =>
            simp only [plain, bind, Except.bind] at ran
            split at ran
            · simp [pure, Except.pure] at ran
              subst result
              exact with_span_admitted limit inner.expr _ (all (cursor + 1) inner plain)
            · contradiction
      · exact leaf_admitted policy input cursor limit _ _ ran
    · intro cursor result ran sub member
      rw [RustParserRecursive.concatenating] at ran
      split at ran
      · obtain rfl := (Except.ok.inj ran).symm
        simp at member
      · cases first : RustParserRecursive.atom policy input fuel cursor with
        | error reason => simp [first, bind, Except.bind] at ran
        | ok item =>
          simp only [first, bind, Except.bind] at ran
          cases pattern : RustParserRepeat.parseRepeat policy input item.expr item.next with
          | error reason => simp [pattern] at ran
          | ok pair =>
            obtain ⟨body, next⟩ := pair
            simp only [pattern] at ran
            cases later : RustParserRecursive.concatenating policy input fuel next with
            | error reason => simp [later] at ran
            | ok rest =>
              simp [later, pure, Except.pure] at ran
              subst result
              rcases List.mem_cons.mp member with rfl | remaining
              · exact repetition_admitted policy input item.expr item.next limit
                  (atoms cursor item first) positive fits _ _ pattern
              · exact concats next rest later sub remaining
    · intro cursor result ran sub member
      rw [RustParserRecursive.alternatives] at ran
      split at ran
      · cases first : RustParserRecursive.concatenating policy input fuel (cursor + 1) with
        | error reason => simp [first, bind, Except.bind] at ran
        | ok branch =>
          simp only [first, bind, Except.bind] at ran
          cases later : RustParserRecursive.alternatives policy input fuel branch.next with
          | error reason => simp [later] at ran
          | ok rest =>
            simp [later, pure, Except.pure] at ran
            subst result
            rcases List.mem_cons.mp member with rfl | remaining
            · exact concat_admitted input (cursor + 1) branch.next limit branch.expressions
                (concats _ _ first)
            · exact tails branch.next rest later sub remaining
      · obtain rfl := (Except.ok.inj ran).symm
        simp at member
    · intro cursor result ran
      rw [RustParserRecursive.alternating] at ran
      cases first : RustParserRecursive.concatenating policy input fuel cursor with
      | error reason => simp [first, bind, Except.bind] at ran
      | ok branch =>
        simp only [first, bind, Except.bind] at ran
        cases later : RustParserRecursive.alternatives policy input fuel branch.next with
        | error reason => simp [later] at ran
        | ok rest =>
          simp [later, pure, Except.pure] at ran
          subst result
          apply alt_admitted
          intro part member
          rcases List.mem_cons.mp member with rfl | remaining
          · exact concat_admitted input cursor branch.next limit branch.expressions (concats _ _ first)
          · exact tails branch.next rest later part remaining

theorem whole_admitted (policy : Policy) (input : String) (limit : Nat) (positive : 1 ≤ limit)
    (fits : policy.maxRepeat ≤ limit) (out : Parsed)
    (ran : RustParserAnchors.checkedWhole policy input = .ok out) :
    SourceAdmissible limit out.expr := by
  have raw : RustParserRecursive.wholeRun policy input = .ok out := by
    unfold RustParserAnchors.checkedWhole at ran
    cases before : RustParserRecursive.wholeRun policy input with
    | error failure => simp [before, bind, Except.bind] at ran
    | ok prechecked =>
      simp only [before, bind, Except.bind] at ran
      cases tested : RustParserAnchors.validateAnchors prechecked.expr with
      | none =>
        simp [tested, pure, Except.pure] at ran
        subst out
        rfl
      | some err => simp [tested, throw] at ran
  unfold RustParserRecursive.wholeRun at raw
  let fuel := 6 * (input.toList.length + 1)
  cases first : RustParserRecursive.alternating policy input fuel 0 with
  | error reason => simp [fuel, first, bind, Except.bind] at raw
  | ok branch =>
    have proof := ((phases_admitted policy input fuel limit positive fits).2.2.2 0 branch first)
    simp only [fuel, first, bind, Except.bind] at raw
    split at raw
    · simp [pure, Except.pure] at raw
      exact raw ▸ proof
    · contradiction

def SpanValid (input : String) (span : Span) : Prop :=
  span.start ≤ span.stop ∧ span.stop ≤ input.utf8ByteSize ∧
    (⟨span.start⟩ : String.Pos.Raw).IsValid input ∧ (⟨span.stop⟩ : String.Pos.Raw).IsValid input

def AllSpans (input : String) (root : Expr) : Prop :=
  ∀ expr ∈ RustSourceCandidates.subexprs root, SpanValid input expr.span

private theorem emitted_span (input : String) (start stop : Nat) (bounds : start ≤ stop) :
    SpanValid input (RustParserStream.sourceSpan input start stop) :=
  RustParserStream.span_valid input start stop bounds

private theorem atomic_spans (input : String) (root : Expr)
    (simple : RustSourceCandidates.subexprs root = [root]) (span : SpanValid input root.span) :
    AllSpans input root := by
  intro node member
  rw [simple] at member
  exact (List.mem_singleton.mp member).symm ▸ span

private theorem with_span_valid (input : String) (expr : Expr) (span : Span)
    (prior : AllSpans input expr) (now : SpanValid input span) : AllSpans input (expr.withSpan span) := by
  have shape : RustSourceCandidates.subexprs (expr.withSpan span) =
      expr.withSpan span :: (RustSourceCandidates.subexprs expr).tail := by
    cases expr <;> simp [RustSourceCandidates.subexprs, Expr.withSpan]
  intro node member
  rw [shape] at member
  rcases List.mem_cons.mp member with rfl | later
  · cases expr <;> simpa [Expr.withSpan, Expr.span] using now
  · exact prior node (List.mem_of_mem_tail later)

private theorem concat_spanned (input : String) (start stop : Nat) (parts : List Expr)
    (order : start ≤ stop) (inside : ∀ piece ∈ parts, AllSpans input piece) :
    AllSpans input (RustParserRecursive.concatNode input start stop parts) := by
  cases parts with
  | nil =>
    apply atomic_spans
    · simp [RustParserRecursive.concatNode, RustSourceCandidates.subexprs]
    · exact emitted_span input start start le_rfl
  | cons first remaining =>
    cases remaining with
    | nil => exact inside first (by simp)
    | cons second remaining =>
      intro node member
      rcases (RustSourceCandidates.mem_subexprs_concat node _ _).mp member with same | ⟨part, mem, nested⟩
      · subst node
        exact emitted_span input start stop order
      · exact inside part mem node nested

private theorem alt_spanned (input : String) (start stop : Nat) (first : Expr) (rest : List Expr)
    (order : start ≤ stop) (inside : ∀ piece ∈ first :: rest, AllSpans input piece) :
    AllSpans input (RustParserRecursive.altNode input start stop first rest) := by
  cases rest with
  | nil => exact inside first (by simp)
  | cons second remaining =>
    intro node member
    rcases (RustSourceCandidates.mem_subexprs_alt node _ _).mp member with same | ⟨part, mem, nested⟩
    · subst node
      exact emitted_span input start stop order
    · exact inside part mem node nested

private theorem repetition_spanned (policy : Policy) (input : String) (body : Expr) (start cursor : Nat)
    (order : start ≤ cursor) (prior : AllSpans input body)
    (source : body.span = RustParserStream.sourceSpan input start cursor) (out : Expr) (stop : Nat)
    (ran : RustParserRepeat.parseRepeat policy input body cursor = .ok (out, stop)) :
    AllSpans input out := by
  rcases RustParserRepeat.parse_repeat_contract policy input body cursor out stop ran with
    ⟨_, rfl, _⟩ | ⟨bounds, quant, _, rfl, _, _, _, _⟩
  · exact prior
  · intro node member
    rcases (RustSourceCandidates.mem_subexprs_repeat node _ _ _ _).mp member with same | nested
    · subst node
      have later := (RustParserRepeat.quantifier_progress policy input cursor bounds quant).1
      change SpanValid input ⟨body.span.start, RustParserStream.currentOffset input bounds.next⟩
      rw [source]
      exact emitted_span input start bounds.next (order.trans later.le)
    · exact prior node nested

private theorem escape_span (policy : Policy) (input : String) (cursor : Nat) (out : Parsed)
    (ran : RustParserRecursive.escapeNode policy input cursor = .ok out) :
    RustSourceCandidates.subexprs out.expr = [out.expr] ∧
    out.expr.span = RustParserStream.sourceSpan input cursor out.next := by
  unfold RustParserRecursive.escapeNode at ran
  split at ran
  · contradiction
  next value span next parsed =>
    obtain rfl := (Except.ok.inj ran).symm
    have exactRead := (RustParserLeaves.leaf_parser_contracts policy input (cursor + 1) false
      ⟨.literal value, span, next⟩ parsed).2.1
    exact ⟨by simp [RustSourceCandidates.subexprs], by simpa [Expr.span] using exactRead⟩
  next set span next parsed =>
    obtain rfl := (Except.ok.inj ran).symm
    have exactRead := (RustParserLeaves.leaf_parser_contracts policy input (cursor + 1) false
      ⟨.charSet set, span, next⟩ parsed).2.1
    exact ⟨by simp [RustSourceCandidates.subexprs], by simpa [Expr.span] using exactRead⟩

private theorem leaf_span (policy : Policy) (input : String) (cursor : Nat) (ch : Char) (out : Parsed)
    (ran : RustParserRecursive.leafNode policy input cursor ch = .ok out) :
    RustSourceCandidates.subexprs out.expr = [out.expr] ∧
    out.expr.span = RustParserStream.sourceSpan input cursor out.next := by
  unfold RustParserRecursive.leafNode at ran
  split at ran
  · unfold RustParserRecursive.classNode at ran
    split at ran
    · contradiction
    · obtain rfl := (Except.ok.inj ran).symm
      exact ⟨by simp [RustSourceCandidates.subexprs], by simp [Expr.span]⟩
  · obtain rfl := (Except.ok.inj ran).symm
    simp [RustParserRecursive.dotNode, RustSourceCandidates.subexprs, Expr.span]
  · exact escape_span policy input cursor out ran
  · obtain rfl := (Except.ok.inj ran).symm
    simp [RustSourceCandidates.subexprs, Expr.span]
  · obtain rfl := (Except.ok.inj ran).symm
    simp [RustSourceCandidates.subexprs, Expr.span]
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at ran
    · obtain rfl := (Except.ok.inj ran).symm
      simp [RustSourceCandidates.subexprs, Expr.span]
    · contradiction

private theorem peek_in_range (input : String) {cursor : Nat} {ch : Char}
    (seen : RustParserRecursive.nextChar input cursor = some ch) : cursor < input.toList.length := by
  obtain ⟨cell, read, _⟩ := Option.map_eq_some_iff.mp seen
  exact (RustParserStream.bump_success input cursor cell read).2.1

theorem phases_spanned (policy : Policy) (input : String) (fuel : Nat) :
    (∀ cursor result, RustParserRecursive.atom policy input fuel cursor = .ok result →
      result.expr.span = RustParserStream.sourceSpan input cursor result.next ∧ AllSpans input result.expr) ∧
    (∀ cursor result, cursor ≤ input.toList.length →
      RustParserRecursive.concatenating policy input fuel cursor = .ok result →
      ∀ sub ∈ result.expressions, AllSpans input sub) ∧
    (∀ cursor result, cursor ≤ input.toList.length →
      RustParserRecursive.alternatives policy input fuel cursor = .ok result →
      ∀ sub ∈ result.expressions, AllSpans input sub) ∧
    (∀ cursor result, cursor ≤ input.toList.length →
      RustParserRecursive.alternating policy input fuel cursor = .ok result → AllSpans input result.expr) := by
  induction fuel with
  | zero => simp [RustParserRecursive.atom, RustParserRecursive.concatenating,
      RustParserRecursive.alternatives, RustParserRecursive.alternating]
  | succ fuel ih =>
    obtain ⟨atoms, concats, tails, all⟩ := ih
    obtain ⟨atomMoves, concatMoves, tailMoves, altMoves⟩ := RustParserRecursive.phases_progress policy input fuel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cursor result ran
      rw [RustParserRecursive.atom] at ran
      split at ran
      · contradiction
      next opened =>
        have startBound := peek_in_range input opened
        split at ran
        · contradiction
        · cases parsed : RustParserRecursive.alternating policy input fuel (cursor + 1) with
          | error reason => simp [parsed, bind, Except.bind] at ran
          | ok inner =>
            simp only [parsed, bind, Except.bind] at ran
            split at ran
            · simp [pure, Except.pure] at ran
              subst result
              have inside := all (cursor + 1) inner startBound parsed
              have order := (altMoves (cursor + 1) inner startBound parsed).1
              have boundary := emitted_span input cursor (inner.next + 1) (by omega)
              refine ⟨?_, with_span_valid input inner.expr _ inside boundary⟩
              cases inner.expr <;> rfl
            · contradiction
      next ch _ read =>
        obtain ⟨simple, exactSpan⟩ := leaf_span policy input cursor ch result ran
        have advance := (RustParserRecursive.leaf_consumes policy input cursor ch result read ran).1
        exact ⟨exactSpan, atomic_spans input result.expr simple
          (exactSpan.symm ▸ emitted_span input cursor result.next advance.le)⟩
    · intro cursor result room ran sub member
      rw [RustParserRecursive.concatenating] at ran
      split at ran
      · obtain rfl := (Except.ok.inj ran).symm
        simp at member
      · cases first : RustParserRecursive.atom policy input fuel cursor with
        | error reason => simp [first, bind, Except.bind] at ran
        | ok item =>
          simp only [first, bind, Except.bind] at ran
          cases pattern : RustParserRepeat.parseRepeat policy input item.expr item.next with
          | error reason => simp [pattern] at ran
          | ok pair =>
            obtain ⟨body, next⟩ := pair
            simp only [pattern] at ran
            cases later : RustParserRecursive.concatenating policy input fuel next with
            | error reason => simp [later] at ran
            | ok rest =>
              simp [later, pure, Except.pure] at ran
              subst result
              obtain ⟨advance, safe⟩ := atomMoves cursor item first
              obtain ⟨source, prior⟩ := atoms cursor item first
              rcases List.mem_cons.mp member with rfl | remaining
              · exact repetition_spanned policy input item.expr cursor item.next advance.le prior source _ _ pattern
              · have nextBound : next ≤ input.toList.length := by
                  rcases RustParserRepeat.parse_repeat_contract policy input item.expr item.next body next pattern
                    with ⟨_, _, rfl⟩ | ⟨bounds, quant, _, _, rfl, _, _, _⟩
                  · exact safe
                  · exact (RustParserRepeat.quantifier_progress policy input item.next bounds quant).2
                exact concats next rest nextBound later sub remaining
    · intro cursor result room ran sub member
      rw [RustParserRecursive.alternatives] at ran
      split at ran
      next bar =>
        have start := peek_in_range input bar
        cases first : RustParserRecursive.concatenating policy input fuel (cursor + 1) with
        | error reason => simp [first, bind, Except.bind] at ran
        | ok branch =>
          simp only [first, bind, Except.bind] at ran
          cases ending : RustParserRecursive.alternatives policy input fuel branch.next with
          | error reason => simp [ending] at ran
          | ok rest =>
            simp [ending, pure, Except.pure] at ran
            subst result
            obtain ⟨advance, within, _⟩ := concatMoves (cursor + 1) branch start first
            rcases List.mem_cons.mp member with rfl | remaining
            · exact concat_spanned input (cursor + 1) branch.next branch.expressions advance
                (concats _ _ start first)
            · exact tails branch.next rest within ending sub remaining
      · obtain rfl := (Except.ok.inj ran).symm
        simp at member
    · intro cursor result room ran
      rw [RustParserRecursive.alternating] at ran
      cases first : RustParserRecursive.concatenating policy input fuel cursor with
      | error reason => simp [first, bind, Except.bind] at ran
      | ok branch =>
        simp only [first, bind, Except.bind] at ran
        cases ending : RustParserRecursive.alternatives policy input fuel branch.next with
        | error reason => simp [ending] at ran
        | ok rest =>
          simp [ending, pure, Except.pure] at ran
          subst result
          obtain ⟨advance, within, boundary⟩ := concatMoves cursor branch room first
          have more := (tailMoves branch.next rest within boundary ending).1
          apply alt_spanned input cursor rest.next _ _ (advance.trans more)
          intro part member
          rcases List.mem_cons.mp member with rfl | remaining
          · exact concat_spanned input cursor branch.next branch.expressions advance
              (concats _ _ room first)
          · exact tails branch.next rest within ending part remaining

theorem whole_spanned (policy : Policy) (input : String) (out : Parsed)
    (ran : RustParserAnchors.checkedWhole policy input = .ok out) : AllSpans input out.expr := by
  unfold RustParserAnchors.checkedWhole RustParserRecursive.wholeRun at ran
  cases parsed : RustParserRecursive.alternating policy input (6 * (input.toList.length + 1)) 0 with
  | error reason => simp [parsed, bind, Except.bind] at ran
  | ok source =>
    by_cases consumed : RustParserRecursive.nextChar input source.next = none
    · cases admitted : RustParserAnchors.validateAnchors source.expr with
      | none =>
        simp [parsed, consumed, admitted, bind, pure, Except.bind, Except.pure] at ran
        subst out
        exact (phases_spanned policy input _).2.2.2 0 source (Nat.zero_le _) parsed
      | some err => simp [parsed, consumed, admitted, bind, pure, Except.bind, Except.pure, throw] at ran
    · simp [parsed, consumed, bind, Except.bind, throw] at ran

/-- The source fragment consumed by a phase, with its exact cursor advance. -/
def Reads (input : String) (start : Nat) (characters : List Char) (stop : Nat) : Prop :=
  stop = start + characters.length ∧ input.toList.drop start = characters ++ input.toList.drop stop

theorem Reads.empty (input : String) (cursor : Nat) : Reads input cursor [] cursor := by
  simp [Reads]

theorem Reads.append {input : String} {start middle stop : Nat} {left right : List Char}
    (first : Reads input start left middle) (later : Reads input middle right stop) :
    Reads input start (left ++ right) stop := by
  obtain ⟨middleAt, prefixText⟩ := first
  obtain ⟨stopAt, suffixText⟩ := later
  exact ⟨by rw [stopAt, middleAt, List.length_append, Nat.add_assoc],
    by rw [prefixText, suffixText, List.append_assoc]⟩

theorem nextChar_drop (input : String) (cursor : Nat) :
    RustParserRecursive.nextChar input cursor = (input.toList.drop cursor).head? := by
  rw [RustParserRecursive.nextChar, RustParserStream.peek_exact]
  rw [List.head?_drop]
  cases input.toList[cursor]? <;> rfl

theorem Reads.character {input : String} {cursor : Nat} {ch : Char}
    (observed : RustParserRecursive.nextChar input cursor = some ch) :
    Reads input cursor [ch] (cursor + 1) := by
  rw [nextChar_drop] at observed
  refine ⟨rfl, ?_⟩
  have tail : (input.toList.drop cursor).drop 1 = input.toList.drop (cursor + 1) := List.drop_drop
  cases current : input.toList.drop cursor with
  | nil => simp [current] at observed
  | cons head rest =>
    simp only [current, List.head?_cons, Option.some.injEq] at observed
    rw [current] at tail
    simpa [observed] using congrArg (List.cons ch) tail

theorem Reads.whole {input : String} {stop : Nat} {characters : List Char}
    (consumed : Reads input 0 characters stop) (last : RustParserRecursive.nextChar input stop = none) :
    characters = input.toList := by
  have endOfInput := (RustParserRecursive.peek_boundary_exact input stop).mp last
  exact (by simpa [List.drop_of_length_le endOfInput] using consumed.2.symm)

private theorem observed_at {input : String} {cursor : Nat} {entry : RustParserStream.Entry}
    (read : RustParserStream.peek input cursor = some entry) :
    RustParserRecursive.nextChar input cursor = some entry.character := by
  simp [RustParserRecursive.nextChar, read]

private theorem class_token_reads {input : String} {start stop : Nat}
    {token : RegexSourceLanguage.ClassToken} (parsed : RustParserClass.token input start = some (token, stop)) :
    Reads input start token.spelling stop := by
  unfold RustParserClass.token at parsed
  obtain ⟨entry, read, remaining⟩ := Option.bind_eq_some_iff.mp parsed
  have initial := Reads.character (observed_at read)
  split at remaining
  next slash =>
    obtain ⟨escaped, readEscape, equal⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    have next := Reads.character (observed_at (show RustParserStream.peek input (start + 1) =
      some escaped from readEscape))
    simpa only [RegexSourceLanguage.ClassToken.spelling, slash, List.singleton_append] using initial.append next
  next _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj remaining)
    exact initial

private theorem class_range_lookahead (input : String) (cursor : Nat) :
    RustParserClass.canExtendRange input cursor = RegexSourceLanguage.startsRange (input.toList.drop cursor) := by
  have next :
      RustParserRecursive.nextChar input (cursor + 1) = ((input.toList.drop cursor).drop 1).head? := by
    rw [nextChar_drop, List.drop_drop]
  change (match RustParserStream.peek input cursor, RustParserStream.peek input (cursor + 1) with
    | some first, some second => first.character == '-' && second.character != ']'
    | _, _ => false) = _
  have shape : (match RustParserStream.peek input cursor, RustParserStream.peek input (cursor + 1) with
    | some first, some second => first.character == '-' && second.character != ']'
    | _, _ => false) =
      (match RustParserRecursive.nextChar input cursor, RustParserRecursive.nextChar input (cursor + 1) with
      | some first, some second => first == '-' && second != ']'
      | _, _ => false) := by
    unfold RustParserRecursive.nextChar
    cases RustParserStream.peek input cursor <;> cases RustParserStream.peek input (cursor + 1) <;> rfl
  rw [shape, nextChar_drop input cursor, next]
  cases input.toList.drop cursor with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => by_cases hyphen : first = '-' <;> simp [RegexSourceLanguage.startsRange, hyphen]
    | cons second rest =>
      by_cases hyphen : first = '-'
      · subst first
        simp [RegexSourceLanguage.startsRange]
      · simp [RegexSourceLanguage.startsRange, hyphen]

private theorem class_range_reads {input : String} {cursor : Nat}
    (extendsRange : RustParserClass.canExtendRange input cursor = true) :
    Reads input cursor ['-'] (cursor + 1) := by
  apply Reads.character
  rw [nextChar_drop]
  rw [class_range_lookahead] at extendsRange
  cases text : input.toList.drop cursor with
  | nil => simp [text, RegexSourceLanguage.startsRange] at extendsRange
  | cons first rest =>
    cases rest with
    | nil =>
      by_cases hyphen : first = '-' <;>
        simp [text, RegexSourceLanguage.startsRange, hyphen] at extendsRange
    | cons second rest =>
      by_cases hyphen : first = '-'
      · simp [hyphen]
      · simp [text, RegexSourceLanguage.startsRange, hyphen] at extendsRange

private theorem class_item_reads {input : String} {start stop : Nat}
    {item : RegexSourceLanguage.ClassItem} (parsed : RustParserClass.readItem input start = some (item, stop)) :
    Reads input start item.spelling stop ∧
      (match item with
        | .unit _ => RegexSourceLanguage.startsRange (input.toList.drop stop) = false
        | .range .. => True) := by
  unfold RustParserClass.readItem at parsed
  obtain ⟨⟨first, middle⟩, firstRead, more⟩ := Option.bind_eq_some_iff.mp parsed
  have firstText := class_token_reads firstRead
  change (if RustParserClass.canExtendRange input middle then
      (RustParserClass.token input (middle + 1)).bind
        (fun pair => some (.range first pair.1, pair.2))
    else some (.unit first, middle)) = some (item, stop) at more
  split at more
  next extendsRange =>
    obtain ⟨⟨last, ending⟩, lastRead, equal⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    refine ⟨?_, trivial⟩
    simpa only [RegexSourceLanguage.ClassItem.spelling, List.append_assoc] using
      firstText.append ((class_range_reads extendsRange).append (class_token_reads lastRead))
  next noRange =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj more)
    exact ⟨firstText, (class_range_lookahead input middle) ▸ Bool.eq_false_iff.mpr noRange⟩

private def classSpelling (entries : List (RegexSourceLanguage.ClassItem × CharClass)) : List Char :=
  entries.flatMap (fun entry => entry.1.spelling)

private def classMeaning : List (RegexSourceLanguage.ClassItem × CharClass) → CharClass
  | [] => .interval ⟨1, 0⟩
  | entry :: rest => .union entry.2 (classMeaning rest)

private theorem range_prefix (text suffix : List Char)
    (atLeastTwo : 2 ≤ text.length ∨ text = [']']) :
    RegexSourceLanguage.startsRange (text ++ suffix) = RegexSourceLanguage.startsRange text := by
  rcases atLeastTwo with long | closing
  · cases text with
    | nil => simp at long
    | cons first next =>
      cases next with
      | nil => simp at long
      | cons second rest =>
        by_cases hyphen : first = '-'
        · simp [hyphen, RegexSourceLanguage.startsRange]
        · simp [hyphen, RegexSourceLanguage.startsRange]
  · subst text
    cases suffix <;> rfl

private theorem token_spelling_nonempty (token : RegexSourceLanguage.ClassToken) : token.spelling ≠ [] := by
  cases token <;> simp [RegexSourceLanguage.ClassToken.spelling]

private theorem item_spelling_nonempty (item : RegexSourceLanguage.ClassItem) : item.spelling ≠ [] := by
  cases item with
  | unit token => exact token_spelling_nonempty token
  | range first last => simp [RegexSourceLanguage.ClassItem.spelling]

private theorem class_tail_length (entries : List (RegexSourceLanguage.ClassItem × CharClass)) :
    2 ≤ (classSpelling entries ++ [']']).length ∨ classSpelling entries ++ [']'] = [']'] := by
  cases entries with
  | nil => exact Or.inr rfl
  | cons head rest =>
    have positive := List.length_pos_iff.mpr (item_spelling_nonempty head.1)
    left
    simp [classSpelling]
    omega

private theorem class_trace_grammar {policy : Policy} {input : String} {seen : Bool} {start stop : Nat}
    {entries : List (RegexSourceLanguage.ClassItem × CharClass)}
    (trace : RustParserClass.Trace policy input seen start entries stop) :
    Reads input start (classSpelling entries ++ [']']) stop ∧
      RegexSourceLanguage.classItems policy (!seen) (entries.map Prod.fst) = .ok (classMeaning entries) := by
  induction trace with
  | @close cursor entry read close =>
    exact ⟨Reads.character (close ▸ observed_at read), rfl⟩
  | @add seen start middle stop item value entry rest _ _ parsed denoted _ ih =>
    obtain ⟨itemText, noRange⟩ := class_item_reads parsed
    refine ⟨?_, ?_⟩
    · simpa only [classSpelling, List.flatMap_cons, List.append_assoc] using itemText.append ih.1
    · have restSpell : (rest.map Prod.fst).flatMap RegexSourceLanguage.ClassItem.spelling =
          classSpelling rest := by simp [classSpelling, List.flatMap_map]
      have tail := ih.2
      change RegexSourceLanguage.classItems policy false (rest.map Prod.fst) = .ok (classMeaning rest) at tail
      cases item with
      | unit token =>
        change RegexSourceLanguage.startsRange (input.toList.drop middle) = false at noRange
        rw [ih.1.2, range_prefix _ _ (class_tail_length rest)] at noRange
        simp [RegexSourceLanguage.classItems, restSpell, noRange, classMeaning, denoted,
          tail, bind, pure, Except.bind, Except.pure]
      | range lo hi =>
        simp [RegexSourceLanguage.classItems, classMeaning, denoted, tail, bind, pure,
          Except.bind, Except.pure]

private theorem empty_class_test (mode : Alphabet) (letter : Scalar) :
    (CharClass.interval ⟨1, 0⟩).test mode letter = false := by
  simp [CharClass.test, Interval.contains]
  omega

private theorem class_fold_meaning (mode : Alphabet) (letter : Scalar)
    (entries : List (RegexSourceLanguage.ClassItem × CharClass)) (accumulated : CharClass) :
    (entries.foldl (fun soFar entry => .union soFar entry.2) accumulated).test mode letter =
      (accumulated.test mode letter || (classMeaning entries).test mode letter) := by
  induction entries generalizing accumulated with
  | nil => simp [classMeaning, empty_class_test]
  | cons first rest ih =>
    rw [List.foldl_cons, ih]
    simp only [classMeaning, CharClass.test, Bool.or_assoc]

private theorem class_set_meaning (mode : Alphabet) (letter : Scalar)
    (entries : List (RegexSourceLanguage.ClassItem × CharClass)) (negated : Bool) :
    (if negated then (RustParserClass.spelledSet entries).complement else RustParserClass.spelledSet entries).test mode letter =
      (if negated then (classMeaning entries).complement else classMeaning entries).test mode letter := by
  have same : (RustParserClass.spelledSet entries).test mode letter = (classMeaning entries).test mode letter := by
    simp [RustParserClass.spelledSet, class_fold_meaning, empty_class_test]
  cases negated
  · exact same
  · simp only [ite_true, CharClass.test, same]

private theorem class_spelling_read (policy : Policy) (input : String) (start stop : Nat)
    (ranges : List Interval) (opening : RustParserRecursive.nextChar input start = some '[')
    (ran : RustParserClass.parseClass policy input start = .ok (ranges, stop)) :
    ∃ negated items set, Reads input start (RegexSourceLanguage.Form.bracket negated items).spelling stop ∧
      RegexSourceLanguage.bracket policy negated items = .ok set ∧
      ∀ letter, RustIntervals.test ranges letter = set.test policy.alphabet letter := by
  let negated := RustParserClass.startsNegated input start
  obtain ⟨entries, trace, _, _, _, meaning⟩ :=
    RustParserClass.parsed_class_uses_the_initial_caret policy input start ranges stop ran
  obtain ⟨spelled, admitted⟩ := class_trace_grammar trace
  have nonempty := (RustParserClass.trace_progress trace).2.2 rfl
  let items := entries.map Prod.fst
  have itemsPresent : items.isEmpty = false := by
    cases entries
    · contradiction
    · rfl
  have sameSpell : items.flatMap RegexSourceLanguage.ClassItem.spelling = classSpelling entries := by
    simp [items, classSpelling, List.flatMap_map]
  have caret : negated = true ↔ RustParserRecursive.nextChar input (start + 1) = some '^' := by
    simp [negated, RustParserClass.startsNegated, RustParserRecursive.nextChar]
  have first := Reads.character opening
  let bracketSet := if negated then (classMeaning entries).complement else classMeaning entries
  refine ⟨negated, items, bracketSet, ?_, ?_, fun letter =>
    (meaning letter).trans (class_set_meaning policy.alphabet letter entries negated)⟩
  · change Reads input (start + if negated then 2 else 1) _ stop at spelled
    unfold RegexSourceLanguage.Form.spelling
    rw [sameSpell]
    cases yes : negated with
    | false =>
      rw [yes] at spelled
      simpa using first.append spelled
    | true =>
      rw [yes] at spelled
      have readCaret := Reads.character (caret.mp yes)
      have sum : start + 1 + 1 = start + 2 := by omega
      rw [sum] at readCaret
      simpa using first.append (readCaret.append spelled)
  · change RegexSourceLanguage.classItems policy true items = .ok (classMeaning entries) at admitted
    unfold RegexSourceLanguage.bracket
    simp only [itemsPresent, Bool.false_eq_true, ite_false]
    have noUnexpectedCaret : ((!negated) && (items.flatMap RegexSourceLanguage.ClassItem.spelling).head? == some '^') = false := by
      cases yes : negated with
      | true => rfl
      | false =>
        have notCaret : RustParserRecursive.nextChar input (start + 1) ≠ some '^' := by
          intro seen
          have yesInstead := caret.mpr seen
          simp [yes] at yesInstead
        change Reads input (start + if negated then 2 else 1) _ stop at spelled
        rw [yes] at spelled
        change Reads input (start + 1) _ stop at spelled
        rw [nextChar_drop, spelled.2] at notCaret
        simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne, sameSpell]
        intro begins
        exact notCaret (by simp [List.head?_append, begins])
    simp [noUnexpectedCaret, admitted, Except.map, bracketSet]

private theorem denote_same_atom (mode : Alphabet) (span : Span) (set : RustAstAdapter.CheckedSet)
    (source : CharClass) (same : ∀ letter, RustIntervals.test set.val letter = source.test mode letter) :
    (Expr.charSet set span).denote = (PublicAst.atom source).denote (CharClass.test mode) := by
  ext word
  simp only [Expr.denote, PublicAst.denote]
  change (∃ c, RustAstAdapter.Atom.spec (.charSet set) c = true ∧ word = [c]) ↔
    ∃ c, source.test mode c = true ∧ word = [c]
  simp only [← RustAstAdapter.Atom.test_eq_spec, RustAstAdapter.Atom.test, same]

private theorem literal_denote (policy : Policy) (ch : Char) (span : Span)
    (admitted : RegexSourceLanguage.acceptsChar policy ch = true) :
    (Expr.literal (RustDebugChar.ofChar ch) span).denote =
      (PublicAst.atom (RegexRel.literal ch.toNat)).denote (CharClass.test policy.alphabet) := by
  ext word
  simp only [Expr.denote, PublicAst.denote]
  change word = [RustDebugChar.ofChar ch] ↔
    ∃ c, (RegexRel.literal ch.toNat).test policy.alphabet c = true ∧ word = [c]
  constructor
  · intro isLetter
    exact ⟨RustDebugChar.ofChar ch, by simpa [CharClass.test, RegexRel.literal, Interval.contains,
      RegexSourceLanguage.acceptsChar, RustDebugChar.ofChar] using admitted, isLetter⟩
  · rintro ⟨letter, accepted, rfl⟩
    have same : letter.val = ch.toNat := by
      simp only [CharClass.test, RegexRel.literal, Interval.contains, Bool.and_eq_true,
        decide_eq_true_eq] at accepted
      omega
    have letterEq : letter = RustDebugChar.ofChar ch := Subtype.ext same
    simp [letterEq]

private theorem class_node_grammar (policy : Policy) (input : String) (cursor : Nat) (result : Parsed)
    (opening : RustParserRecursive.nextChar input cursor = some '[')
    (ran : RustParserRecursive.classNode policy input cursor = .ok result) :
    ∃ negated items formAst,
      Reads input cursor (RegexSourceLanguage.Form.bracket negated items).spelling result.next ∧
      RegexSourceLanguage.interpret policy (.bracket negated items) = .ok formAst ∧
      result.expr.denote = formAst.denote (CharClass.test policy.alphabet) := by
  unfold RustParserRecursive.classNode at ran
  split at ran
  · contradiction
  next ranges stop parsed =>
    obtain rfl := (Except.ok.inj ran).symm
    obtain ⟨negated, items, label, spelled, exactSet, sound⟩ :=
      class_spelling_read policy input cursor stop ranges opening parsed
    exact ⟨negated, items, .atom label, spelled,
      by simp [RegexSourceLanguage.interpret, exactSet, Except.map],
      denote_same_atom policy.alphabet _ _ label sound⟩

private theorem escape_node_grammar (policy : Policy) (input : String) (cursor : Nat) (result : Parsed)
    (slash : RustParserRecursive.nextChar input cursor = some '\\')
    (ran : RustParserRecursive.escapeNode policy input cursor = .ok result) :
    ∃ code formAst,
      Reads input cursor (RegexSourceLanguage.Form.escaped code).spelling result.next ∧
      RegexSourceLanguage.interpret policy (.escaped code) = .ok formAst ∧
      result.expr.denote = formAst.denote (CharClass.test policy.alphabet) := by
  have escape_origin (value : RustParserLeaves.ReadLeaf)
      (read : RustParserLeaves.parseEscape policy false input (cursor + 1) = .ok value) :
      ∃ entry, RustParserStream.peek input (cursor + 1) = some entry ∧ value.next = cursor + 2 ∧
        RegexSourceLanguage.escape false entry.character = .ok value.lexical ∧
        (∀ ch, value.lexical = .literal ch → RegexSourceLanguage.acceptsChar policy ch = true) := by
    unfold RustParserLeaves.parseEscape at read
    split at read
    · contradiction
    next entry observed =>
      refine ⟨entry, observed, ?_, ?_, ?_⟩ <;> split at read
      all_goals try contradiction
      all_goals try obtain rfl := (Except.ok.inj read).symm
      all_goals try solve | rfl | assumption | (intros; contradiction)
      all_goals unfold RustParserLeaves.literal at read
      all_goals split at read
      all_goals try contradiction
      all_goals obtain rfl := (Except.ok.inj read).symm
      all_goals try solve | rfl | assumption
      intro ch exactValue
      obtain rfl := RegexSourceLanguage.Escape.literal.inj exactValue
      assumption
  unfold RustParserRecursive.escapeNode at ran
  split at ran
  · contradiction
  next value span stop parsed =>
    obtain rfl := (Except.ok.inj ran).symm
    obtain ⟨entry, read, atEnd, classified, allowed⟩ := escape_origin _ parsed
    have accepted := allowed value rfl
    refine ⟨entry.character, .atom (RegexRel.literal value.toNat), ?_, ?_,
      literal_denote policy value span accepted⟩
    · change stop = cursor + 2 at atEnd
      simpa [RegexSourceLanguage.Form.spelling, atEnd] using
        (Reads.character slash).append (Reads.character (observed_at read))
    · simp [RegexSourceLanguage.interpret, classified, RegexSourceLanguage.resolveEscape, accepted,
        bind, Except.bind, Except.map]
  next source span stop parsed =>
    obtain rfl := (Except.ok.inj ran).symm
    obtain ⟨entry, read, atEnd, classified, _⟩ := escape_origin _ parsed
    have encodable := RustParserLeaves.escape_set_fits false entry.character source classified
    refine ⟨entry.character, .atom source, ?_, ?_,
      denote_same_atom policy.alphabet _ _ _ (RustCharsetAlphabet.encode_class_correct _ _ encodable).2.2⟩
    · change stop = cursor + 2 at atEnd
      simpa [RegexSourceLanguage.Form.spelling, atEnd] using
        (Reads.character slash).append (Reads.character (observed_at read))
    · simp [RegexSourceLanguage.interpret, classified, RegexSourceLanguage.resolveEscape,
        bind, Except.bind, Except.map]

open RegexSourceLanguage (Boundary Form interpret interpretList)

def exprBoundary : Expr → Boundary
  | .empty _ => .concat []
  | .anchorStart _ => .start
  | .anchorEnd _ => .finish
  | .concat children _ => .concat (children.map exprBoundary)
  | .alt children _ => .nested (Boundary.hasAnchorList (children.map exprBoundary))
  | .repeat child _ _ _ => .nested (exprBoundary child).hasAnchor
  | _ => .plain

@[simp] theorem expr_boundary_with_span (expr : Expr) (span : Span) :
    exprBoundary (expr.withSpan span) = exprBoundary expr := by
  cases expr <;> simp [exprBoundary, Expr.withSpan]

def ReadsForm (policy : Policy) (input : String) (start stop : Nat) (expr : Expr) (form : Form) : Prop :=
  Reads input start form.spelling stop ∧
  exprBoundary expr = form.boundary ∧
  ∃ resolved, interpret policy form = .ok resolved ∧ expr.denote = resolved.denote (CharClass.test policy.alphabet)

private theorem leaf_reads_form (policy : Policy) (input : String) (cursor : Nat) (ch : Char) (out : Parsed)
    (observed : RustParserRecursive.nextChar input cursor = some ch)
    (notGroup : ch ≠ '(') (notBar : ch ≠ '|')
    (ran : RustParserRecursive.leafNode policy input cursor ch = .ok out) :
    ∃ form, form.atom = true ∧ ReadsForm policy input cursor out.next out.expr form := by
  unfold RustParserRecursive.leafNode at ran
  split at ran
  · obtain ⟨negated, items, resolved, spelled, parsed, sound⟩ := class_node_grammar policy input
      cursor out observed ran
    have shape : exprBoundary out.expr = .plain := by
      unfold RustParserRecursive.classNode at ran
      split at ran
      · contradiction
      · obtain rfl := (Except.ok.inj ran).symm
        simp [exprBoundary]
    exact ⟨.bracket negated items, rfl, spelled, by simp [shape, Form.boundary], resolved, parsed, sound⟩
  · obtain rfl := (Except.ok.inj ran).symm
    exact ⟨.dot, rfl, by simpa [Form.spelling] using Reads.character observed,
      by simp [exprBoundary, Form.boundary, RustParserRecursive.dotNode], .atom (dot policy.dotMatchesNewline),
      by simp [interpret],
      denote_same_atom policy.alphabet _ _ _ (RustCharsetAlphabet.dot_contract _ _).2.2⟩
  · obtain ⟨code, resolved, spelled, parsed, sound⟩ := escape_node_grammar policy input cursor out observed ran
    have shape : exprBoundary out.expr = .plain := by
      unfold RustParserRecursive.escapeNode at ran
      split at ran
      · contradiction
      · obtain rfl := (Except.ok.inj ran).symm
        simp [exprBoundary]
      · obtain rfl := (Except.ok.inj ran).symm
        simp [exprBoundary]
    exact ⟨.escaped code, rfl, spelled, by simp [shape, Form.boundary], resolved, parsed, sound⟩
  · obtain rfl := (Except.ok.inj ran).symm
    exact ⟨.startAnchor, rfl, by simpa [Form.spelling] using Reads.character observed,
      by simp [exprBoundary, Form.boundary], .empty, by simp [interpret], by simp [Expr.denote, PublicAst.denote]⟩
  · obtain rfl := (Except.ok.inj ran).symm
    exact ⟨.endAnchor, rfl, by simpa [Form.spelling] using Reads.character observed,
      by simp [exprBoundary, Form.boundary], .empty, by simp [interpret], by simp [Expr.denote, PublicAst.denote]⟩
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at ran
    next allowed =>
      obtain rfl := (Except.ok.inj ran).symm
      refine ⟨.raw ch, rfl, by simpa [Form.spelling] using Reads.character observed,
        by simp [exprBoundary, Form.boundary], .atom (RegexRel.literal ch.toNat), ?_,
        literal_denote policy ch _ allowed⟩
      have ordinary : RegexSourceLanguage.ordinary ch = true := by
        simp [RegexSourceLanguage.ordinary, notGroup, notBar]
        exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption, by assumption⟩
      simp [interpret, ordinary, RegexSourceLanguage.resolveEscape, allowed, Except.map]
    · contradiction

private theorem digits_spell (chars : List Char) :
    (RustParserNumber.digits chars).all (fun ch => '0' ≤ ch && ch ≤ '9') = true ∧
      chars = RustParserNumber.digits chars ++ chars.drop (RustParserNumber.digits chars).length := by
  induction chars with
  | nil => simp [RustParserNumber.digits]
  | cons first rest ih =>
    by_cases ascii : '0' ≤ first ∧ first ≤ '9'
    · have scanned : RustParserNumber.digits (first :: rest) = first :: RustParserNumber.digits rest := by
        change List.takeWhile (fun ch => (RustParserNumber.digit ch).isSome) (first :: rest) =
          first :: List.takeWhile (fun ch => (RustParserNumber.digit ch).isSome) rest
        simp [RustParserNumber.digit, ascii]
      rw [scanned]
      exact ⟨by simpa [ascii.1, ascii.2] using ih.1,
        by simpa only [List.length_cons, List.drop_succ_cons, List.cons_append] using congrArg (List.cons first) ih.2⟩
    · simp [RustParserNumber.digits, RustParserNumber.digit, ascii]

private def NumberSpelling (policy : Policy) (numerals : List Char) : Option Nat → Prop
  | none => numerals = []
  | some count => RegexSourceLanguage.decimal policy numerals = .ok count

private theorem local_number_grammar (policy : Policy) (input : String) (start stop : Nat) (value : Option Nat)
    (room : start ≤ input.toList.length)
    (ran : RustParserRepeat.localNumber policy input start = .ok (value, stop)) :
    ∃ numerals, Reads input start numerals stop ∧ NumberSpelling policy numerals value := by
  have exactScan := RustParserNumber.parse_number_contract input policy.wordMax start room
  unfold RustParserRepeat.localNumber at ran
  cases scan : RustParserNumber.parseNumber input policy.wordMax start with
  | error reason => simp [scan, Except.mapError] at ran
  | ok pair =>
    obtain ⟨observed, ending⟩ := pair
    simp [scan, Except.mapError] at ran
    obtain ⟨rfl, rfl⟩ := ran
    rw [scan] at exactScan
    let pending := input.toList.drop start
    let numerals := RustParserNumber.digits pending
    obtain ⟨endAt, _, observedAt, fits, _⟩ := exactScan
    change ending = start + numerals.length at endAt
    change observed = (if numerals.isEmpty then none else some (RustParserNumber.numeral 0 numerals)) at observedAt
    have ⟨allDigits, text⟩ := digits_spell pending
    refine ⟨numerals, ⟨endAt, by simpa [pending, numerals, endAt, List.drop_drop] using text⟩, ?_⟩
    rw [observedAt]
    cases empty : numerals.isEmpty with
    | true => simpa only [empty, ite_true, NumberSpelling] using List.isEmpty_iff.mp empty
    | false =>
      have digitsOnly : numerals.all (fun ch => '0' ≤ ch && ch ≤ '9') = true := allDigits
      have inWord : RustParserNumber.numeral 0 numerals ≤ policy.wordMax := fits
      simp only [empty, Bool.false_eq_true, ite_false, NumberSpelling, RegexSourceLanguage.decimal, digitsOnly,
        Bool.not_true, Bool.or_self]
      have folded : numerals.foldl (fun prior d => 10 * prior + (d.toNat - '0'.toNat)) 0 =
          RustParserNumber.numeral 0 numerals := by
        simp only [RustParserNumber.numeral]
        congr 1
        funext prior d
        simp only [RustParserNumber.appendDigit, Nat.mul_comm]
      rw [folded, ite_eq_left inWord]

open RegexSourceLanguage (Quantifier)

private theorem close_braces_grammar (policy : Policy) (input : String) (start stop lo : Nat)
    (hi : Option Nat) (out : RustParserRepeat.Bounds)
    (ran : RustParserRepeat.closeBraces policy input start stop lo hi = .ok out) :
    Reads input stop ['}'] out.next ∧
      RegexSourceLanguage.enforceRepeat policy lo hi = .ok (out.lo, out.hi) := by
  unfold RustParserRepeat.closeBraces at ran
  split at ran
  next close =>
    split at ran
    · contradiction
    next result checked =>
      obtain rfl := (Except.ok.inj ran).symm
      exact ⟨Reads.character close, by simpa using checked⟩
  · contradiction

private theorem braces_grammar (policy : Policy) (input : String) (atCursor : Nat) (out : RustParserRepeat.Bounds)
    (opening : RustParserRecursive.nextChar input atCursor = some '{')
    (ran : RustParserRepeat.parseBraces policy input atCursor = .ok out) :
    ∃ quantifier : Quantifier, Reads input atCursor quantifier.spelling out.next ∧
      quantifier.bounds policy = .ok (out.lo, out.hi) := by
  unfold RustParserRepeat.parseBraces at ran
  cases lower : RustParserRepeat.localNumber policy input (atCursor + 1) with
  | error failure => simp [lower, bind, Except.bind] at ran
  | ok packet =>
    obtain ⟨value, middle⟩ := packet
    simp only [lower, bind, Except.bind] at ran
    cases value with
    | none => contradiction
    | some lo =>
      obtain ⟨digits, digitText, decimal⟩ := local_number_grammar policy input (atCursor + 1) middle _
        (peek_in_range input opening) lower
      change RegexSourceLanguage.decimal policy digits = .ok lo at decimal
      simp only at ran
      split at ran
      · obtain ⟨ends, bound⟩ := close_braces_grammar policy input atCursor middle lo (some lo) out ran
        exact ⟨.exact digits, by simpa [Quantifier.spelling] using
          (Reads.character opening).append (digitText.append ends),
          by simpa [Quantifier.bounds, decimal, bind, Except.bind] using bound⟩
      next comma =>
        have commaText := Reads.character comma
        cases upper : RustParserRepeat.localNumber policy input (middle + 1) with
        | error err => simp [upper] at ran
        | ok packet =>
          obtain ⟨hi, atClose⟩ := packet
          simp only [upper] at ran
          obtain ⟨extra, extraText, decimalHi⟩ := local_number_grammar policy input (middle + 1) atClose hi
            (peek_in_range input comma) upper
          obtain ⟨ends, bound⟩ := close_braces_grammar policy input atCursor atClose lo hi out ran
          have whole := (Reads.character opening).append (digitText.append (commaText.append (extraText.append ends)))
          cases hi with
          | none =>
            change extra = [] at decimalHi
            subst extra
            exact ⟨.atLeast digits, by simpa [Quantifier.spelling] using whole,
              by simpa [Quantifier.bounds, decimal, bind, Except.bind] using bound⟩
          | some top =>
            change RegexSourceLanguage.decimal policy extra = .ok top at decimalHi
            exact ⟨.between digits extra, by simpa [Quantifier.spelling, List.append_assoc] using whole,
              by simpa [Quantifier.bounds, decimal, decimalHi, bind, Except.bind] using bound⟩
      · contradiction

private theorem quantifier_grammar (policy : Policy) (input : String) (cursor : Nat) (out : RustParserRepeat.Bounds)
    (ran : RustParserRepeat.quantifier policy input cursor = .ok (some out)) :
    ∃ q : Quantifier, Reads input cursor q.spelling out.next ∧ q.bounds policy = .ok (out.lo, out.hi) := by
  unfold RustParserRepeat.quantifier at ran
  split at ran
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact ⟨.star, by simpa [Quantifier.spelling] using Reads.character (by assumption : _ = some '*'), rfl⟩
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact ⟨.plus, by simpa [Quantifier.spelling] using Reads.character (by assumption : _ = some '+'), rfl⟩
  · obtain rfl := Option.some.inj (Except.ok.inj ran).symm
    exact ⟨.optional, by simpa [Quantifier.spelling] using Reads.character (by assumption : _ = some '?'), rfl⟩
  · cases read : RustParserRepeat.parseBraces policy input cursor with
    | error reason => simp [read, Except.map] at ran
    | ok actual =>
      simp [read, Except.map] at ran
      subst out
      exact braces_grammar policy input cursor actual (by assumption) read
  · simp at ran

private theorem repetition_reads_form (policy : Policy) (input : String) (start middle stop : Nat)
    (before after : Expr) (form : Form)
    (isAtom : form.atom = true) (first : ReadsForm policy input start middle before form)
    (ran : RustParserRepeat.parseRepeat policy input before middle = .ok (after, stop)) :
    ∃ piece, piece.piece = true ∧ ReadsForm policy input start stop after piece := by
  rcases RustParserRepeat.parse_repeat_contract policy input before middle after stop ran with
    ⟨_, rfl, rfl⟩ | ⟨bounds, found, _, rfl, rfl, _, _, _⟩
  · have isPiece : form.piece = true := by cases form <;> simp_all [Form.atom, Form.piece]
    exact ⟨form, isPiece, first⟩
  · obtain ⟨q, qText, qBounds⟩ := quantifier_grammar policy input middle bounds found
    obtain ⟨bodyText, boundary, body, interpreted, semantics⟩ := first
    refine ⟨.repeat form q, rfl, ?_, ?_, .repeat body bounds.lo bounds.hi, ?_, ?_⟩
    · simpa [Form.spelling] using bodyText.append qText
    · simp [RustParserRepeat.repeated, exprBoundary, Form.boundary, boundary]
    · simp [interpret, isAtom, interpreted, qBounds, bind, pure, Except.bind, Except.pure]
    · cases top : bounds.hi <;> simp [RustParserRepeat.repeated, Expr.denote, PublicAst.denote, semantics, top]

private inductive ReadsForms (policy : Policy) (input : String) (separator : List Char) (kind : Form → Bool) :
    Nat → Nat → List Expr → List Form → Prop where
  | empty (cursor : Nat) : ReadsForms policy input separator kind cursor cursor [] []
  | cons {start afterSep afterFirst stop : Nat} {first : Expr} {form : Form} {rest : List Expr} {forms : List Form}
      (sep : Reads input start separator afterSep)
      (firstRead : ReadsForm policy input afterSep afterFirst first form) (allowed : kind form = true)
      (later : ReadsForms policy input separator kind afterFirst stop rest forms) :
      ReadsForms policy input separator kind start stop (first :: rest) (form :: forms)

private theorem read_forms_facts {policy : Policy} {input : String} {sep : List Char} {kind : Form → Bool}
    {start stop : Nat} {parts : List Expr} {forms : List Form}
    (trace : ReadsForms policy input sep kind start stop parts forms) :
    Reads input start (forms.flatMap (fun form => sep ++ form.spelling)) stop ∧
      parts.length = forms.length ∧ forms.all kind = true ∧
      parts.map exprBoundary = Form.boundaries forms ∧
      ∃ resolved, interpretList policy forms = .ok resolved ∧
        parts.map Expr.denote = resolved.map (PublicAst.denote (CharClass.test policy.alphabet)) := by
  induction trace with
  | empty cursor =>
    exact ⟨Reads.empty input cursor, rfl, rfl, by simp [Form.boundaries], [], by
      simp [interpretList, pure, Except.pure], rfl⟩
  | cons separator item allowed _ ih =>
    obtain ⟨suffixText, count, allKinds, boundaries, suffix, parsed, denoteSuffix⟩ := ih
    obtain ⟨itemText, sameBoundary, current, read, sameMeaning⟩ := item
    exact ⟨by simpa [List.append_assoc] using separator.append (itemText.append suffixText),
      by simp [count], by simp [allowed, allKinds], by simp [Form.boundaries, sameBoundary, boundaries],
      current :: suffix, by simp [interpretList, read, parsed, bind, Except.bind, pure, Except.pure],
      by simp [sameMeaning, denoteSuffix]⟩

private theorem concat_form {policy : Policy} {input : String} {start stop : Nat} {parts : List Expr}
    {forms : List Form} (trace : ReadsForms policy input [] Form.piece start stop parts forms) :
    ∃ form, form.branch = true ∧ ReadsForm policy input start stop
      (RustParserRecursive.concatNode input start stop parts) form := by
  cases trace with
  | empty =>
    exact ⟨.concat [], rfl, by simpa [Form.spelling] using Reads.empty input start,
      by simp [RustParserRecursive.concatNode, exprBoundary, Form.boundary, Form.boundaries],
      .concat [], by simp [interpret, interpretList, bind, pure, Except.bind, Except.pure],
      by simp [RustParserRecursive.concatNode, Expr.denote]⟩
  | @cons start afterSep afterFirst stop first form rest forms sep item allowed tail =>
    have aligned : afterSep = start := sep.1
    subst afterSep
    cases tail with
    | empty =>
      have branch : form.branch = true := by cases form <;> simp_all [Form.piece, Form.branch]
      exact ⟨form, branch, item⟩
    | @cons secondStart afterSep afterSecond stop second secondForm rest forms sep2 item2 allowed2 tail =>
      have reads : ReadsForms policy input [] Form.piece start stop
          (first :: second :: rest) (form :: secondForm :: forms) :=
        .cons sep item allowed (.cons sep2 item2 allowed2 tail)
      obtain ⟨text, _, allPieces, sameBoundary, resolved, parsed, meaning⟩ := read_forms_facts reads
      refine ⟨.concat (form :: secondForm :: forms), rfl, ?_, ?_, .concat resolved, ?_, ?_⟩
      · simpa [Form.spelling] using text
      · simpa only [RustParserRecursive.concatNode, exprBoundary, Form.boundary] using congrArg Boundary.concat sameBoundary
      · simp only [interpret, List.length_cons]
        simp [allPieces, parsed, bind, pure, Except.bind, Except.pure]
      · simpa only [RustParserRecursive.concatNode, Expr.denote, PublicAst.denote] using congrArg PublicAst.concatLanguages meaning

private theorem spell_tail_alternatives (head : Form) (later : List Form) :
    ['|'].intercalate ((head :: later).map Form.spelling) =
      head.spelling ++ later.flatMap (fun branch => '|' :: branch.spelling) := by
  induction later generalizing head with
  | nil => simp
  | cons first rest ih =>
    have tail : ['|'].intercalate (first.spelling :: rest.map Form.spelling) =
        first.spelling ++ rest.flatMap (fun branch => '|' :: branch.spelling) := ih first
    simp [tail, List.append_assoc]

private theorem alt_form {policy : Policy} {input : String} {start middle stop : Nat}
    {first : Expr} {head : Form} {rest : List Expr} {forms : List Form}
    (firstRead : ReadsForm policy input start middle first head) (branch : head.branch = true)
    (trace : ReadsForms policy input ['|'] Form.branch middle stop rest forms) :
    ∃ form, ReadsForm policy input start stop (RustParserRecursive.altNode input start stop first rest) form := by
  cases trace with
  | empty => exact ⟨head, firstRead⟩
  | @cons middle afterSep secondEnd stop second secondForm rest forms sep item allowed tail =>
    have reads : ReadsForms policy input ['|'] Form.branch middle stop (second :: rest) (secondForm :: forms) :=
      .cons sep item allowed tail
    obtain ⟨text, _, allBranches, sameBoundaries, resolved, parsed, sameMeaning⟩ := read_forms_facts reads
    obtain ⟨firstText, firstBoundary, firstAst, firstParsed, firstMeaning⟩ := firstRead
    refine ⟨.alt (head :: secondForm :: forms), ?_, ?_, .alt (firstAst :: resolved), ?_, ?_⟩
    · rw [Form.spelling, spell_tail_alternatives]
      exact firstText.append text
    · simp only [RustParserRecursive.altNode, exprBoundary, Form.boundary, List.map_cons, Form.boundaries,
        firstBoundary]
      have exactTail : exprBoundary second :: List.map exprBoundary rest =
          secondForm.boundary :: Form.boundaries forms := by
        simpa only [List.map_cons, Form.boundaries] using sameBoundaries
      rw [exactTail]
    · simp only [interpret, List.length_cons, List.all_cons, branch, Bool.true_and]
      have enough : ¬ forms.length + 1 + 1 < 2 := by omega
      have kinds : (Form.branch secondForm && forms.all Form.branch) = true := allBranches
      simp [enough, kinds, interpretList, firstParsed, parsed, bind, pure, Except.bind, Except.pure]
    · simpa only [RustParserRecursive.altNode, Expr.denote, PublicAst.denote, List.map_cons, firstMeaning] using
        congrArg (fun suffix => PublicAst.unionLanguages
          (firstAst.denote (CharClass.test policy.alphabet) :: suffix)) sameMeaning

private def AtomsRead (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start out, RustParserRecursive.stopsConcat input start = false →
    RustParserRecursive.atom policy input fuel start = .ok out →
    ∃ form, form.atom = true ∧ ReadsForm policy input start out.next out.expr form

private def ConcatReads (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start out, RustParserRecursive.concatenating policy input fuel start = .ok out →
    ∃ forms, ReadsForms policy input [] Form.piece start out.next out.expressions forms

private def TailReads (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start out, RustParserRecursive.alternatives policy input fuel start = .ok out →
    ∃ forms, ReadsForms policy input ['|'] Form.branch start out.next out.expressions forms

private def AlternativesRead (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start out, RustParserRecursive.alternating policy input fuel start = .ok out →
    ∃ form, ReadsForm policy input start out.next out.expr form

private theorem phases_read_grammar (policy : Policy) (input : String) (fuel : Nat) :
    AtomsRead policy input fuel ∧ ConcatReads policy input fuel ∧
      TailReads policy input fuel ∧ AlternativesRead policy input fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro start out _ ran
      simp [RustParserRecursive.atom] at ran
    · intro start out ran
      simp [RustParserRecursive.concatenating] at ran
    · intro start out ran
      simp [RustParserRecursive.alternatives] at ran
    · intro start out ran
      simp [RustParserRecursive.alternating] at ran
  | succ fuel ih =>
    obtain ⟨atoms, concats, tails, alts⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro start out nonDelimiter ran
      rw [RustParserRecursive.atom] at ran
      split at ran
      · contradiction
      next opening =>
        split at ran
        · contradiction
        · cases scanned : RustParserRecursive.alternating policy input fuel (start + 1) with
          | error err => simp [scanned, bind, Except.bind] at ran
          | ok body =>
            simp only [scanned, bind, Except.bind] at ran
            split at ran
            next closing =>
              obtain rfl := (Except.ok.inj ran).symm
              obtain ⟨form, bodyText, bodyBoundary, resolved, parsed, bodyMeaning⟩ := alts _ _ scanned
              refine ⟨.group form, rfl, ?_, ?_, resolved, ?_, ?_⟩
              · simpa [Form.spelling] using (Reads.character opening).append
                  (bodyText.append (Reads.character closing))
              · simpa [Form.boundary] using bodyBoundary
              · simpa [interpret] using parsed
              · simpa using bodyMeaning
            · contradiction
      next ch distinct observed =>
        have notBar : ch ≠ '|' := by
          intro bar
          subst ch
          simp [RustParserRecursive.stopsConcat, observed] at nonDelimiter
        exact leaf_reads_form policy input start ch out observed
          distinct notBar ran
    · intro start out ran
      rw [RustParserRecursive.concatenating] at ran
      split at ran
      · obtain rfl := (Except.ok.inj ran).symm
        exact ⟨[], .empty start⟩
      next notStopped =>
        cases read : RustParserRecursive.atom policy input fuel start with
        | error why => simp [read, bind, Except.bind] at ran
        | ok atom =>
          simp only [read, bind, Except.bind] at ran
          cases repetition : RustParserRepeat.parseRepeat policy input atom.expr atom.next with
          | error why => simp [repetition] at ran
          | ok piece =>
            obtain ⟨expr, next⟩ := piece
            simp only [repetition] at ran
            cases nextPart : RustParserRecursive.concatenating policy input fuel next with
            | error why => simp [nextPart] at ran
            | ok remaining =>
              simp [nextPart, pure, Except.pure] at ran
              subst out
              obtain ⟨atomForm, isAtom, exactAtom⟩ := atoms _ _ (Bool.eq_false_iff.mpr notStopped) read
              obtain ⟨form, isPiece, exactPiece⟩ := repetition_reads_form policy input start atom.next next
                atom.expr expr atomForm isAtom exactAtom repetition
              obtain ⟨forms, later⟩ := concats _ _ nextPart
              exact ⟨form :: forms, .cons (Reads.empty input start) exactPiece isPiece later⟩
    · intro start out ran
      rw [RustParserRecursive.alternatives] at ran
      split at ran
      next bar =>
        cases read : RustParserRecursive.concatenating policy input fuel (start + 1) with
        | error why => simp [read, bind, Except.bind] at ran
        | ok branch =>
          simp only [read, bind, Except.bind] at ran
          cases nextBranch : RustParserRecursive.alternatives policy input fuel branch.next with
          | error why => simp [nextBranch] at ran
          | ok remaining =>
            simp [nextBranch, pure, Except.pure] at ran
            subst out
            obtain ⟨_, parts⟩ := concats _ _ read
            obtain ⟨form, isBranch, exactBranch⟩ := concat_form parts
            obtain ⟨forms, later⟩ := tails _ _ nextBranch
            exact ⟨form :: forms, .cons (Reads.character bar) exactBranch isBranch later⟩
      · obtain rfl := (Except.ok.inj ran).symm
        exact ⟨[], .empty start⟩
    · intro start out ran
      rw [RustParserRecursive.alternating] at ran
      cases read : RustParserRecursive.concatenating policy input fuel start with
      | error why => simp [read, bind, Except.bind] at ran
      | ok branch =>
        simp only [read, bind, Except.bind] at ran
        cases nextBranch : RustParserRecursive.alternatives policy input fuel branch.next with
        | error why => simp [nextBranch] at ran
        | ok remaining =>
          simp [nextBranch, pure, Except.pure] at ran
          subst out
          obtain ⟨_, parts⟩ := concats _ _ read
          obtain ⟨form, isBranch, exactBranch⟩ := concat_form parts
          obtain ⟨forms, later⟩ := tails _ _ nextBranch
          exact alt_form exactBranch isBranch later

private theorem boundary_free (expr : Expr) :
    (exprBoundary expr).hasAnchor = false ↔ RustParserAnchors.AnchorFree expr := by
  induction expr using Expr.rec
    (motive_2 := fun children =>
      Boundary.hasAnchorList (children.map exprBoundary) = false ↔
        ∀ child ∈ children, RustParserAnchors.AnchorFree child) with
  | empty span =>
    simp [exprBoundary, Boundary.hasAnchor, Boundary.hasAnchorList, RustParserAnchors.AnchorFree,
      RustParserAnchors.isAnchor, RustSourceCandidates.subexprs]
  | literal value span | charSet value span | anchorStart span | anchorEnd span =>
    simp [exprBoundary, Boundary.hasAnchor, RustParserAnchors.AnchorFree, RustParserAnchors.isAnchor,
      RustSourceCandidates.subexprs]
  | concat children span ih | alt children span ih =>
    simp only [exprBoundary, Boundary.hasAnchor, ih]
    simp [RustParserAnchors.AnchorFree, RustParserAnchors.isAnchor, RustSourceCandidates.subexprs]
    exact ⟨fun all node child known seen => all child known node seen,
      fun all child known node seen => all node child known seen⟩
  | «repeat» child lo hi span ih =>
    simp only [exprBoundary, Boundary.hasAnchor, ih]
    simp [RustParserAnchors.AnchorFree, RustParserAnchors.isAnchor, RustSourceCandidates.subexprs]
  | nil => simp [Boundary.hasAnchorList]
  | cons child children first later =>
    simp [Boundary.hasAnchorList, first, later]

private def boundaryPart (length : Nat) (part : Boundary × Nat) : Bool :=
  match part.1 with
  | .start => part.2 == 0
  | .finish => part.2 + 1 == length
  | _ => !part.1.hasAnchor

private theorem boundary_part (length index : Nat) (expr : Expr) :
    boundaryPart length (exprBoundary expr, index) = true ↔
      RustParserAnchors.PartAdmitted length (expr, index) := by
  have free := boundary_free expr
  cases expr <;> simp_all [boundaryPart, exprBoundary, RustParserAnchors.PartAdmitted]

private theorem zip_boundary (items : List Expr) (index : Nat) :
    (items.map exprBoundary).zipIdx index =
      (items.zipIdx index).map (fun item => (exprBoundary item.1, item.2)) := by
  induction items generalizing index with
  | nil => rfl
  | cons first rest ih => simp [List.zipIdx_cons, ih]

private theorem boundary_root (expr : Expr) (allowed : RustParserAnchors.Admitted expr) :
    (exprBoundary expr).atRoot = true := by
  have emptyAnchors := boundary_free expr
  cases expr with
  | empty span => simp [exprBoundary, Boundary.atRoot]
  | anchorStart span | anchorEnd span | literal value span | charSet value span =>
    simp [exprBoundary, Boundary.atRoot]
  | concat children span =>
    change ∀ item ∈ children.zipIdx, RustParserAnchors.PartAdmitted children.length item at allowed
    rw [exprBoundary, Boundary.atRoot]
    change ((children.map exprBoundary).zipIdx.all (boundaryPart (children.map exprBoundary).length)) = true
    rw [List.length_map, zip_boundary]
    apply List.all_eq_true.mpr
    intro item member
    obtain ⟨⟨child, index⟩, inside, rfl⟩ := List.mem_map.mp member
    exact (boundary_part children.length index child).mpr (allowed _ inside)
  | alt parts span =>
    have free := emptyAnchors.mpr allowed
    simpa [exprBoundary, Boundary.atRoot, Boundary.hasAnchor] using free
  | «repeat» body lo hi span =>
    have free := emptyAnchors.mpr allowed
    simpa [exprBoundary, Boundary.atRoot, Boundary.hasAnchor] using free

theorem whole_reads_form (policy : Policy) (input : String) (out : Parsed)
    (ran : RustParserAnchors.checkedWhole policy input = .ok out) :
    ∃ form resolved, form.spelling = input.toList ∧ form.boundary.atRoot = true ∧
      interpret policy form = .ok resolved ∧ out.expr.denote = resolved.denote (CharClass.test policy.alphabet) := by
  have ⟨_, anchorOkay, _⟩ := RustParserAnchors.checked_whole_contract policy input out ran
  unfold RustParserAnchors.checkedWhole RustParserRecursive.wholeRun at ran
  cases actual : RustParserRecursive.alternating policy input (6 * (input.toList.length + 1)) 0 with
  | error err => simp [actual, bind, Except.bind] at ran
  | ok result =>
    by_cases consumed : RustParserRecursive.nextChar input result.next = none
    · cases anchors : RustParserAnchors.validateAnchors result.expr with
      | some err => simp [actual, consumed, anchors, bind, pure, throw, Except.bind, Except.pure] at ran
      | none =>
        simp [actual, consumed, anchors, bind, pure, Except.bind, Except.pure] at ran
        subst out
        have derive := (phases_read_grammar policy input (6 * (input.toList.length + 1))).2.2.2
        obtain ⟨form, text, boundary, resolved, interpreted, meaning⟩ := derive 0 result actual
        exact ⟨form, resolved, text.whole consumed, boundary ▸ boundary_root _ anchorOkay, interpreted, meaning⟩
    · simp [actual, consumed, bind, throw, Except.bind] at ran

theorem parsed_language_contained (policy : Policy) (input : String) (out : Parsed)
    (ran : RustParserAnchors.checkedWhole policy input = .ok out) :
    ∀ word ∈ out.expr.denote, word ∈ RegexSourceLanguage.PatternLanguage policy input.toList := by
  obtain ⟨form, resolved, source, root, interpreted, exactMeaning⟩ := whole_reads_form policy input out ran
  intro word accepted
  exact ⟨form, resolved, source, root, interpreted, exactMeaning ▸ accepted⟩

theorem successful_parse_invariants (policy : Policy) (input : String) (out : Parsed)
    (wordPositive : 1 ≤ policy.wordMax) (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (ran : RustParserAnchors.checkedWhole policy input = .ok out) :
    out.next = input.toList.length ∧ AllSpans input out.expr ∧ SourceAdmissible policy.wordMax out.expr ∧
      ∀ word ∈ out.expr.denote, word ∈ RegexSourceLanguage.PatternLanguage policy input.toList :=
  ⟨(RustParserAnchors.checked_whole_contract _ _ _ ran).1, whole_spanned _ _ _ ran,
    whole_admitted policy input policy.wordMax wordPositive repeatFits out ran, parsed_language_contained _ _ _ ran⟩

theorem Reads.split_at_length {input : String} {start stop : Nat} {left right : List Char}
    (read : Reads input start (left ++ right) stop) :
    Reads input start left (start + left.length) ∧ Reads input (start + left.length) right stop := by
  obtain ⟨ending, source⟩ := read
  have suffix : input.toList.drop (start + left.length) = right ++ input.toList.drop stop := by
    rw [← List.drop_drop, source, List.append_assoc, List.drop_left]
  exact ⟨⟨rfl, by rw [source, suffix, List.append_assoc]⟩,
    ⟨by simpa [List.length_append, Nat.add_assoc] using ending, suffix⟩⟩

theorem Reads.leading {input : String} {start stop : Nat} {head : Char} {rest : List Char}
    (read : Reads input start (head :: rest) stop) :
    RustParserRecursive.nextChar input start = some head := by
  rw [nextChar_drop, read.2]
  rfl

private theorem class_token_head (token : RegexSourceLanguage.ClassToken) :
    ∃ ch rest, token.spelling = ch :: rest := by
  cases token with
  | raw ch => exact ⟨ch, [], rfl⟩
  | escaped code => exact ⟨'\\', [code], rfl⟩

private theorem class_token_complete (policy : Policy) (input : String) (first : Bool) (start stop : Nat)
    (token : RegexSourceLanguage.ClassToken) (tag : RegexSourceLanguage.Escape)
    (reading : Reads input start token.spelling stop) (meaning : token.meaning policy first = .ok tag) :
    RustParserClass.token input start = some (token, stop) ∧
      (first = false → RustParserRecursive.nextChar input start ≠ some ']') := by
  cases token with
  | raw ch =>
    have noSlash : ch ≠ '\\' := by
      intro slash
      simp [RegexSourceLanguage.ClassToken.meaning, slash] at meaning
    have lead := Reads.leading (show Reads input start [ch] stop from reading)
    obtain ⟨entry, observed, symbol⟩ := Option.map_eq_some_iff.mp lead
    have ending : stop = start + 1 := reading.1
    refine ⟨?_, ?_⟩
    · simp [RustParserClass.token, observed, symbol, noSlash, ending]
    · intro notFirst close
      have eq := Option.some.inj (lead.symm.trans close)
      simp [RegexSourceLanguage.ClassToken.meaning, eq, notFirst] at meaning
  | escaped code =>
    have readingTwo : Reads input start (['\\'] ++ [code]) stop := reading
    obtain ⟨slash, codeRead⟩ := readingTwo.split_at_length
    have slashLead := Reads.leading (show Reads input start ['\\'] (start + 1) from slash)
    have codeLead := Reads.leading (show Reads input (start + 1) [code] stop from codeRead)
    obtain ⟨entry, observed, symbol⟩ := Option.map_eq_some_iff.mp slashLead
    obtain ⟨following, next, picked⟩ := Option.map_eq_some_iff.mp codeLead
    have ending : stop = start + 2 := reading.1
    exact ⟨by simp [RustParserClass.token, RustParserStream.peekN, observed, next, symbol, picked, ending],
      by simp [slashLead]⟩

private def ClassRangeGuard (item : RegexSourceLanguage.ClassItem) (suffix : List Char) : Bool :=
  match item with
  | .unit _ => RegexSourceLanguage.startsRange suffix
  | .range .. => false

private theorem class_item_complete (policy : Policy) (input : String) (first : Bool) (start stop : Nat)
    (item : RegexSourceLanguage.ClassItem) (label : CharClass)
    (reading : Reads input start item.spelling stop) (meaning : item.meaning policy first = .ok label)
    (guard : ClassRangeGuard item (input.toList.drop stop) = false) :
    RustParserClass.readItem input start = some (item, stop) ∧
      (first = false → RustParserRecursive.nextChar input start ≠ some ']') := by
  cases item with
  | unit token =>
    unfold RegexSourceLanguage.ClassItem.meaning at meaning
    cases classified : token.meaning policy first with
    | error err => simp [classified, bind, Except.bind] at meaning
    | ok tag =>
      obtain ⟨recognized, noClose⟩ := class_token_complete policy input first start stop token tag reading classified
      have noRange : RustParserClass.canExtendRange input stop = false := by
        simpa only [class_range_lookahead, ClassRangeGuard] using guard
      exact ⟨by simp [RustParserClass.readItem, recognized, noRange], noClose⟩
  | range lo hi =>
    unfold RegexSourceLanguage.ClassItem.meaning at meaning
    cases lower : lo.meaning policy first with
    | error err => simp [lower, bind, Except.bind] at meaning
    | ok low =>
      cases upper : hi.meaning policy false with
      | error err => simp [lower, upper, bind, Except.bind] at meaning
      | ok high =>
        have readsRange : Reads input start (lo.spelling ++ (['-'] ++ hi.spelling)) stop := by
          simpa only [RegexSourceLanguage.ClassItem.spelling, List.append_assoc] using reading
        obtain ⟨left, remaining⟩ := readsRange.split_at_length
        obtain ⟨hyphen, right⟩ := remaining.split_at_length
        let middle := start + lo.spelling.length
        have tailAt : Reads input (middle + 1) hi.spelling stop := right
        obtain ⟨seenLeft, openClass⟩ := class_token_complete policy input first start middle lo low left lower
        obtain ⟨seenRight, notClosing⟩ := class_token_complete policy input false (middle + 1) stop hi high tailAt upper
        obtain ⟨letter, rest, spelled⟩ := class_token_head hi
        have seenLetter : RustParserRecursive.nextChar input (middle + 1) = some letter := by
          rw [spelled] at tailAt
          exact tailAt.leading
        have notBracket : letter ≠ ']' := fun closing => notClosing rfl (closing ▸ seenLetter)
        have pending : input.toList.drop middle = '-' :: letter :: (rest ++ input.toList.drop stop) := by
          simpa [spelled] using remaining.2
        have extendsRange : RustParserClass.canExtendRange input middle = true := by
          rw [class_range_lookahead, pending]
          simp [RegexSourceLanguage.startsRange, notBracket]
        exact ⟨by simp [RustParserClass.readItem, seenLeft, extendsRange, seenRight], openClass⟩

private theorem class_items_length (items : List RegexSourceLanguage.ClassItem) :
    items.length ≤ (items.flatMap RegexSourceLanguage.ClassItem.spelling).length := by
  induction items with
  | nil => simp
  | cons first rest ih =>
    have positive := List.length_pos_iff.mpr (item_spelling_nonempty first)
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem class_items_suffix (items : List RegexSourceLanguage.ClassItem) :
    2 ≤ (items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']']).length ∨
      items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']'] = [']'] := by
  have length := class_items_length items
  cases items with
  | nil => exact .inr rfl
  | cons first rest =>
    exact .inl (by simp only [List.length_append, List.length_singleton]; simp only [List.length_cons] at length; omega)

private theorem class_walk_complete (policy : Policy) (input : String) (origin : Nat)
    (items : List RegexSourceLanguage.ClassItem) (fuel start stop : Nat) (seen : Bool) (label : CharClass)
    (enough : items.length < fuel) (canClose : seen = true ∨ items ≠ [])
    (source : Reads input start (items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']']) stop)
    (meaning : RegexSourceLanguage.classItems policy (!seen) items = .ok label) :
    ∃ result, RustParserClass.walk policy input origin fuel seen start = .ok result ∧
      result.stop = stop ∧ result.entries.map Prod.fst = items := by
  induction items generalizing fuel start seen label with
  | nil =>
    have seenAny := canClose.resolve_right (by simp)
    subst seen
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have charRead : Reads input start [']'] stop := source
      obtain ⟨entry, read, closing⟩ := Option.map_eq_some_iff.mp charRead.leading
      have ending : stop = start + 1 := charRead.1
      exact ⟨⟨[], stop⟩, by simp [RustParserClass.walk, read, closing, ending], rfl, rfl⟩
  | cons item items ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have textCombined : Reads input start
          (item.spelling ++ (items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']'])) stop := by
        simpa only [List.flatMap_cons, List.append_assoc] using source
      obtain ⟨part, rest⟩ := textCombined.split_at_length
      let middle := start + item.spelling.length
      have grammarGuard : ClassRangeGuard item (items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']']) = false := by
        by_contra fails
        have yes := Bool.eq_true_of_ne_false fails
        cases item with
        | unit token =>
          change RegexSourceLanguage.startsRange _ = true at yes
          simp [RegexSourceLanguage.classItems, yes, bind, throw, Except.bind] at meaning
        | range lo hi => contradiction
      have permit : ClassRangeGuard item (input.toList.drop middle) = false := by
        rw [rest.2]
        cases item with
        | unit token =>
          change RegexSourceLanguage.startsRange (_ ++ _) = false
          rw [range_prefix _ _ (class_items_suffix items)]
          exact grammarGuard
        | range lo hi => rfl
      have unrolled : (do
          let current ← item.meaning policy (!seen)
          let remainder ← RegexSourceLanguage.classItems policy false items
          pure (current.union remainder)) = .ok label := by
        cases item with
        | unit token =>
          change RegexSourceLanguage.startsRange _ = false at grammarGuard
          simpa [RegexSourceLanguage.classItems, grammarGuard] using meaning
        | range lo hi => simpa [RegexSourceLanguage.classItems] using meaning
      cases measured : item.meaning policy (!seen) with
      | error err => simp [measured, bind, Except.bind] at unrolled
      | ok current =>
        cases accepted : RegexSourceLanguage.classItems policy false items with
        | error err => simp [measured, accepted, bind, Except.bind] at unrolled
        | ok remainder =>
          obtain ⟨parsed, doesNotClose⟩ := class_item_complete policy input (!seen) start middle item current
            part measured permit
          obtain ⟨ch, trailing, written⟩ : ∃ ch trailing, item.spelling = ch :: trailing := by
            cases spelling : item.spelling with
            | nil => exact False.elim (item_spelling_nonempty item spelling)
            | cons ch trailing => exact ⟨ch, trailing, rfl⟩
          have observed := Reads.leading (written ▸ part)
          obtain ⟨entry, peeked, symbol⟩ := Option.map_eq_some_iff.mp observed
          have openClass : (seen && entry.character == ']') = false := by
            by_contra early
            have both : seen = true ∧ entry.character = ']' := by
              simpa using Bool.eq_true_of_ne_false early
            have notClosing := doesNotClose (by simp [both.1])
            exact notClosing (both.2 ▸ observed_at peeked)
          have enoughTail : items.length < fuel := by simp at enough; omega
          obtain ⟨later, tailRead, stopped, matchItems⟩ := ih fuel middle true remainder enoughTail
            (.inl rfl) rest accepted
          exact ⟨⟨(item, current) :: later.entries, later.stop⟩,
            by simp [RustParserClass.walk, peeked, openClass, parsed, measured, tailRead, Except.map],
            stopped, by simp [matchItems]⟩

private theorem reads_length {input : String} {start stop : Nat} {source : List Char}
    (complete : Reads input start source stop) (inside : start ≤ input.toList.length) :
    stop ≤ input.toList.length := by
  have sizes := congrArg List.length complete.2
  simp only [List.length_drop, List.length_append] at sizes
  have ending := complete.1
  omega

private theorem class_complete (policy : Policy) (input : String) (start stop : Nat) (negated : Bool)
    (items : List RegexSourceLanguage.ClassItem) (label : CharClass)
    (source : Reads input start (Form.bracket negated items).spelling stop)
    (meaning : RegexSourceLanguage.bracket policy negated items = .ok label) :
    ∃ result, RustParserRecursive.classNode policy input start = .ok result ∧
      result.next = stop ∧ result.expr.denote = (PublicAst.atom label).denote (CharClass.test policy.alphabet) := by
  have shape := source
  rw [Form.spelling] at shape
  have combined : Reads input start (['['] ++ ((if negated then ['^'] else []) ++
      (items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']']))) stop := by
    simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using shape
  obtain ⟨opening, right⟩ := combined.split_at_length
  obtain ⟨negation, body⟩ := right.split_at_length
  have initial := opening.leading
  have interior : start + 1 ≤ input.toList.length := peek_in_range input initial
  have nonempty : items ≠ [] := by
    intro none
    simp [RegexSourceLanguage.bracket, none] at meaning
  have caretExact : RustParserClass.startsNegated input start = negated := by
    change (RustParserRecursive.nextChar input (start + 1) == some '^') = negated
    cases yes : negated with
    | true =>
      rw [yes] at negation
      have witnessed : Reads input (start + 1) ['^'] (start + 2) := negation
      simp [witnessed.leading]
    | false =>
      have allowed : (items.flatMap RegexSourceLanguage.ClassItem.spelling).head? ≠ some '^' := by
        intro seencaret
        simp [RegexSourceLanguage.bracket, yes, seencaret, List.isEmpty_iff, nonempty] at meaning
      have beyondOpen : Reads input (start + 1)
          (items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']']) stop := by
        simpa [yes] using right
      rw [nextChar_drop, beyondOpen.2]
      cases head : (items.flatMap RegexSourceLanguage.ClassItem.spelling).head? with
      | none => simp [List.head?_append, head]
      | some ch => simpa [List.head?_append, head] using allowed
  have baseAt : start + 1 + (if negated then ['^'] else []).length =
      start + (if negated then 2 else 1) := by cases negated <;> rfl
  change Reads input (start + 1 + (if negated then ['^'] else []).length) _ stop at body
  rw [baseAt] at body
  have inside : start + (if negated then 2 else 1) ≤ input.toList.length := by
    cases yes : negated with
    | false => simpa [yes] using interior
    | true =>
      rw [yes] at negation
      have witnessed : Reads input (start + 1) ['^'] (start + 2) := negation
      have room := peek_in_range input witnessed.leading
      simp only [ite_true]
      omega
  have toEnd := reads_length body inside
  have enough : items.length < input.toList.length + 1 := by
    have count := class_items_length items
    have ending := body.1
    simp only [List.length_append, List.length_singleton] at ending
    omega
  have textLabel : ∃ set, RegexSourceLanguage.classItems policy true items = .ok set := by
    unfold RegexSourceLanguage.bracket at meaning
    split at meaning
    · contradiction
    · split at meaning
      · contradiction
      · cases result : RegexSourceLanguage.classItems policy true items with
        | error reason => simp [result, Except.map] at meaning
        | ok set => exact ⟨set, rfl⟩
  obtain ⟨set, parsed⟩ := textLabel
  obtain ⟨walk, trace, stopped, itemMatch⟩ := class_walk_complete policy input start items
    (input.toList.length + 1) _ stop false set enough (.inr nonempty) body parsed
  let ranges := RustParserClass.finish policy negated walk.entries
  have classified : RustParserClass.parseClass policy input start = .ok (ranges, stop) := by
    simp [RustParserClass.parseClass, caretExact, trace, stopped, ranges, bind, pure, Except.bind, Except.pure]
  have exactTrace := RustParserClass.walk_trace policy input start (input.toList.length + 1) false _ walk trace
  have listMeaning := (class_trace_grammar exactTrace).2
  rw [itemMatch] at listMeaning
  have sameSet : set = classMeaning walk.entries := Except.ok.inj (parsed.symm.trans listMeaning)
  have labelShape : label = if negated then set.complement else set := by
    unfold RegexSourceLanguage.bracket at meaning
    split at meaning
    · contradiction
    · split at meaning
      · contradiction
      · simp [parsed, Except.map] at meaning
        exact meaning.symm
  have pointwise (letter : Scalar) : RustIntervals.test ranges letter = label.test policy.alphabet letter := by
    have good := RustParserClass.finish_contract policy negated walk.entries (RustParserClass.trace_fits exactTrace)
    rw [labelShape, sameSet, ← class_set_meaning policy.alphabet letter walk.entries negated]
    exact good.2 letter
  unfold RustParserRecursive.classNode
  split
  · rename_i result no
    rw [classified] at no
    contradiction
  next actual endAt succeeded =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (succeeded.symm.trans classified))
    exact ⟨_, rfl, rfl, denote_same_atom policy.alphabet _ _ label pointwise⟩

private theorem numeral_keeps_accumulator (chars : List Char) (accumulator : Nat) :
    accumulator ≤ RustParserNumber.numeral accumulator chars := by
  induction chars generalizing accumulator with
  | nil => rfl
  | cons ch rest ih =>
    have one : accumulator ≤ RustParserNumber.appendDigit accumulator ch := by
      unfold RustParserNumber.appendDigit
      omega
    exact one.trans (ih _)

private theorem numeral_prefix_le (chars : List Char) (count : Nat) :
    RustParserNumber.numeral 0 (chars.take count) ≤ RustParserNumber.numeral 0 chars := by
  have split := List.take_append_drop count chars
  conv_rhs => rw [← split]
  simp only [RustParserNumber.numeral, List.foldl_append]
  exact numeral_keeps_accumulator _ _

private theorem digit_prefix_grammar (digits rest : List Char)
    (allowed : digits.all (fun ch => '0' ≤ ch && ch ≤ '9') = true)
    (stop : (rest.head?.map RustParserNumber.digit).getD none = none) :
    RustParserNumber.digits (digits ++ rest) = digits := by
  induction digits with
  | nil =>
    cases rest with
    | nil => rfl
    | cons first tail =>
      change RustParserNumber.digit first = none at stop
      simp [RustParserNumber.digits, stop]
  | cons first tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at allowed
    have digit : RustParserNumber.digit first = some (first.toNat - '0'.toNat) := by
      simp [RustParserNumber.digit, allowed.1]
    have more := ih allowed.2
    change (first :: (tail ++ rest)).takeWhile (fun ch => (RustParserNumber.digit ch).isSome) = first :: tail
    simpa [digit, RustParserNumber.digits] using congrArg (List.cons first) more

private theorem local_number_complete (policy : Policy) (input : String) (start stop : Nat)
    (digits : List Char) (value : Option Nat) (source : Reads input start digits stop)
    (meaning : NumberSpelling policy digits value)
    (delimiter : ((RustParserRecursive.nextChar input stop).map RustParserNumber.digit).getD none = none) :
    RustParserRepeat.localNumber policy input start = .ok (value, stop) := by
  have admissible : digits.all (fun ch => '0' ≤ ch && ch ≤ '9') = true ∧
      RustParserNumber.numeral 0 digits ≤ policy.wordMax ∧
      value = if digits.isEmpty then none else some (RustParserNumber.numeral 0 digits) := by
    cases value with
    | none =>
      change digits = [] at meaning
      subst digits
      simp [RustParserNumber.numeral]
    | some count =>
      change RegexSourceLanguage.decimal policy digits = .ok count at meaning
      unfold RegexSourceLanguage.decimal at meaning
      split at meaning
      · contradiction
      next permitted =>
        obtain ⟨nonempty, valid⟩ : digits.isEmpty = false ∧ digits.all (fun ch => '0' ≤ ch && ch ≤ '9') = true := by
          simpa [Bool.or_eq_true] using permitted
        have folded : digits.foldl (fun prior d => 10 * prior + (d.toNat - '0'.toNat)) 0 =
            RustParserNumber.numeral 0 digits := by
          simp only [RustParserNumber.numeral]
          congr 1
          funext prior d
          simp only [RustParserNumber.appendDigit, Nat.mul_comm]
        rw [folded] at meaning
        dsimp only at meaning
        split at meaning
        · exact ⟨valid, by assumption, by simp [nonempty, (Except.ok.inj meaning).symm]⟩
        · contradiction
  obtain ⟨digitsAllowed, inWord, count⟩ := admissible
  have readExactly : RustParserNumber.digits (input.toList.drop start) = digits := by
    rw [source.2]
    apply digit_prefix_grammar _ _ digitsAllowed
    simpa only [nextChar_drop] using delimiter
  have actual := RustParserNumber.scan_exact policy.wordMax 0 (input.toList.drop start) (Nat.zero_le _)
  unfold RustParserRepeat.localNumber RustParserNumber.parseNumber
  cases found : RustParserNumber.scan policy.wordMax 0 (input.toList.drop start) with
  | error atDigit =>
    rw [found] at actual
    rw [readExactly] at actual
    exact False.elim ((Nat.not_lt_of_ge <| (numeral_prefix_le digits (atDigit + 1)).trans inWord) actual.2.2)
  | ok pair =>
    obtain ⟨length, observed⟩ := pair
    rw [found] at actual
    rw [readExactly] at actual
    obtain ⟨rfl, rfl, _⟩ := actual
    simp only [Except.mapError, count, source.1]
    cases digits with
    | nil => rfl
    | cons first more => simp

private theorem digit_stops_at_brace (input : String) (cursor : Nat)
    (read : RustParserRecursive.nextChar input cursor = some '}') :
    ((RustParserRecursive.nextChar input cursor).map RustParserNumber.digit).getD none = none := by
  rw [read]
  decide +kernel

private theorem digit_stops_at_comma (input : String) (cursor : Nat)
    (read : RustParserRecursive.nextChar input cursor = some ',') :
    ((RustParserRecursive.nextChar input cursor).map RustParserNumber.digit).getD none = none := by
  rw [read]
  decide +kernel

private theorem peek_character {input : String} {cursor : Nat} {ch : Char}
    (seen : RustParserRecursive.nextChar input cursor = some ch) :
    (RustParserStream.peek input cursor).map RustParserStream.Entry.character = some ch := seen

private theorem close_braces_complete (policy : Policy) (input : String) (start close lo : Nat) (hi : Option Nat)
    (result : Nat × Option Nat) (closing : RustParserRecursive.nextChar input close = some '}')
    (bounded : RegexSourceLanguage.enforceRepeat policy lo hi = .ok result) :
    RustParserRepeat.closeBraces policy input start close lo hi =
      .ok ⟨result.1, result.2, close + 1, true⟩ := by
  simp [RustParserRepeat.closeBraces, peek_character closing, bounded]

private theorem quantifier_complete (policy : Policy) (input : String) (start stop : Nat) (q : Quantifier)
    (bound : Nat × Option Nat) (source : Reads input start q.spelling stop)
    (admitted : q.bounds policy = .ok bound) :
    ∃ explicit, RustParserRepeat.quantifier policy input start =
      .ok (some ⟨bound.1, bound.2, stop, explicit⟩) := by
  cases q with
  | star | plus | optional =>
    rw [Quantifier.spelling] at source
    have lead := source.leading
    obtain rfl := (Except.ok.inj admitted).symm
    refine ⟨false, ?_⟩
    simp [RustParserRepeat.quantifier, peek_character lead, source.1]
  | exact digits =>
    rw [Quantifier.spelling] at source
    change Reads input start (['{'] ++ (digits ++ ['}'])) stop at source
    obtain ⟨opening, tail⟩ := source.split_at_length
    obtain ⟨digitRead, closing⟩ := tail.split_at_length
    have ending : stop = start + 1 + digits.length + 1 := closing.1
    have brace : RustParserRecursive.nextChar input (start + 1 + digits.length) = some '}' := closing.leading
    unfold Quantifier.bounds at admitted
    cases low : RegexSourceLanguage.decimal policy digits with
    | error reason => simp [low, bind, Except.bind] at admitted
    | ok lo =>
      have minRead := local_number_complete policy input (start + 1) (start + 1 + digits.length)
        digits (some lo) digitRead low (digit_stops_at_brace input _ brace)
      simp only [low, bind, Except.bind] at admitted
      have endRead := close_braces_complete policy input start _ lo (some lo) bound brace admitted
      exact ⟨true, by simp [RustParserRepeat.quantifier, peek_character opening.leading, RustParserRepeat.parseBraces,
        minRead, peek_character brace, endRead, ending, bind, Except.bind, Except.map]⟩
  | atLeast digits =>
    rw [Quantifier.spelling] at source
    change Reads input start (['{'] ++ (digits ++ ([','] ++ ['}']))) stop at source
    obtain ⟨opening, tail⟩ := source.split_at_length
    obtain ⟨digitRead, endText⟩ := tail.split_at_length
    obtain ⟨comma, closing⟩ := endText.split_at_length
    let middle := start + 1 + digits.length
    have commaAt : RustParserRecursive.nextChar input middle = some ',' := comma.leading
    have brace : RustParserRecursive.nextChar input (middle + 1) = some '}' := closing.leading
    have ending : stop = middle + 1 + 1 := closing.1
    unfold Quantifier.bounds at admitted
    cases low : RegexSourceLanguage.decimal policy digits with
    | error reason => simp [low, bind, Except.bind] at admitted
    | ok lo =>
      have minRead := local_number_complete policy input (start + 1) middle digits (some lo) digitRead low
        (digit_stops_at_comma input _ comma.leading)
      have maxRead := local_number_complete policy input (middle + 1) (middle + 1) [] none
        (Reads.empty input _) rfl (digit_stops_at_brace input _ brace)
      simp only [low, bind, Except.bind] at admitted
      have endRead := close_braces_complete policy input start _ lo none bound brace admitted
      exact ⟨true, by simp [RustParserRepeat.quantifier, peek_character opening.leading, RustParserRepeat.parseBraces,
        minRead, peek_character commaAt, maxRead, endRead, ending, bind, Except.bind, Except.map]⟩
  | between lower upper =>
    have layout : Reads input start (['{'] ++ (lower ++ ([','] ++ (upper ++ ['}'])))) stop := by
      simpa only [Quantifier.spelling, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using source
    obtain ⟨opening, tail⟩ := layout.split_at_length
    obtain ⟨lowerRead, endText⟩ := tail.split_at_length
    obtain ⟨comma, upperText⟩ := endText.split_at_length
    obtain ⟨upperRead, closing⟩ := upperText.split_at_length
    let middle := start + 1 + lower.length
    let afterUpper := middle + 1 + upper.length
    have commaAt : RustParserRecursive.nextChar input middle = some ',' := comma.leading
    have brace : RustParserRecursive.nextChar input afterUpper = some '}' := closing.leading
    have ending : stop = afterUpper + 1 := closing.1
    unfold Quantifier.bounds at admitted
    cases low : RegexSourceLanguage.decimal policy lower with
    | error reason => simp [low, bind, Except.bind] at admitted
    | ok lo =>
      simp only [low, bind, Except.bind] at admitted
      cases high : RegexSourceLanguage.decimal policy upper with
      | error reason => simp [high] at admitted
      | ok hi =>
        have minRead := local_number_complete policy input (start + 1) middle lower (some lo) lowerRead low
          (digit_stops_at_comma input _ comma.leading)
        have maxRead := local_number_complete policy input (middle + 1) afterUpper upper (some hi) upperRead high
          (digit_stops_at_brace input _ brace)
        simp only [high] at admitted
        have endRead := close_braces_complete policy input start _ lo (some hi) bound brace admitted
        exact ⟨true, by simp [RustParserRepeat.quantifier, peek_character opening.leading, RustParserRepeat.parseBraces,
          minRead, peek_character commaAt, maxRead, endRead, ending, bind, Except.bind, Except.map]⟩

private theorem interpret_repeat (policy : Policy) (body : Form) (q : Quantifier)
    (resolved : PublicAst CharClass) (parsed : interpret policy (.repeat body q) = .ok resolved) :
    body.atom = true ∧ ∃ base bounds,
      interpret policy body = .ok base ∧ q.bounds policy = .ok bounds ∧
        resolved = .repeat base bounds.1 bounds.2 := by
  unfold interpret at parsed
  by_cases isAtom : body.atom = true
  · simp only [isAtom, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind] at parsed
    cases bodyRead : interpret policy body with
    | error why => simp [bodyRead] at parsed
    | ok base =>
      cases counts : q.bounds policy with
      | error why => simp [bodyRead, counts] at parsed
      | ok bounds => exact ⟨isAtom, base, bounds, rfl, rfl, by simpa [bodyRead, counts, pure, Except.pure] using parsed.symm⟩
  · have noAtom := Bool.eq_false_iff.mpr isAtom
    simp [noAtom, bind, throw, Except.bind] at parsed

private theorem interpret_concat (policy : Policy) (items : List Form) (resolved : PublicAst CharClass)
    (parsed : interpret policy (.concat items) = .ok resolved) :
    items.length ≠ 1 ∧ items.all Form.piece = true ∧
      ∃ children, interpretList policy items = .ok children ∧ resolved = .concat children := by
  unfold interpret at parsed
  split at parsed
  · simp [bind, throw, Except.bind] at parsed
  next admitted =>
    have both : items.length ≠ 1 ∧ items.all Form.piece = true := by
      simpa [Bool.or_eq_true] using admitted
    cases part : interpretList policy items with
    | error why => simp [part, bind, Except.bind] at parsed
    | ok children =>
      exact ⟨both.1, both.2, children, rfl, by simpa [part, bind, pure, Except.bind, Except.pure] using parsed.symm⟩

private theorem interpret_alt (policy : Policy) (items : List Form) (resolved : PublicAst CharClass)
    (parsed : interpret policy (.alt items) = .ok resolved) :
    2 ≤ items.length ∧ items.all Form.branch = true ∧
      ∃ children, interpretList policy items = .ok children ∧ resolved = .alt children := by
  unfold interpret at parsed
  split at parsed
  · simp [bind, throw, Except.bind] at parsed
  next admitted =>
    have both : 2 ≤ items.length ∧ items.all Form.branch = true := by
      simpa [Bool.or_eq_true, Nat.not_lt] using admitted
    cases parts : interpretList policy items with
    | error why => simp [parts, bind, Except.bind] at parsed
    | ok children =>
      exact ⟨both.1, both.2, children, rfl, by simpa [parts, bind, pure, Except.bind, Except.pure] using parsed.symm⟩

private theorem interpret_list_cons (policy : Policy) (first : Form) (items : List Form)
    (resolved : List (PublicAst CharClass)) (parsed : interpretList policy (first :: items) = .ok resolved) :
    ∃ head rest, interpret policy first = .ok head ∧ interpretList policy items = .ok rest ∧ resolved = head :: rest := by
  rw [interpretList] at parsed
  cases part : interpret policy first with
  | error why => simp [part, bind, Except.bind] at parsed
  | ok head =>
    cases parts : interpretList policy items with
    | error why => simp [part, parts, bind, Except.bind] at parsed
    | ok rest =>
      exact ⟨head, rest, rfl, rfl, by simpa [part, parts, bind, pure, Except.bind, Except.pure] using parsed.symm⟩

private def NoPostfix (next : Option Char) : Prop :=
    next ≠ some '*' ∧ next ≠ some '+' ∧ next ≠ some '?' ∧ next ≠ some '{'

private theorem no_postfix (policy : Policy) (input : String) (cursor : Nat)
    (guard : NoPostfix (RustParserRecursive.nextChar input cursor)) :
    RustParserRepeat.quantifier policy input cursor = .ok none ∧ RustParserRepeat.suffix input cursor = none := by
  obtain ⟨star, plus, optional, braces⟩ := guard
  exact ⟨by unfold RustParserRepeat.quantifier; split <;> first | contradiction | rfl,
    by unfold RustParserRepeat.suffix; split <;> first | contradiction | rfl⟩

private theorem repetition_from_grammar (policy : Policy) (input : String) (middle stop : Nat)
    (actual : Expr) (base : PublicAst CharClass) (q : Quantifier) (bounds : Nat × Option Nat)
    (same : actual.denote = base.denote (CharClass.test policy.alphabet))
    (spelled : Reads input middle q.spelling stop) (allowed : q.bounds policy = .ok bounds)
    (tail : NoPostfix (RustParserRecursive.nextChar input stop)) :
    ∃ result, RustParserRepeat.parseRepeat policy input actual middle = .ok (result, stop) ∧
      result.denote = (PublicAst.repeat base bounds.1 bounds.2).denote (CharClass.test policy.alphabet) ∧
      exprBoundary result = .nested (exprBoundary actual).hasAnchor := by
  obtain ⟨explicit, recognized⟩ := quantifier_complete policy input middle stop q bounds spelled allowed
  refine ⟨RustParserRepeat.repeated input actual ⟨bounds.1, bounds.2, stop, explicit⟩, ?_, ?_, by
    simp [RustParserRepeat.repeated, exprBoundary]⟩
  · simp [RustParserRepeat.parseRepeat, recognized, (no_postfix policy input stop tail).2, bind, pure,
      Except.bind, Except.pure]
  · cases upper : bounds.2 <;> simp [RustParserRepeat.repeated, Expr.denote, PublicAst.denote, same]

private def AtomHead (ch : Char) : Prop := NoPostfix (some ch) ∧ ch ≠ '|' ∧ ch ≠ ')'

private theorem raw_guards (policy : Policy) (ch : Char) (result : PublicAst CharClass)
    (accepted : interpret policy (.raw ch) = .ok result) :
    RegexSourceLanguage.ordinary ch = true ∧ RegexSourceLanguage.acceptsChar policy ch = true ∧
      result = .atom (RegexRel.literal ch.toNat) := by
  by_cases ordinary : RegexSourceLanguage.ordinary ch = true
  · by_cases inAlphabet : RegexSourceLanguage.acceptsChar policy ch = true
    · exact ⟨ordinary, inAlphabet, by simpa [interpret, ordinary, RegexSourceLanguage.resolveEscape,
        inAlphabet, Except.map] using accepted.symm⟩
    · simp [interpret, ordinary, RegexSourceLanguage.resolveEscape, inAlphabet, Except.map] at accepted
  · simp [interpret, Bool.eq_false_iff.mpr ordinary] at accepted

private theorem atom_spelling_head (policy : Policy) (form : Form) (meaning : PublicAst CharClass)
    (isAtom : form.atom = true) (parsed : interpret policy form = .ok meaning) :
    ∃ ch rest, form.spelling = ch :: rest ∧ AtomHead ch := by
  cases form with
  | raw ch =>
    have plain := (raw_guards policy ch meaning parsed).1
    simp [RegexSourceLanguage.ordinary] at plain
    refine ⟨ch, [], by rw [Form.spelling], ?_⟩
    simp only [AtomHead, NoPostfix, ne_eq, Option.some.injEq]
    tauto
  | escaped code => exact ⟨'\\', [code], by rw [Form.spelling], by unfold AtomHead NoPostfix; decide +kernel⟩
  | dot => exact ⟨'.', [], by rw [Form.spelling], by unfold AtomHead NoPostfix; decide +kernel⟩
  | bracket negated items =>
    exact ⟨'[', (if negated then ['^'] else []) ++ items.flatMap RegexSourceLanguage.ClassItem.spelling ++ [']'],
      by simp [Form.spelling], by unfold AtomHead NoPostfix; decide +kernel⟩
  | startAnchor => exact ⟨'^', [], by rw [Form.spelling], by unfold AtomHead NoPostfix; decide +kernel⟩
  | endAnchor => exact ⟨'$', [], by rw [Form.spelling], by unfold AtomHead NoPostfix; decide +kernel⟩
  | group body =>
    exact ⟨'(', body.spelling ++ [')'], by simp [Form.spelling, List.cons_append],
      by unfold AtomHead NoPostfix; decide +kernel⟩
  | «repeat» body quantifier => contradiction
  | concat items => contradiction
  | alt items => contradiction

private theorem piece_spelling_head (policy : Policy) (form : Form) (meaning : PublicAst CharClass)
    (isPiece : form.piece = true) (parsed : interpret policy form = .ok meaning) :
    ∃ ch rest, form.spelling = ch :: rest ∧ AtomHead ch := by
  by_cases isAtom : form.atom = true
  · exact atom_spelling_head policy form meaning isAtom parsed
  · cases form <;> try (solve | contradiction | simp [Form.atom] at isAtom)
    rename_i body q
    obtain ⟨bodyAtom, resolved, _, bodyParse, _, _⟩ := interpret_repeat policy body q meaning parsed
    obtain ⟨ch, rest, text, head⟩ := atom_spelling_head policy body resolved bodyAtom bodyParse
    exact ⟨ch, rest ++ q.spelling, by simp [Form.spelling, text], head⟩

private theorem branch_spelling_head (policy : Policy) (form : Form) (meaning : PublicAst CharClass)
    (isBranch : form.branch = true) (parsed : interpret policy form = .ok meaning) :
    form.spelling = [] ∨ ∃ ch rest, form.spelling = ch :: rest ∧ AtomHead ch := by
  by_cases isPiece : form.piece = true
  · exact .inr (piece_spelling_head policy form meaning isPiece parsed)
  · cases form <;> try (solve | contradiction | simp [Form.piece] at isPiece)
    rename_i items
    obtain ⟨_, allowed, resolved, allParsed, _⟩ := interpret_concat policy items meaning parsed
    cases items with
    | nil => exact .inl (by simp [Form.spelling])
    | cons first rest =>
      obtain ⟨head, _, firstRead, _, _⟩ := interpret_list_cons policy first rest resolved allParsed
      have isPiece : first.piece = true := (List.all_eq_true.mp allowed) first (by simp)
      obtain ⟨ch, trail, text, permit⟩ := piece_spelling_head policy first head isPiece firstRead
      exact .inr ⟨ch, trail ++ rest.flatMap Form.spelling, by simp [Form.spelling, text], permit⟩

private theorem form_no_prefix_quantifier (policy : Policy) (form : Form) (meaning : PublicAst CharClass)
    (parsed : interpret policy form = .ok meaning) : form.spelling.head? ≠ some '?' := by
  by_cases isBranch : form.branch = true
  · rcases branch_spelling_head policy form meaning isBranch parsed with empty | ⟨ch, rest, text, permitted⟩
    · simp [empty]
    · simpa [text] using permitted.1.2.2.1
  · cases form <;> try (solve | simp [Form.branch] at isBranch)
    rename_i branches
    obtain ⟨enough, allowed, resolved, parsedList, _⟩ := interpret_alt policy branches meaning parsed
    cases branches with
    | nil => simp at enough
    | cons first rest =>
      cases rest with
      | nil => simp at enough
      | cons second later =>
        obtain ⟨head, _, headParsed, _, _⟩ :=
          interpret_list_cons policy first (second :: later) resolved parsedList
        have isBranch : first.branch = true := (List.all_eq_true.mp allowed) first (by simp)
        rcases branch_spelling_head policy first head isBranch headParsed with empty | ⟨ch, tail, text, permitted⟩
        · simp [Form.spelling, empty]
        · simpa [Form.spelling, text] using permitted.1.2.2.1

private theorem atom_other (policy : Policy) (input : String) (fuel cursor : Nat) (ch : Char)
    (seen : RustParserRecursive.nextChar input cursor = some ch) (notGroup : ch ≠ '(') :
    RustParserRecursive.atom policy input (fuel + 1) cursor = RustParserRecursive.leafNode policy input cursor ch := by
  rw [RustParserRecursive.atom, seen]
  split
  · contradiction
  · rename_i same
    exact False.elim (notGroup (Option.some.inj same))
  · rename_i same
    rw [← Option.some.inj same]

private theorem raw_leaf_complete (policy : Policy) (input : String) (cursor : Nat) (ch : Char)
    (plain : RegexSourceLanguage.ordinary ch = true) (admitted : RegexSourceLanguage.acceptsChar policy ch = true) :
    RustParserRecursive.leafNode policy input cursor ch = .ok
      ⟨.literal (RustDebugChar.ofChar ch) (RustParserStream.sourceSpan input cursor (cursor + 1)), cursor + 1⟩ := by
  simp [RegexSourceLanguage.ordinary] at plain
  unfold RustParserRecursive.leafNode
  split
  all_goals try simp_all

private theorem escaped_complete (policy : Policy) (input : String) (start stop : Nat) (code : Char)
    (resolved : PublicAst CharClass) (reading : Reads input start (Form.escaped code).spelling stop)
    (parsed : interpret policy (.escaped code) = .ok resolved) :
    ∃ answer, RustParserRecursive.escapeNode policy input start = .ok answer ∧
      answer.next = stop ∧ answer.expr.denote = resolved.denote (CharClass.test policy.alphabet) := by
  have text : Reads input start (['\\'] ++ [code]) stop := by simpa [Form.spelling] using reading
  obtain ⟨_, escapeText⟩ := text.split_at_length
  have codeHere : RustParserRecursive.nextChar input (start + 1) = some code := escapeText.leading
  obtain ⟨entry, observed, symbol⟩ := Option.map_eq_some_iff.mp codeHere
  have ending : stop = start + 2 := text.1
  let span := RustParserStream.sourceSpan input (start + 1 - 1) (start + 1 + 1)
  have finish (leaf : RegexSourceLanguage.Escape) (declared : RegexSourceLanguage.escape false code = .ok leaf)
      (raw : RustParserLeaves.parseEscape policy false input (start + 1) = .ok ⟨leaf, span, stop⟩) :
      ∃ answer, RustParserRecursive.escapeNode policy input start = .ok answer ∧
        answer.next = stop ∧ answer.expr.denote = resolved.denote (CharClass.test policy.alphabet) := by
    unfold RustParserRecursive.escapeNode
    split
    · rename_i reason failure
      rw [raw] at failure
      contradiction
    next value interval next success =>
      have same := Except.ok.inj (success.symm.trans raw)
      cases same
      simp only [interpret, declared, bind, Except.bind] at parsed
      by_cases allowed : RegexSourceLanguage.acceptsChar policy value = true
      · have result : resolved = .atom (RegexRel.literal value.toNat) := by
          simpa [RegexSourceLanguage.resolveEscape, allowed, Except.map] using parsed.symm
        subst resolved
        exact ⟨_, rfl, rfl, literal_denote policy value _ allowed⟩
      · simp [RegexSourceLanguage.resolveEscape, allowed, Except.map] at parsed
    next set interval next success =>
      have same := Except.ok.inj (success.symm.trans raw)
      cases same
      have result : resolved = .atom set := by
        simpa [interpret, declared, RegexSourceLanguage.resolveEscape, bind, Except.bind, Except.map] using parsed.symm
      have encodable := RustParserLeaves.escape_set_fits false code set declared
      exact ⟨_, rfl, rfl, result ▸ denote_same_atom policy.alphabet _ _ set
        (RustCharsetAlphabet.encode_class_correct _ _ encodable).2.2⟩
  cases classified : RegexSourceLanguage.escape false code with
  | error why => simp [interpret, classified, bind, Except.bind] at parsed
  | ok tag =>
    cases tag with
    | literal ch =>
      by_cases allowed : RegexSourceLanguage.acceptsChar policy ch = true
      · exact finish _ classified (by simp [RustParserLeaves.parseEscape, observed, symbol, classified,
          RustParserLeaves.literal, allowed, ending, span])
      · simp [interpret, classified, RegexSourceLanguage.resolveEscape, allowed, bind, Except.bind, Except.map] at parsed
    | charSet set =>
      exact finish _ classified (by simp [RustParserLeaves.parseEscape, observed, symbol, classified, ending, span])

private theorem class_node_boundary {policy : Policy} {input : String} {start : Nat} {out : Parsed}
    (read : RustParserRecursive.classNode policy input start = .ok out) : exprBoundary out.expr = .plain := by
  unfold RustParserRecursive.classNode at read
  split at read
  · contradiction
  · obtain rfl := (Except.ok.inj read).symm
    simp [exprBoundary]

private theorem escape_node_boundary {policy : Policy} {input : String} {start : Nat} {out : Parsed}
    (read : RustParserRecursive.escapeNode policy input start = .ok out) : exprBoundary out.expr = .plain := by
  unfold RustParserRecursive.escapeNode at read
  split at read
  · contradiction
  · obtain rfl := (Except.ok.inj read).symm
    simp [exprBoundary]
  · obtain rfl := (Except.ok.inj read).symm
    simp [exprBoundary]

private def Realizes (policy : Policy) (expr : Expr) (form : Form) (meaning : PublicAst CharClass) : Prop :=
  expr.denote = meaning.denote (CharClass.test policy.alphabet) ∧ exprBoundary expr = form.boundary

private theorem simple_atom_complete (policy : Policy) (input : String) (fuel start stop : Nat)
    (form : Form) (meaning : PublicAst CharClass) (isAtom : form.atom = true)
    (notGroup : ∀ body, form ≠ .group body)
    (reading : Reads input start form.spelling stop) (parsed : interpret policy form = .ok meaning) :
    ∃ out, RustParserRecursive.atom policy input (fuel + 1) start = .ok out ∧
      out.next = stop ∧ Realizes policy out.expr form meaning := by
  let span := RustParserStream.sourceSpan input start (start + 1)
  cases form with
  | raw ch =>
    obtain ⟨plain, admitted, rfl⟩ := raw_guards policy ch meaning parsed
    have source : Reads input start [ch] stop := by simpa [Form.spelling] using reading
    have distinct : ch ≠ '(' := by
      intro openGroup
      subst ch
      simp [RegexSourceLanguage.ordinary] at plain
    rw [atom_other policy input fuel start ch source.leading distinct]
    exact ⟨⟨.literal (RustDebugChar.ofChar ch) span, start + 1⟩,
      raw_leaf_complete policy input start ch plain admitted, source.1.symm,
      literal_denote policy ch span admitted, by simp [exprBoundary, Form.boundary]⟩
  | escaped code =>
    have source : Reads input start ['\\', code] stop := by simpa [Form.spelling] using reading
    rw [atom_other policy input fuel start '\\' source.leading (by decide +kernel)]
    obtain ⟨out, recognized, next, result⟩ := escaped_complete policy input start stop code meaning reading parsed
    exact ⟨out, recognized, next, result, by simp [Form.boundary, escape_node_boundary recognized]⟩
  | dot =>
    have source : Reads input start ['.'] stop := by simpa [Form.spelling] using reading
    rw [atom_other policy input fuel start '.' source.leading (by decide +kernel)]
    have r : meaning = .atom (dot policy.dotMatchesNewline) := by simpa [interpret] using parsed.symm
    subst meaning
    exact ⟨⟨RustParserRecursive.dotNode policy span, start + 1⟩, rfl, source.1.symm,
      denote_same_atom _ _ _ _ (RustCharsetAlphabet.dot_contract _ _).2.2,
      by simp [RustParserRecursive.dotNode, exprBoundary, Form.boundary]⟩
  | bracket negated items =>
    have shown : ∃ rest, Reads input start ('[' :: rest) stop := by
      exact ⟨_, by simpa only [Form.spelling, List.cons_append] using reading⟩
    obtain ⟨rest, spelled⟩ := shown
    rw [atom_other policy input fuel start '[' spelled.leading (by decide +kernel)]
    unfold interpret at parsed
    cases setRead : RegexSourceLanguage.bracket policy negated items with
    | error why => simp [setRead, Except.map] at parsed
    | ok label =>
      simp [setRead, Except.map] at parsed
      subst meaning
      obtain ⟨out, recognized, next, result⟩ := class_complete policy input start stop negated items label reading setRead
      exact ⟨out, recognized, next, result, by simp [Form.boundary, class_node_boundary recognized]⟩
  | startAnchor =>
    have source : Reads input start ['^'] stop := by simpa [Form.spelling] using reading
    rw [atom_other policy input fuel start '^' source.leading (by decide +kernel)]
    have r : meaning = .empty := by simpa [interpret] using parsed.symm
    subst meaning
    exact ⟨⟨.anchorStart span, start + 1⟩, rfl, source.1.symm,
      by simp [Expr.denote, PublicAst.denote], by simp [exprBoundary, Form.boundary]⟩
  | endAnchor =>
    have source : Reads input start ['$'] stop := by simpa [Form.spelling] using reading
    rw [atom_other policy input fuel start '$' source.leading (by decide +kernel)]
    have r : meaning = .empty := by simpa [interpret] using parsed.symm
    subst meaning
    exact ⟨⟨.anchorEnd span, start + 1⟩, rfl, source.1.symm,
      by simp [Expr.denote, PublicAst.denote], by simp [exprBoundary, Form.boundary]⟩
  | group body => exact False.elim (notGroup body rfl)
  | «repeat» body q => contradiction
  | concat items => contradiction
  | alt items => contradiction

private theorem stops_not_postfix {input : String} {cursor : Nat}
    (stopped : RustParserRecursive.stopsConcat input cursor = true) :
    NoPostfix (RustParserRecursive.nextChar input cursor) := by
  unfold RustParserRecursive.stopsConcat at stopped
  split at stopped <;> try contradiction
  all_goals rename_i observed; rw [observed]; unfold NoPostfix; decide +kernel

private theorem atom_does_not_stop {input : String} {cursor : Nat} {ch : Char}
    (observed : RustParserRecursive.nextChar input cursor = some ch) (permitted : AtomHead ch) :
    RustParserRecursive.stopsConcat input cursor = false := by
  rw [RustParserRecursive.stopsConcat, observed]
  split
  · contradiction
  · rename_i same
    exact False.elim (permitted.2.2 (Option.some.inj same))
  · rename_i same
    exact False.elim (permitted.2.1 (Option.some.inj same))
  · rfl

private theorem concat_boundary_head (policy : Policy) (input : String) (start stop : Nat)
    (forms : List Form) (asts : List (PublicAst CharClass)) (pieces : forms.all Form.piece = true)
    (ending : RustParserRecursive.stopsConcat input stop = true)
    (read : Reads input start (forms.flatMap Form.spelling) stop)
    (parsed : interpretList policy forms = .ok asts) :
    NoPostfix (RustParserRecursive.nextChar input start) ∧
      (forms ≠ [] → RustParserRecursive.stopsConcat input start = false) := by
  cases forms with
  | nil =>
    have same : stop = start := read.1
    exact ⟨same ▸ stops_not_postfix ending, by simp⟩
  | cons first rest =>
    obtain ⟨head, _, exactFirst, _, _⟩ := interpret_list_cons policy first rest asts parsed
    obtain ⟨ch, suffix, text, permitted⟩ := piece_spelling_head policy first head
      ((List.all_eq_true.mp pieces) first (by simp)) exactFirst
    have chars : Reads input start (ch :: (suffix ++ rest.flatMap Form.spelling)) stop := by
      simpa [text] using read
    have observed := chars.leading
    exact ⟨by rw [observed]; exact permitted.1, fun _ => atom_does_not_stop observed permitted⟩

private def AltDelimiter (input : String) (cursor : Nat) : Prop :=
  RustParserRecursive.nextChar input cursor = none ∨ RustParserRecursive.nextChar input cursor = some ')'

private theorem alt_delimiter_stops {input : String} {cursor : Nat} (ending : AltDelimiter input cursor) :
    RustParserRecursive.stopsConcat input cursor = true ∧ RustParserRecursive.nextChar input cursor ≠ some '|' := by
  rcases ending with atEnd | closing
  · simp [RustParserRecursive.stopsConcat, atEnd]
  · simp [RustParserRecursive.stopsConcat, closing]

private def ListRealizes (policy : Policy) (exprs : List Expr) (forms : List Form) (asts : List (PublicAst CharClass)) : Prop :=
  exprs.length = forms.length ∧
  exprs.map Expr.denote = asts.map (PublicAst.denote (CharClass.test policy.alphabet)) ∧
  exprs.map exprBoundary = Form.boundaries forms

private theorem realizes_cons {policy : Policy} {expr : Expr} {form : Form} {ast : PublicAst CharClass}
    {exprs : List Expr} {forms : List Form} {asts : List (PublicAst CharClass)}
    (head : Realizes policy expr form ast) (tail : ListRealizes policy exprs forms asts) :
    ListRealizes policy (expr :: exprs) (form :: forms) (ast :: asts) := by
  exact ⟨by simp [tail.1], by simp [head.1, tail.2.1], by simp [Form.boundaries, head.2, tail.2.2]⟩

/-- One scalar advance pays for a cycle through every recursive phase. The
constant offsets cover calls that keep the current scalar cursor. -/
private def AtomComplete (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start stop form meaning,
    6 * (input.toList.length - start) + 1 ≤ fuel → start ≤ input.toList.length →
    form.atom = true → Reads input start form.spelling stop → interpret policy form = .ok meaning →
    ∃ out, RustParserRecursive.atom policy input fuel start = .ok out ∧
      out.next = stop ∧ Realizes policy out.expr form meaning

private def ConcatComplete (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start stop forms asts,
    6 * (input.toList.length - start) + 2 ≤ fuel → start ≤ input.toList.length →
    forms.all Form.piece = true → RustParserRecursive.stopsConcat input stop = true →
    Reads input start (forms.flatMap Form.spelling) stop → interpretList policy forms = .ok asts →
    ∃ out, RustParserRecursive.concatenating policy input fuel start = .ok out ∧
      out.next = stop ∧ ListRealizes policy out.expressions forms asts

private def TailComplete (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start stop forms asts,
    6 * (input.toList.length - start) + 2 ≤ fuel → start ≤ input.toList.length →
    forms.all Form.branch = true → AltDelimiter input stop →
    Reads input start (forms.flatMap (fun branch => '|' :: branch.spelling)) stop →
    interpretList policy forms = .ok asts →
    ∃ out, RustParserRecursive.alternatives policy input fuel start = .ok out ∧
      out.next = stop ∧ ListRealizes policy out.expressions forms asts

private def AltComplete (policy : Policy) (input : String) (fuel : Nat) : Prop :=
  ∀ start stop form meaning,
    6 * (input.toList.length - start) + 3 ≤ fuel → start ≤ input.toList.length →
    AltDelimiter input stop → Reads input start form.spelling stop → interpret policy form = .ok meaning →
    ∃ out, RustParserRecursive.alternating policy input fuel start = .ok out ∧
      out.next = stop ∧ Realizes policy out.expr form meaning

private theorem concat_realizes (policy : Policy) (input : String) (start stop : Nat)
    (items : List Expr) (forms : List Form) (asts : List (PublicAst CharClass))
    (nonSingleton : forms.length ≠ 1) (meaning : ListRealizes policy items forms asts) :
    Realizes policy (RustParserRecursive.concatNode input start stop items) (.concat forms) (.concat asts) := by
  have counted := meaning.1
  have semantics := congrArg PublicAst.concatLanguages meaning.2.1
  have shapes := congrArg Boundary.concat meaning.2.2
  cases items with
  | nil =>
    have zero : forms = [] := List.length_eq_zero_iff.mp counted.symm
    cases zero
    exact ⟨by simpa [RustParserRecursive.concatNode, Expr.denote, PublicAst.denote, PublicAst.concatLanguages] using semantics,
      by simp [RustParserRecursive.concatNode, exprBoundary, Form.boundary, Form.boundaries]⟩
  | cons expr rest =>
    cases rest with
    | nil => exact False.elim (nonSingleton counted.symm)
    | cons second rest =>
      exact ⟨by simpa only [RustParserRecursive.concatNode, Expr.denote, PublicAst.denote] using semantics,
        by simpa only [RustParserRecursive.concatNode, exprBoundary, Form.boundary] using shapes⟩

private theorem branch_complete (policy : Policy) (input : String) (fuel : Nat)
    (complete : ConcatComplete policy input fuel) (start stop : Nat) (form : Form) (meaning : PublicAst CharClass)
    (enough : 6 * (input.toList.length - start) + 2 ≤ fuel) (inside : start ≤ input.toList.length)
    (branch : form.branch = true) (ending : RustParserRecursive.stopsConcat input stop = true)
    (source : Reads input start form.spelling stop) (parsed : interpret policy form = .ok meaning) :
    ∃ out, RustParserRecursive.concatenating policy input fuel start = .ok out ∧
      out.next = stop ∧ Realizes policy (RustParserRecursive.concatNode input start stop out.expressions) form meaning := by
  by_cases piece : form.piece = true
  · have read : Reads input start ([form].flatMap Form.spelling) stop := by simpa using source
    have pr : interpretList policy [form] = .ok [meaning] := by
      simp [interpretList, parsed, bind, pure, Except.bind, Except.pure]
    obtain ⟨out, recognized, ended, happy⟩ :=
      complete start stop [form] [meaning] enough inside (by simp [piece]) ending read pr
    obtain ⟨size, semantics, boundaries⟩ := happy
    have exactlyOne : out.expressions.length = 1 := size
    obtain ⟨single, singleton⟩ := List.length_eq_one_iff.mp exactlyOne
    refine ⟨out, recognized, ended, ?_, ?_⟩
    · simpa [RustParserRecursive.concatNode, singleton] using semantics
    · simpa [RustParserRecursive.concatNode, singleton, Form.boundaries] using boundaries
  · cases form <;> try (solve | contradiction | simp [Form.piece] at piece)
    rename_i items
    obtain ⟨nonSingleton, valid, asts, interpreted, rfl⟩ := interpret_concat policy items meaning parsed
    have read : Reads input start (items.flatMap Form.spelling) stop := by simpa [Form.spelling] using source
    obtain ⟨out, recognized, ended, resolved⟩ := complete start stop items asts enough inside valid ending read interpreted
    exact ⟨out, recognized, ended, concat_realizes policy input start stop _ items asts nonSingleton resolved⟩

private theorem group_complete (policy : Policy) (input : String) (fuel : Nat)
    (complete : AltComplete policy input fuel) (start stop : Nat) (body : Form) (meaning : PublicAst CharClass)
    (enough : 6 * (input.toList.length - start) + 1 ≤ fuel + 1)
    (source : Reads input start (.group body : Form).spelling stop)
    (parsed : interpret policy body = .ok meaning) :
    ∃ out, RustParserRecursive.atom policy input (fuel + 1) start = .ok out ∧
      out.next = stop ∧ Realizes policy out.expr (.group body) meaning := by
  have spelled : Reads input start (['('] ++ (body.spelling ++ [')'])) stop := by
    simpa only [Form.spelling, List.singleton_append, List.cons_append, List.nil_append] using source
  obtain ⟨opening, afterOpen⟩ := spelled.split_at_length
  obtain ⟨innerText, closing⟩ := afterOpen.split_at_length
  let innerStop := start + 1 + body.spelling.length
  have opened := opening.leading
  have closed : RustParserRecursive.nextChar input innerStop = some ')' := closing.leading
  have inside : start + 1 ≤ input.toList.length := peek_in_range input opened
  have weight : 6 * (input.toList.length - (start + 1)) + 3 ≤ fuel := by omega
  have notPrefix : RustParserRecursive.nextChar input (start + 1) ≠ some '?' := by
    rw [nextChar_drop]
    have insideText : input.toList.drop (start + 1) =
        body.spelling ++ [')'] ++ input.toList.drop stop := afterOpen.2
    rw [insideText, List.head?_append]
    cases head : body.spelling.head? with
    | none => simp [head]
    | some ch => simpa [head] using form_no_prefix_quantifier policy body meaning parsed
  obtain ⟨bodyParsed, recognized, ending, sameBody⟩ :=
    complete (start + 1) innerStop body meaning weight inside (.inr closed) innerText parsed
  have precise : stop = innerStop + 1 := closing.1
  exact ⟨⟨bodyParsed.expr.withSpan (RustParserStream.sourceSpan input start stop), stop⟩,
    by simp [RustParserRecursive.atom, opened, notPrefix, recognized, ending, closed, precise, bind, pure,
      Except.bind, Except.pure], rfl,
    by simpa using sameBody.1, by simpa [Form.boundary] using sameBody.2⟩

private theorem piece_complete (policy : Policy) (input : String) (fuel : Nat)
    (complete : AtomComplete policy input fuel) (start stop : Nat) (form : Form) (meaning : PublicAst CharClass)
    (enough : 6 * (input.toList.length - start) + 1 ≤ fuel) (inside : start ≤ input.toList.length)
    (isPiece : form.piece = true) (ending : NoPostfix (RustParserRecursive.nextChar input stop))
    (source : Reads input start form.spelling stop) (parsed : interpret policy form = .ok meaning) :
    ∃ atom result, RustParserRecursive.atom policy input fuel start = .ok atom ∧
      RustParserRepeat.parseRepeat policy input atom.expr atom.next = .ok (result, stop) ∧
      Realizes policy result form meaning := by
  by_cases isAtom : form.atom = true
  · obtain ⟨read, recognized, atEnd, realizes⟩ := complete start stop form meaning enough inside isAtom source parsed
    refine ⟨read, read.expr, recognized, ?_, realizes⟩
    simp [RustParserRepeat.parseRepeat, atEnd, (no_postfix policy input stop ending).1,
      bind, pure, Except.bind, Except.pure]
  · cases form <;> try (solve | contradiction | simp [Form.atom] at isAtom)
    rename_i body q
    obtain ⟨plain, ast, bounds, pre, post, rfl⟩ := interpret_repeat policy body q meaning parsed
    have text : Reads input start (body.spelling ++ q.spelling) stop := by simpa [Form.spelling] using source
    obtain ⟨first, later⟩ := text.split_at_length
    obtain ⟨read, recognized, atMiddle, realizes⟩ := complete start _ body ast enough inside plain first pre
    obtain ⟨result, repeated, meaning, shape⟩ := repetition_from_grammar policy input _ stop read.expr ast q
      bounds realizes.1 later post ending
    exact ⟨read, result, recognized, by simpa [atMiddle] using repeated, meaning,
      by simp [shape, Form.boundary, realizes.2]⟩

private theorem concat_complete_step (policy : Policy) (input : String) (fuel : Nat)
    (atoms : AtomComplete policy input fuel) (concats : ConcatComplete policy input fuel) :
    ConcatComplete policy input (fuel + 1) := by
  intro start stop forms asts enough inside allowed ending source parsed
  cases forms with
  | nil =>
    have atEnd : stop = start := source.1
    have astsEmpty : asts = [] := by simpa [interpretList, pure, Except.pure] using parsed.symm
    subst stop
    subst asts
    exact ⟨⟨[], start⟩, by simp [RustParserRecursive.concatenating, ending], rfl,
      by simp [ListRealizes, Form.boundaries]⟩
  | cons form forms =>
    obtain ⟨head, astTail, headParsed, tailParsed, rfl⟩ := interpret_list_cons policy form forms asts parsed
    have openConcat := (concat_boundary_head policy input start stop (form :: forms) (head :: astTail)
      allowed ending source parsed).2 (by simp)
    have text : Reads input start (form.spelling ++ forms.flatMap Form.spelling) stop := by simpa using source
    obtain ⟨first, later⟩ := text.split_at_length
    let middle := start + form.spelling.length
    have both : form.piece = true ∧ forms.all Form.piece = true := by simpa using allowed
    have progress : start < middle := by
      obtain ⟨ch, rest, spelled, _⟩ := piece_spelling_head policy form head both.1 headParsed
      simp [middle, spelled]
    have middleFits : middle ≤ input.toList.length := reads_length first inside
    have enoughAtom : 6 * (input.toList.length - start) + 1 ≤ fuel := by omega
    have enoughTail : 6 * (input.toList.length - middle) + 2 ≤ fuel := by omega
    have guard := (concat_boundary_head policy input middle stop forms astTail both.2 ending later tailParsed).1
    obtain ⟨atom, piece, atomRead, pieceRead, realizes⟩ := piece_complete policy input fuel atoms
      start middle form head enoughAtom inside both.1 guard first headParsed
    obtain ⟨rest, remaining, done, same⟩ := concats middle stop forms astTail enoughTail middleFits both.2
      ending later tailParsed
    exact ⟨⟨piece :: rest.expressions, rest.next⟩,
      by simp [RustParserRecursive.concatenating, openConcat, atomRead, pieceRead, remaining,
        bind, pure, Except.bind, Except.pure], done, realizes_cons realizes same⟩

private theorem tail_delimiter_stops (input : String) (start stop : Nat) (forms : List Form)
    (read : Reads input start (forms.flatMap (fun branch => '|' :: branch.spelling)) stop)
    (ending : AltDelimiter input stop) : RustParserRecursive.stopsConcat input start = true := by
  cases forms with
  | nil =>
    have same : stop = start := read.1
    exact same ▸ (alt_delimiter_stops ending).1
  | cons first rest =>
    have text : Reads input start ('|' :: (first.spelling ++ rest.flatMap (fun branch => '|' :: branch.spelling))) stop := by
      simpa only [List.flatMap_cons, List.cons_append] using read
    simp [RustParserRecursive.stopsConcat, text.leading]

private theorem tail_complete_step (policy : Policy) (input : String) (fuel : Nat)
    (concats : ConcatComplete policy input fuel) (tails : TailComplete policy input fuel) :
    TailComplete policy input (fuel + 1) := by
  intro start stop forms asts enough inside allowed ending source parsed
  cases forms with
  | nil =>
    have atEnd : stop = start := source.1
    have astsEmpty : asts = [] := by simpa [interpretList, pure, Except.pure] using parsed.symm
    subst stop
    subst asts
    exact ⟨⟨[], start⟩, by simp [RustParserRecursive.alternatives, (alt_delimiter_stops ending).2], rfl,
      by simp [ListRealizes, Form.boundaries]⟩
  | cons form forms =>
    obtain ⟨head, astTail, headParsed, tailParsed, rfl⟩ := interpret_list_cons policy form forms asts parsed
    have text : Reads input start (['|'] ++ (form.spelling ++
        forms.flatMap (fun branch => '|' :: branch.spelling))) stop := by simpa using source
    obtain ⟨bar, rest⟩ := text.split_at_length
    obtain ⟨first, later⟩ := rest.split_at_length
    let middle := start + 1 + form.spelling.length
    have starts := bar.leading
    have afterBarFits : start + 1 ≤ input.toList.length := peek_in_range input starts
    have middleFits : middle ≤ input.toList.length := reads_length first afterBarFits
    have nextAt : start < middle := by dsimp [middle]; omega
    have enoughBranch : 6 * (input.toList.length - (start + 1)) + 2 ≤ fuel := by omega
    have enoughTail : 6 * (input.toList.length - middle) + 2 ≤ fuel := by omega
    have both : form.branch = true ∧ forms.all Form.branch = true := by simpa using allowed
    obtain ⟨branch, branchRead, boundary, meaning⟩ := branch_complete policy input fuel concats
      (start + 1) middle form head enoughBranch afterBarFits both.1
      (tail_delimiter_stops input middle stop forms later ending) first headParsed
    obtain ⟨remaining, tailRead, complete, sameTail⟩ := tails middle stop forms astTail enoughTail
      middleFits both.2 ending later tailParsed
    exact ⟨⟨RustParserRecursive.concatNode input (start + 1) middle branch.expressions :: remaining.expressions,
        remaining.next⟩,
      by simp [RustParserRecursive.alternatives, starts, branchRead, boundary, tailRead,
        bind, pure, Except.bind, Except.pure], complete, realizes_cons meaning sameTail⟩

private theorem alt_realizes (policy : Policy) (input : String) (start stop : Nat)
    (expr : Expr) (form : Form) (ast : PublicAst CharClass)
    (exprs : List Expr) (forms : List Form) (asts : List (PublicAst CharClass))
    (head : Realizes policy expr form ast) (tail : ListRealizes policy exprs forms asts) (nonempty : forms ≠ []) :
    Realizes policy (RustParserRecursive.altNode input start stop expr exprs) (.alt (form :: forms))
      (.alt (ast :: asts)) := by
  cases exprs with
  | nil => exact False.elim (nonempty (List.length_eq_zero_iff.mp tail.1.symm))
  | cons first rest =>
    have whole := realizes_cons head tail
    exact ⟨by simpa only [RustParserRecursive.altNode, Expr.denote, PublicAst.denote] using
        congrArg PublicAst.unionLanguages whole.2.1,
      by simpa only [RustParserRecursive.altNode, exprBoundary, Form.boundary] using
        congrArg (fun boundaries => Boundary.nested (Boundary.hasAnchorList boundaries)) whole.2.2⟩

private theorem alt_complete_step (policy : Policy) (input : String) (fuel : Nat)
    (concats : ConcatComplete policy input fuel) (tails : TailComplete policy input fuel) :
    AltComplete policy input (fuel + 1) := by
  intro start stop form ast enough inside ending source parsed
  have enoughFirst : 6 * (input.toList.length - start) + 2 ≤ fuel := by omega
  by_cases branch : form.branch = true
  · obtain ⟨first, parsedFirst, finished, same⟩ := branch_complete policy input fuel concats
      start stop form ast enoughFirst inside branch (alt_delimiter_stops ending).1 source parsed
    have finalInside := reads_length source inside
    have ordered : start ≤ stop := source.1.symm ▸ Nat.le_add_right _ _
    have enoughTail : 6 * (input.toList.length - stop) + 2 ≤ fuel := by omega
    obtain ⟨tail, tailRead, tailEnd, tailMeaning⟩ := tails stop stop [] [] enoughTail finalInside rfl ending
      (Reads.empty input stop) (by simp [interpretList, pure, Except.pure])
    have noTail : tail.expressions = [] := List.length_eq_zero_iff.mp tailMeaning.1
    exact ⟨⟨RustParserRecursive.concatNode input start stop first.expressions, stop⟩,
      by simp [RustParserRecursive.alternating, parsedFirst, finished, tailRead, tailEnd, noTail,
        RustParserRecursive.altNode, bind, pure, Except.bind, Except.pure], rfl, same⟩
  · cases form <;> try (solve | simp [Form.branch] at branch)
    rename_i branches
    obtain ⟨two, allowed, meanings, interpreted, rfl⟩ := interpret_alt policy branches ast parsed
    cases branches with
    | nil => simp at two
    | cons head rest =>
      have more : rest ≠ [] := by intro empty; simp [empty] at two
      obtain ⟨firstAst, laterAsts, checkedFirst, checkedLater, rfl⟩ :=
        interpret_list_cons policy head rest meanings interpreted
      have text : Reads input start
          (head.spelling ++ rest.flatMap (fun branch => '|' :: branch.spelling)) stop := by
        simpa only [Form.spelling, spell_tail_alternatives] using source
      obtain ⟨first, later⟩ := text.split_at_length
      let middle := start + head.spelling.length
      have middleFits : middle ≤ input.toList.length := reads_length first inside
      have enoughTail : 6 * (input.toList.length - middle) + 2 ≤ fuel := by dsimp [middle]; omega
      have both : head.branch = true ∧ rest.all Form.branch = true := by simpa using allowed
      obtain ⟨initial, firstParsed, firstEnd, firstMeaning⟩ := branch_complete policy input fuel concats
        start middle head firstAst enoughFirst inside both.1
        (tail_delimiter_stops input middle stop rest later ending) first checkedFirst
      obtain ⟨trailing, tailParsed, tailEnd, tailMeaning⟩ :=
        tails middle stop rest laterAsts enoughTail middleFits both.2 ending later checkedLater
      let root := RustParserRecursive.concatNode input start middle initial.expressions
      exact ⟨⟨RustParserRecursive.altNode input start stop root trailing.expressions, stop⟩,
        by simp [RustParserRecursive.alternating, root, firstParsed, firstEnd, tailParsed, tailEnd,
          bind, pure, Except.bind, Except.pure], rfl,
        alt_realizes policy input start stop root head firstAst trailing.expressions rest laterAsts
          firstMeaning tailMeaning more⟩

private theorem phases_complete (policy : Policy) (input : String) (fuel : Nat) :
    AtomComplete policy input fuel ∧ ConcatComplete policy input fuel ∧
      TailComplete policy input fuel ∧ AltComplete policy input fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro start stop form meaning enough; omega)
  | succ fuel ih =>
    obtain ⟨atoms, concats, tails, alts⟩ := ih
    refine ⟨?_, concat_complete_step policy input fuel atoms concats,
      tail_complete_step policy input fuel concats tails, alt_complete_step policy input fuel concats tails⟩
    intro start stop form meaning enough _ isAtom source parsed
    by_cases group : ∃ body, form = .group body
    · obtain ⟨body, rfl⟩ := group
      exact group_complete policy input fuel alts start stop body meaning enough source (by simpa [interpret] using parsed)
    · exact simple_atom_complete policy input fuel start stop form meaning isAtom
        (fun body same => group ⟨body, same⟩) source parsed

private theorem boundary_root_converse (expr : Expr) (atRoot : (exprBoundary expr).atRoot = true) :
    RustParserAnchors.Admitted expr := by
  have free := boundary_free expr
  cases expr with
  | empty _ | literal _ _ | charSet _ _ =>
    simp [RustParserAnchors.Admitted, RustParserAnchors.AnchorFree, RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]
  | anchorStart _ | anchorEnd _ => trivial
  | concat children span =>
    rw [exprBoundary, Boundary.atRoot] at atRoot
    change ((children.map exprBoundary).zipIdx.all (boundaryPart (children.map exprBoundary).length)) = true at atRoot
    rw [List.length_map, zip_boundary] at atRoot
    intro item member
    obtain ⟨child, index⟩ := item
    have both := List.all_eq_true.mp atRoot (exprBoundary child, index) (List.mem_map_of_mem member)
    exact (boundary_part children.length index child).mp both
  | alt parts span =>
    exact free.mp (by simpa [exprBoundary, Boundary.atRoot, Boundary.hasAnchor] using atRoot)
  | «repeat» body lo hi span =>
    exact free.mp (by simpa [exprBoundary, Boundary.atRoot, Boundary.hasAnchor] using atRoot)

theorem expr_anchor_admitted_iff (expr : Expr) :
    (exprBoundary expr).atRoot = true ↔ RustParserAnchors.Admitted expr :=
  ⟨boundary_root_converse expr, boundary_root expr⟩

/-- Grammar forms recognized before anchor validation run to the end with
their specified language and outer shape. -/
theorem interpreted_form_runs (policy : Policy) (input : String) (form : Form) (resolved : PublicAst CharClass)
    (sameText : form.spelling = input.toList)
    (interpreted : interpret policy form = .ok resolved) :
    ∃ out, RustParserRecursive.wholeRun policy input = .ok out ∧ out.next = input.toList.length ∧
      out.expr.denote = resolved.denote (CharClass.test policy.alphabet) ∧ exprBoundary out.expr = form.boundary := by
  let stop := input.toList.length
  have exhausted : RustParserRecursive.nextChar input stop = none :=
    (RustParserRecursive.peek_boundary_exact input stop).mpr le_rfl
  have source : Reads input 0 form.spelling stop := by simp [Reads, sameText, stop]
  have enough : 6 * (input.toList.length - 0) + 3 ≤ 6 * (input.toList.length + 1) := by omega
  obtain ⟨out, parsed, atEnd, exactForm⟩ := (phases_complete policy input (6 * (input.toList.length + 1))).2.2.2
    0 stop form resolved enough (Nat.zero_le _) (.inl exhausted) source interpreted
  exact ⟨out, by simp [RustParserRecursive.wholeRun, parsed, atEnd, exhausted, bind, pure, Except.bind, Except.pure],
    atEnd, exactForm.1, exactForm.2⟩

theorem admitted_form_parses (policy : Policy) (input : String) (form : Form) (resolved : PublicAst CharClass)
    (sameText : form.spelling = input.toList) (admitted : form.boundary.atRoot = true)
    (interpreted : interpret policy form = .ok resolved) :
    ∃ out, RustParserAnchors.checkedWhole policy input = .ok out ∧
      out.next = input.toList.length ∧ out.expr.denote = resolved.denote (CharClass.test policy.alphabet) := by
  obtain ⟨out, parsed, atEnd, meaning, shape⟩ := interpreted_form_runs policy input form resolved sameText interpreted
  have rootValid := boundary_root_converse out.expr (by rw [shape]; exact admitted)
  have accepted := (RustParserAnchors.validate_exact out.expr).mpr rootValid
  exact ⟨out, by simp [RustParserAnchors.checkedWhole, parsed, accepted, bind, pure, Except.bind, Except.pure],
    atEnd, meaning⟩

theorem parse_sound_and_admissible (policy : Policy) (input : String) (out : Parsed)
    (positiveWord : 1 ≤ policy.wordMax) (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : RustParserAnchors.checkedWhole policy input = .ok out) :
    out.next = input.toList.length ∧ AllSpans input out.expr ∧ SourceAdmissible policy.wordMax out.expr ∧
      out.expr.denote = RegexSourceLanguage.PatternLanguage policy input.toList := by
  obtain ⟨exhausted, spans, valid, forwards⟩ := successful_parse_invariants policy input out positiveWord repeatFits parsed
  refine ⟨exhausted, spans, valid, ?_⟩
  ext word
  refine ⟨forwards word, ?_⟩
  rintro ⟨form, resolved, sameText, admitted, interpreted, belongs⟩
  obtain ⟨result, recognized, _, denotation⟩ := admitted_form_parses policy input form resolved sameText admitted interpreted
  obtain rfl := Except.ok.inj (recognized.symm.trans parsed)
  exact denotation.symm ▸ belongs

theorem parsed_compilation (policy : Policy) (input : String) (out : Parsed) (resources : RustNfaArena.Resources)
    (sameWord : resources.wordMax = policy.wordMax)
    (positiveWord : 1 ≤ policy.wordMax) (repeatFits : policy.maxRepeat ≤ policy.wordMax)
    (parsed : RustParserAnchors.checkedWhole policy input = .ok out)
    (room : RustNfaCompile.BuildEnvelope resources [] out.expr) :
    ∃ graph, RustNfaCompile.fromExpr resources out.expr = some graph ∧
      ∃ wf : RustNfaArena.NfaWF resources graph,
        graph.states.length = RustNfaCompile.stateCost resources.wordMax out.expr ∧
        RustNfaArena.edgeCount graph.states = RustNfaCompile.edgeCost resources.wordMax out.expr ∧
        ∀ word, (RustNfaArena.interpret graph wf).Accepts word ↔
          word ∈ RegexSourceLanguage.PatternLanguage policy input.toList := by
  obtain ⟨_, _, source, language⟩ := parse_sound_and_admissible policy input out positiveWord repeatFits parsed
  have admitted : SourceAdmissible resources.wordMax out.expr := sameWord.symm ▸ source
  obtain ⟨graph, built, wf, exactStates, exactEdges, accepted⟩ :=
    RustNfaCompile.from_expr_contract resources out.expr admitted room
  exact ⟨graph, built, wf, exactStates, exactEdges, by simpa [language] using accepted⟩

end RegexRel.RustParserSound
