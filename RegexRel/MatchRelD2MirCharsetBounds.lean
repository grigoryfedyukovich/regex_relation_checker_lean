module

public import RegexRel.MatchRelD2MirFromExprBounds
public import RegexRel.MatchRelA3CharsetMergeRefine
public import RegexRel.MatchRelB2Class

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RegexSourceLanguage (Policy ClassItem)
open RustAstAdapter (CheckedSet Expr Span)
open RustIntervals (WellFormed Separated Normalized)
open RustCharsetNormalize (Bounded)
open RustCharsetPrimitives (u32Max)
open RustCharsetAlphabet (encodeClass Encodable)
open RustParserClass (Trace numericUnion finish startsNegated parseClass)
open MatchRelA3Charset (classSlots)

theorem separated_interval_count (ranges : List Interval) (lower upper : Nat)
    (ordered : Separated ranges)
    (within : ∀ range ∈ ranges, lower ≤ range.lo ∧ range.lo ≤ range.hi ∧ range.hi ≤ upper) :
    ranges.length ≤ upper + 1 - lower := by
  induction ranges generalizing lower with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨before, endpoints, after⟩ := within first List.mem_cons_self
    obtain ⟨prior, tail⟩ := List.pairwise_cons.mp ordered
    have remaining := ih (first.hi + 1) tail (fun range found =>
      ⟨prior range found, (within range (List.mem_cons_of_mem _ found)).2⟩)
    simp only [List.length_cons]
    omega

theorem admitted_label_width (label : CheckedSet)
    (admitted : RustNfaArena.labelAdmitted label = true) :
    label.val.length ≤ 0x110000 ∧ Bounded u32Max label.val := by
  have hi : ∀ range ∈ label.val, range.hi ≤ 0x10FFFF := by
    simpa only [RustNfaArena.labelAdmitted, List.all_eq_true, decide_eq_true_eq] using admitted
  refine ⟨separated_interval_count label.val 0 0x10FFFF label.property.2
    (fun range member => ⟨Nat.zero_le _, label.property.1 range member, hi range member⟩), ?_⟩
  exact fun range member => ⟨label.property.1 range member,
    (hi range member).trans (by decide +kernel)⟩

theorem configured_class_storage_width {job : MatchConfig.Job} {config : MatchConfig.Checked}
    {tree : RustParserRecursive.Parsed} (parsed : ParserSites.parse
      (MatchConfig.request job config).policy job.pattern = .ok tree) (mode : MatchOrient.Mode)
    (label : CheckedSet) (span : Span)
    (inside : Expr.charSet label span ∈ RustSourceCandidates.subexprs
      (MatchOrient.orient mode (RustParserAnchors.eraseAnchors tree.expr))) :
    label.val.length ≤ 0x110000 ∧ Bounded u32Max label.val := by
  apply admitted_label_width
  have source := admitted_subexpr _ _ _ (configured_oriented_admission parsed mode) inside
  simpa only [RustNfaCompile.SourceAdmissible, RustNfaCompile.plan] using source

theorem class_trace_count {policy : Policy} {input : String} {seen : Bool} {start stop : Nat}
    {entries : List (ClassItem × CharClass)} (trace : Trace policy input seen start entries stop) :
    start + entries.length ≤ stop := by
  induction trace with
  | close => simp
  | @add seen cursor next stop item value entry rest read openClass ran meaning tail ih =>
    have line := (RustParserClass.item_progress input cursor next item ran).1
    simp only [List.length_cons]
    omega

theorem encoded_class_width (alphabet : Alphabet) (set : CharClass) (valid : Encodable set) :
    (encodeClass alphabet set).length ≤ 0x110000 := by
  obtain ⟨bounds, normal, _⟩ := RustCharsetAlphabet.encode_class_correct alphabet set valid
  exact separated_interval_count _ 0 0x10FFFF normal.separated
    (fun range member => ⟨Nat.zero_le _, normal.wellFormed range member,
      RustParserSound.class_upper alphabet set range member⟩)

theorem class_accumulator_budget (alphabet : Alphabet) (entries : List (ClassItem × CharClass))
    (valid : ∀ entry ∈ entries, Encodable entry.2) :
    classSlots (entries.map (fun entry => encodeClass alphabet entry.2)) ≤ 0x110000 * entries.length := by
  induction entries with
  | nil => simp [classSlots]
  | cons first rest ih =>
    have firstFits := encoded_class_width alphabet first.2 (valid first List.mem_cons_self)
    have restFits := ih (fun entry member => valid entry (List.mem_cons_of_mem _ member))
    simp only [classSlots, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at restFits ⊢
    omega

theorem class_trace_budget {policy : Policy} {input : String} {seen : Bool} {start stop : Nat}
    {entries : List (ClassItem × CharClass)} (trace : Trace policy input seen start entries stop) :
    classSlots (entries.map (fun entry => encodeClass policy.alphabet entry.2)) ≤ 0x110000 * input.length := by
  have extent := class_trace_count trace
  have within := (RustParserClass.trace_progress trace).2.1
  have count : entries.length ≤ input.length := by rw [← String.length_toList]; omega
  exact (class_accumulator_budget policy.alphabet entries (RustParserClass.trace_fits trace)).trans
    (Nat.mul_le_mul_left _ count)

theorem class_union_ready (alphabet : Alphabet) (entries : List (ClassItem × CharClass))
    (valid : ∀ entry ∈ entries, Encodable entry.2) :
    Bounded u32Max (numericUnion alphabet entries) ∧ Normalized (numericUnion alphabet entries) := by
  have accum (base : List Interval) (bounds : Bounded u32Max base) (normal : Normalized base) :
      let merged := entries.foldl (fun soFar entry =>
        RustCharsetUnion.union u32Max soFar (encodeClass alphabet entry.2)) base
      Bounded u32Max merged ∧ Normalized merged := by
    induction entries generalizing base with
    | nil => exact ⟨bounds, normal⟩
    | cons first rest ih =>
      obtain ⟨firstBounds, firstNormal, _⟩ :=
        RustCharsetAlphabet.encode_class_correct alphabet first.2 (valid first List.mem_cons_self)
      obtain ⟨joinedBounds, joinedNormal, _, _, _, _⟩ :=
        RustCharsetUnion.union_contract u32Max base (encodeClass alphabet first.2)
          bounds firstBounds normal firstNormal
      exact ih (fun entry member => valid entry (List.mem_cons_of_mem _ member)) _ joinedBounds joinedNormal
  exact accum [] (by simp [Bounded]) (by simp [Normalized, WellFormed])

/-- This is the exact raw interval vector the class parser passes onward.
    The source span need not be used to reconstruct a class after lowering
    or orientation, as the recorded walk supplies its original entries. -/
theorem class_parser_numeric_bridge (policy : Policy) (input : String) (classStart stop : Nat)
    (ranges : List Interval) (parsed : parseClass policy input classStart = .ok (ranges, stop))
    (width : 0x110000 * input.length < 2^64) :
    let negated := startsNegated input classStart
    let classBody := classStart + if negated then 2 else 1
    ∃ entries, Trace policy input false classBody entries stop ∧
      classSlots (entries.map (fun entry => encodeClass policy.alphabet entry.2)) < 2^64 ∧
      Bounded u32Max (numericUnion policy.alphabet entries) ∧
      Normalized (numericUnion policy.alphabet entries) ∧
      MatchRelA3Charset.pinnedClass.run MatchRelA3Charset.pinnedAlphabet MatchRelA3Charset.pinnedUnion
        MatchRelA3Charset.pinnedNormalize (RustCharsetSubtract.subtract u32Max)
        RustCharsetIntersection.intersect policy.alphabet negated
        (entries.map (fun entry => encodeClass policy.alphabet entry.2)) = .ok ranges := by
  unfold parseClass at parsed
  let negated := startsNegated input classStart
  let classBody := classStart + if negated then 2 else 1
  cases ran : RustParserClass.walk policy input classStart (input.toList.length + 1) false classBody with
  | error reason => simp [classBody, negated, ran, bind, Except.bind] at parsed
  | ok walked =>
    have read := RustParserClass.walk_trace policy input classStart
      (input.toList.length + 1) false classBody walked ran
    have valid := RustParserClass.trace_fits read
    have fits := (class_trace_budget read).trans_lt width
    have info := class_union_ready policy.alphabet walked.entries valid
    simp only [show classStart + (if startsNegated input classStart then 2 else 1) = classBody from rfl,
      ran, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at parsed
    obtain ⟨rfl, rfl⟩ := parsed
    exact ⟨walked.entries, read, fits, info.1, info.2,
      MatchRelA3Charset.pinned_class_calls_exact policy negated walked.entries valid fits⟩

end RegexRel.MatchRelD2MirFromExpr
