module

public import RegexRel.SourceMatch.Trust.LiveBase

/-! A concatenation consumes the actual child return. Repetition reserves its
box after checking the suffix, and the vector push guards the next call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live

open ClassLiveReceipt (follow)
open NestedFrames (Attempt before)
open ParserClassTimeline (Cut)
open ParserFrames (raw)
open RecursiveCleanup (Run)
open RustParserRecursive (Parsed Sequence nextChar)

variable {mir : String}

def repeatAt (c : ScopedFrames.Context mir) (stack : Stack) (leaf : Leaf) (i : Nat) : Step Attempt :=
  (leaf (.repeat :: stack) i).bind fun atom =>
    Step.lift (LiveClassRepeat.repeatValue c stack i atom)

def cat (c : ScopedFrames.Context mir) (leaf : Leaf) (rest : Cat) : Cat :=
  fun stack call i parts =>
    let cur := LeafFrames.cursor c.image
    let q := cur.lexical.parser.base.concat
    match Concatenation.decision q (CursorRoute.nextChar cur.program c.s.state i) with
    | some 16 => .pure (NativeVectorFrames.catFinish c.program cur c.s call i parts)
    | some 9 =>
      (repeatAt c (.concat :: stack) leaf i).bind fun answer =>
        match answer with
        | none => .pure none
        | some (.error e, trace) =>
          if Parser.branchTarget q.result "1" = some 14 then
            .pure (before trace (NestedFrames.leave c.program .concat call 14
              [(4,.vector parts),(12,.broken e)] [(35,true)] [] ⟨.catItems,parts.length⟩))
          else .pure none
        | some (.ok a, trace) =>
          if Parser.branchTarget q.result "0" = some 13 then
            Step.issue c.fails stack (.parser ⟨.concatPush,parts.length+1⟩) fun _ =>
              (rest stack call a.next (parts ++ [a.expr])).bind fun out => .pure (before trace out)
          else .pure none
    | _ => .pure none

private theorem suffix_cost (c : ScopedFrames.Context mir) (i : Nat) :
    (match QuantFrames.readSuffix c.image c.s i with
    | some .clear => [Cut.parser ⟨.repeatBox,1⟩]
    | _ => []) =
      if (Repetition.suffix Repetition.canonical c.s.state.input i).isNone then
        [Cut.parser ⟨.repeatBox,1⟩] else [] := by
  have grammar := (Repetition.decode_iff.mp c.image.base.number.grammarChecked).2.1
  unfold QuantFrames.readSuffix Repetition.suffix
  simp only [CursorRoute.peek_exact _ _ c.s.entries, Bind.bind, Option.bind_some, grammar]
  change (match QuantFrames.suffixDecision Repetition.canonical (nextChar c.s.state.input i) with
    | some .clear => [_]
    | _ => []) = _
  cases look : nextChar c.s.state.input i with
  | none => rfl
  | some ch =>
    simp only [QuantFrames.suffixDecision, Repetition.suffix_edge_exact]
    by_cases early : ch = '?' ∨ ch = '+'
    · rw [ite_eq_left early]
      rfl
    · rw [ite_eq_right early]
      by_cases late : ch = '*' ∨ ch = '{'
      · rw [ite_eq_left late]
        rfl
      · rw [ite_eq_right late]
        rfl

private theorem repeat_cost (c : ScopedFrames.Context mir) (i : Nat) (input : ParserSites.Result Parsed) :
    LiveClassRepeat.repeatCost c (raw input) =
      (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar c.p
        c.s.state.input i ⟨input,[]⟩).events.flatMap c.cost := by
  have grammar := (Repetition.decode_iff.mp c.image.base.number.grammarChecked).2.1
  have atomEdge : Repetition.canonical.atom = ⟨4,5⟩ := rfl
  cases input with
  | error _ =>
    rw [grammar]
    rfl
  | ok base =>
    let cost : Option QuantFrames.Quantifier → List ParserClassTimeline.Cut := fun value =>
      match value with
      | some (.bounds bound) =>
        match QuantFrames.readSuffix c.image c.s bound.next with
        | some .clear => [.parser ⟨.repeatBox,1⟩]
        | _ => []
      | _ => []
    have nativeCost : LiveClassRepeat.repeatCost c (raw (.ok base)) =
        cost ((NativeQuantBounds.read c.image c.p c.s base.next).map NativeQuantBounds.Read.value) := by
      simp only [raw, Except.mapError, LiveClassRepeat.repeatCost, grammar, atomEdge,
        beq_self_eq_true, ite_true]
      cases seen : NativeQuantBounds.read c.image c.p c.s base.next with
      | none => rfl
      | some value => cases value <;> rfl
    rw [nativeCost, NativeQuantBounds.read_erase, QuantFrames.quantifier_exact, grammar]
    simp only [RecursiveCleanup.repeatValue, RecursiveCleanup.Run.prepend, List.nil_append,
      atomEdge, Repetition.resumed_pair]
    cases Repetition.quant Repetition.canonical c.p c.s.state.input base.next with
    | error _ => rfl
    | ok value =>
      cases value with
      | none =>
        cases nextChar c.s.state.input base.next <;> rfl
      | some bound =>
        dsimp only [cost]
        rw [suffix_cost c bound.next]
        cases Repetition.suffix Repetition.canonical c.s.state.input bound.next <;> rfl

private theorem repeat_events (c : ScopedFrames.Context mir) (i : Nat) (prior : Run Parsed) :
    (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar c.p
      c.s.state.input i prior).events = prior.events ++
    (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar c.p
      c.s.state.input i ⟨prior.output,[]⟩).events := by
  simp only [RecursiveCleanup.repeatValue, RecursiveCleanup.Run.prepend, List.nil_append]

theorem repeatAt_exact (c : ScopedFrames.Context mir) (n : Nat) (leaf : Leaf) (ih : LeafOK c n leaf)
    (stack : Stack) (i : Nat) :
    let r := RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar c.p
      c.s.state.input i ((timeline c n).leaf i)
    let out := QuantFrames.lift c.program c.image c.p c.s i ((native c n).leaf i)
    (∃ log, out = some (raw r.output,log)) ∧ (repeatAt c stack leaf i).erase = spec c r.events out := by
  let prior := (timeline c n).leaf i
  let child := (native c n).leaf i
  let r := RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar c.p
    c.s.state.input i prior
  let out := QuantFrames.lift c.program c.image c.p c.s i child
  have outputs := (ScopedProjection.outputs c.decoded c.image c.im c.same c.p c.s n).1 i
  obtain ⟨log, read⟩ : ∃ log, child = some (raw prior.output,log) := outputs
  have extent (base : Parsed) (log : NestedFrames.Trace) (ran : child = some (.ok base,log)) :
      NativeQuantSpan.BaseExtent c.s i base :=
    NativeQuantFuel.reference_extent c.decoded c.image c.im.base c.same c.p c.s _
      (ScopedProjection.handler_projects c.decoded c.image c.im c.same c.p c.s) n i ran
  have liftExact : NativeQuantSpan.lift c.code c.program c.image c.p c.s i child = out :=
    NativeQuantSpan.lift_exact c.code c.program c.image c.p c.s i child extent
  change (∃ log, out = some (raw r.output,log)) ∧ (repeatAt c stack leaf i).erase = spec c r.events out
  constructor
  · have projected : NestedFrames.erase child = some (NestedFrames.project ⟨prior.output, log.events⟩) := by
      rw [read]
      rfl
    have returned := QuantFrames.lift_exact c.decoded c.image c.p c.s i child _ projected
    have sameOutput : (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar
        c.p c.s.state.input i ⟨prior.output, log.events⟩).output = r.output := by
      simp only [r, RecursiveCleanup.repeat_output]
    obtain ⟨events, finished⟩ := NestedFrames.obtain_run _ _ returned
    rw [sameOutput] at finished
    exact ⟨_,finished⟩
  · have erased : (repeatAt c stack leaf i).erase = follow c.fails (prior.events.flatMap c.cost)
        ((LiveClassRepeat.repeatValue c stack i child).erase) := by
      rw [repeatAt, Step.erase_bind, ih, spec, ClassLiveReceipt.follow_bind]
      rfl
    rw [erased, LiveClassRepeat.erase_repeatValue, liftExact]
    have charge : LiveClassRepeat.attemptCost c child =
        (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar c.p
          c.s.state.input i ⟨prior.output,[]⟩).events.flatMap c.cost := by
      rw [read]
      exact repeat_cost c i prior.output
    rw [charge, ← ClassLiveReceipt.follow_append, ← List.flatMap_append]
    exact congrArg (fun events => spec c events out) (repeat_events c i prior).symm

private theorem spec_bind (c : ScopedFrames.Context mir) (events : List RecursiveCleanup.Event)
    (out : Attempt) (k : Attempt → ClassLiveReceipt.Receipt α) :
    (spec c events out).bind k = follow c.fails (events.flatMap c.cost) (k out) := by
  rw [spec, ClassLiveReceipt.follow_bind]
  rfl

private theorem cat_failure_cost (c : ScopedFrames.Context mir) (i count : Nat) (e : ParserSites.Fault) :
    (RecursiveCleanup.failed (α := Sequence) RecursiveCleanup.canonical.catFailure 33 ⟨.catItems,count⟩
      c.s.state.input i e).events.flatMap c.cost = [] := rfl

theorem cat_exact (c : ScopedFrames.Context mir) (n : Nat) (leaf : Leaf) (rest : Cat)
    (ih : LeafOK c n leaf) (tail : CatOK c n rest) : CatOK c (n+1) (cat c leaf rest) := by
  intro stack call i parts
  let cur := LeafFrames.cursor c.image
  have curSame : c.im.base.base.norm.classes.sh.esc.cls.cursor = cur := by
    change _ = c.image.base.charset.norm.classes.sh.esc.cls.cursor
    rw [c.same]
  change (cat c leaf rest stack call i parts).erase = spec c
    (ParserAllocation.sequence RecursiveCleanup.canonical c.im.base.base.norm.classes.sh.esc.cls.cursor
      c.p c.s.state (timeline c n).leaf (timeline c n).cat i parts.length).events
    (NativeVectorFrames.cat c.program cur c.s
      (fun j => QuantFrames.lift c.program c.image c.p c.s j ((native c n).leaf j))
      (native c n).cat call i parts)
  unfold cat NativeVectorFrames.cat ParserAllocation.sequence RecursiveCleanup.sequence
  rw [curSame]
  dsimp only
  rcases NestedFrames.concat_decision cur c.s i with stop|proceed
  · rw [stop]
    cases parts with
    | nil => rfl
    | cons _ parts => cases parts <;> rfl
  · rw [proceed]
    rw [← NestedFrames.quantifier_agreement c.image]
    change ((repeatAt c (.concat :: stack) leaf i).bind _).erase = spec c
      (Run.prepend (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar
        c.p c.s.state.input i ((timeline c n).leaf i)).events (_ : Run Sequence)).events _
    rw [Step.erase_bind]
    obtain ⟨⟨log, returned⟩, erased⟩ := repeatAt_exact c n leaf ih (.concat :: stack) i
    rw [erased, returned, spec_bind]
    have canonical := Concatenation.admitted cur.lexical.parser.base.concatenated
    rw [canonical]
    generalize RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar
      c.p c.s.state.input i ((timeline c n).leaf i) = repeated
    cases repeated.output with
    | error _ =>
      have edge : Parser.branchTarget Concatenation.canonical.result "1" = some 14 := rfl
      simp only [raw, Except.mapError, edge, ite_true, Step.erase_pure, spec,
        RecursiveCleanup.Run.prepend, List.flatMap_append, cat_failure_cost, List.append_nil]
    | ok tree =>
      have edge : Parser.branchTarget Concatenation.canonical.result "0" = some 13 := rfl
      simp only [raw, Except.mapError, edge, ite_true, Step.erase_issue, Step.erase_bind]
      rw [tail stack call tree.next (parts ++ [tree.expr]), spec_bind]
      simp only [Step.erase_pure, List.length_append, List.length_singleton, spec, RecursiveCleanup.Run.prepend,
        RecursiveCleanup.Run.map, List.flatMap_append, List.flatMap_cons]
      rw [ClassLiveReceipt.follow_append]
      rfl

private theorem repeat_return (c : ScopedFrames.Context mir) (stack : Stack) (i : Nat)
    (atom out : Attempt) (ran : (LiveClassRepeat.repeatValue c stack i atom).output = .ok out) :
    NativeQuantSpan.lift c.code c.program c.image c.p c.s i atom = out := by
  have read : ((LiveClassRepeat.repeatValue c stack i atom).erase).output = .ok out := by
    rw [Journal.Receipt.erase, ran]
    rfl
  rw [LiveClassRepeat.erase_repeatValue, ClassLiveReceipt.follow_find] at read
  cases checked : (LiveClassRepeat.attemptCost c atom).find? c.fails with
  | none =>
    rw [checked] at read
    exact Except.ok.inj read
  | some _ => rw [checked] at read; contradiction

theorem repeat_progress (c : ScopedFrames.Context mir) (stack : Stack) (i : Nat) (base : Parsed)
    (trace : NestedFrames.Trace) (extent : NativeQuantSpan.BaseExtent c.s i base)
    (within : base.next ≤ c.s.state.input.toList.length) (tree : Parsed) (log : NestedFrames.Trace)
    (ran : (LiveClassRepeat.repeatValue c stack i (some (.ok base,trace))).output = .ok (some (.ok tree,log))) :
    base.next ≤ tree.next := by
  have got := repeat_return c stack i _ _ ran
  rw [NativeQuantSpan.lift_exact c.code c.program c.image c.p c.s i _ (fun b _ eq =>
    have same : base = b := Except.ok.inj (Prod.mk.inj (Option.some.inj eq)).1
    same ▸ extent)] at got
  have result := QuantFrames.lift_exact c.decoded c.image c.p c.s i (some (.ok base,trace))
    ⟨.ok base,trace.events⟩ rfl
  rw [got] at result
  have answer := (Prod.mk.inj (Option.some.inj result)).1.symm
  change raw (RecursiveCleanup.repeatValue RecursiveCleanup.canonical c.image.base.number.grammar
    c.p c.s.state.input i ⟨.ok base,trace.events⟩).output = .ok tree at answer
  rw [RecursiveCleanup.repeat_output, Repetition.after_atom_exact c.image.base.number.grammarChecked] at answer
  exact (NestedProgress.repeat_le c.p c.s.state.input base tree within
    (NativeVectorFrames.from_raw_ok _ tree answer)).1

theorem repeat_failed (c : ScopedFrames.Context mir) (stack : Stack) (i : Nat)
    (e : MatchRelA4Unsupported.FrontendError) (trace : NestedFrames.Trace) (tree : Parsed)
    (log : NestedFrames.Trace)
    (ran : (LiveClassRepeat.repeatValue c stack i (some (.error e,trace))).output = .ok (some (.ok tree,log))) :
    False := by
  have got := repeat_return c stack i _ _ ran
  have grammar := (Repetition.decode_iff.mp c.image.base.number.grammarChecked).2.1
  have program := (ParserReleases.decode_exact c.decoded).1
  simp only [NativeQuantSpan.lift, Bind.bind, Option.bind_some, NativeQuantSpan.run,
    grammar, program] at got
  change some ((.error e : NestedFrames.Answer), _) = some (.ok tree,log) at got
  cases got

end RegexRel.SourceMatch.Trust.Live
