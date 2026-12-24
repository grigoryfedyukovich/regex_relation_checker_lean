module
public import RegexRel.SourceMatch.Trust.LiveBase

/-! The class cursor trace remains increasing, including on a denied operation.
A successful continuation must start beyond the earlier openings. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Live
open NestedFrames (Attempt Trace before)
open RustParserRecursive (Parsed)

/-- The scalar interval consumed on return bounds every class opening.
A denial or syntax error still retains a strictly increasing prefix. -/
structure Flow (i : Nat) (r : Step Attempt) : Prop where
  order : r.reads.Pairwise (· < ·)
  lower : ∀ x ∈ r.reads, i ≤ x
  upper : ∀ t log, r.journal.output = .ok (some (.ok t,log)) →
    i ≤ t.next ∧ ∀ x ∈ r.reads, x < t.next

structure Closed (r : Step Attempt) : Prop where
  empty : r.reads = []
  stopped : ∀ t log, r.journal.output = .ok (some (.ok t,log)) → False

def LeafFlow (leaf : Leaf) : Prop := ∀ stack i, Flow i (leaf stack i)
def CatFlow (cat : Cat) : Prop := ∀ stack call i parts, Flow i (cat stack call i parts)
def MoreFlow (more : More) : Prop :=
  ∀ stack call i first parts, Flow i (more stack call i first parts)

variable {i j : Nat} {r : Step Attempt} {v : Attempt}

theorem Flow.weaken (h : Flow j r) (le : i ≤ j) : Flow i r :=
  ⟨h.order, fun x hx => Nat.le_trans le (h.lower x hx), fun t log out =>
    ⟨Nat.le_trans le (h.upper t log out).1, (h.upper t log out).2⟩⟩

theorem Flow.empty (h : r.reads = [])
    (endAt : ∀ t log, r.journal.output = .ok (some (.ok t,log)) → i ≤ t.next) :
    Flow i r := by
  refine ⟨by rw [h]; exact .nil, ?_, fun t log out => ⟨endAt t log out,?_⟩⟩ <;> simp [h]

theorem Flow.pure (h : ∀ (t : Parsed) log, v = some (.ok t,log) → i ≤ t.next) :
    Flow i (Step.pure v) :=
  Flow.empty rfl (fun t log e => h t log (Except.ok.inj e))

theorem Flow.none (i : Nat) : Flow i (Step.pure none) :=
  Flow.pure (by intros; contradiction)

theorem Closed.pure (h : ∀ (t : Parsed) log, v = some (.ok t,log) → False) :
    Closed (Step.pure v) := ⟨rfl, fun t log e => h t log (Except.ok.inj e)⟩

theorem Closed.none : Closed (Step.pure none) := Closed.pure (by intros; contradiction)

theorem Flow.issue {fails : ParserClassTimeline.Cut → Bool} {parents : Stack}
    {op : ParserClassTimeline.Cut} {k : Unit → Step Attempt} (h : Flow i (k ())) :
    Flow i (Step.issue fails parents op k) := by
  unfold Step.issue
  split
  · exact Flow.empty rfl (by intros; contradiction)
  · exact ⟨h.order, h.lower, h.upper⟩

/-- An arm returning an error suppresses the rest of the parser. -/
theorem Flow.bind_at {k : Attempt → Step Attempt} (h : Flow i r)
    (no : Closed (k Option.none)) (fail : ∀ e log, Closed (k (some (.error e,log))))
    (ok : ∀ t log, r.journal.output = .ok (some (.ok t,log)) →
      Flow t.next (k (some (.ok t,log)))) : Flow i (r.bind k) := by
  have stop (a : Attempt) (e : r.journal.output = .ok a) (last : Closed (k a)) :
      Flow i (r.bind k) := by
    rw [Step.bind,e]
    refine ⟨?_,?_,fun t log out => (last.stopped t log out).elim⟩
    · simpa only [last.empty, List.append_nil] using h.order
    · simpa only [last.empty, List.append_nil] using h.lower
  rcases e : r.journal.output with error | (_ | ⟨fault|t,log⟩)
  · rw [Step.bind,e]
    exact ⟨h.order,h.lower,by intros; contradiction⟩
  · exact stop _ e no
  · exact stop _ e (fail fault log)
  · have tail := ok t log e
    obtain ⟨le,bounds⟩ := h.upper t log e
    rw [Step.bind,e]
    refine ⟨List.pairwise_append.mpr ⟨h.order,tail.order,fun x hx y hy =>
      Nat.lt_of_lt_of_le (bounds x hx) (tail.lower y hy)⟩, ?_, ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (h.lower x) (fun hr => Nat.le_trans le (tail.lower x hr))
    · intro u trace out
      obtain ⟨advance,after⟩ := tail.upper u trace out
      exact ⟨Nat.le_trans le advance, fun x hx => (List.mem_append.mp hx).elim
        (fun hl => Nat.lt_of_lt_of_le (bounds x hl) advance) (after x)⟩

theorem Flow.bind {k : Attempt → Step Attempt} (h : Flow i r)
    (no : Closed (k Option.none)) (fail : ∀ e log, Closed (k (some (.error e,log))))
    (ok : ∀ t log, Flow t.next (k (some (.ok t,log)))) : Flow i (r.bind k) :=
  h.bind_at no fail (fun t log _ => ok t log)

theorem Flow.before (h : Flow i r) (log : Trace) :
    Flow i (r.bind fun out => .pure (NestedFrames.before log out)) := by
  apply h.bind
  · exact Closed.none
  · intro e tr
    apply Closed.pure
    simp [NestedFrames.before]
  · intro t tr
    apply Flow.pure
    simp [NestedFrames.before]

theorem Flow.before₂ (h : Flow i r) (log log' : Trace) :
    Flow i (r.bind fun out => .pure (NestedFrames.before log (NestedFrames.before log' out))) := by
  apply h.bind
  · exact Closed.none
  · intro e tr
    apply Closed.pure
    simp [NestedFrames.before]
  · intro t tr
    apply Flow.pure
    simp [NestedFrames.before]

end RegexRel.SourceMatch.Trust.Live
