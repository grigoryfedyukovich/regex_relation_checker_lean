module

public import RegexRel.SourceMatch.Timed

/-!
# The installed-key history of the Rust timed worker

These properties come from the actual calls to contains, len and insert.
They hold even without the semantic assumptions on the graph operations.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Timed

open MatchRelA4Matches (Methods)
open MatchRelC3Seen (Calls Laws LiveRunning)
open MatchRelC3Timed (Invocation Fault)
open MatchSource (nanos asNanos)
open RustNfaMatch (Key Report)

inductive History (cap : Nat) : Finset Key → List Action → Finset Key → Prop
  | done (s ns b) : History cap s [.done ns b] s
  | timeout (s ch p t) : History cap s [.timeout ch p t] s
  | refuse {s next} (fresh : next ∉ s) (full : cap ≤ s.card) (ch p t) :
      History cap s [.limit ch next p t] s
  | hit {s next tail final} (found : next ∈ s) (ch p)
      (continued : History cap s tail final) :
      History cap s (.pass ch next false p :: tail) final
  | insertKey {s next tail final} (fresh : next ∉ s) (room : s.card < cap) (ch p)
      (continued : History cap (insert next s) tail final) :
      History cap s (.pass ch next true p :: tail) final

variable {T : Type} {seen : Calls T} {m : Methods} {x : Invocation}

theorem History.installed_keys {cap : Nat} {s final : Finset Key} {trace : List Action}
    (h : History cap s trace final) :
    final = s ∪ (trace.filterMap Action.installed).toFinset ∧
      final.card = s.card + (trace.filterMap Action.installed).length := by
  induction h with
  | done | timeout | refuse =>
    simp only [List.filterMap_cons, Action.installed, List.filterMap_nil, List.toFinset_nil,
      Finset.union_empty, List.length_nil, Nat.add_zero, and_self]
  | hit _ _ _ _ ih => exact ih
  | @insertKey s next tail final fresh _ _ _ _ ih =>
    simp only [List.filterMap_cons, Action.installed, List.toFinset_cons, List.length_cons]
    constructor
    · rw [ih.1]
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    · rw [ih.2, Finset.card_insert_of_notMem fresh]
      omega

theorem History.charge_limit {cap : Nat} {s final : Finset Key} {trace : List Action}
    (h : History cap s trace final) (bound : s.card ≤ cap) :
    final.card ≤ cap := by
  induction h with
  | done | timeout | refuse => exact bound
  | hit _ _ _ _ ih => exact ih bound
  | insertKey fresh room _ _ _ ih =>
    apply ih
    rw [Finset.card_insert_of_notMem fresh]
    exact room

theorem History.refused_fresh {cap : Nat} {s final : Finset Key} {trace : List Action} {key : Key}
    (h : History cap s trace final) (stop : Shape trace (.stateLimit key)) :
    key ∉ final ∧ cap ≤ final.card := by
  induction h with
  | done | timeout => cases stop
  | refuse fresh full => cases stop; exact ⟨fresh,full⟩
  | hit _ _ _ _ ih | insertKey _ _ _ _ _ ih =>
    cases stop with
    | pass _ _ _ _ tail => exact ih tail

def Tracks (laws : Laws seen) (cap : Nat) (s : LiveRunning T)
    (result : Except Fault (Output T)) : Prop :=
  ∀ out, result = .ok out →
    History cap (laws.project s.seen) out.trace (laws.project out.live.state.seen)

theorem admit_tracks (laws : Laws seen) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (valid : laws.valid s.seen) (ch : Scalar) (p : Nat) (next : Key)
    (k : LiveRunning T → Except Fault (Output T))
    (cont : ∀ u, laws.valid u.seen → Tracks laws x.cap u (k u)) :
    Tracks laws x.cap s (retainKey seen x offset s ch p next k) := by
  intro out ran
  rw [retainKey, laws.containsExact _ valid, laws.lenExact _ valid, laws.cloneExact] at ran
  by_cases member : next ∈ laws.project s.seen
  · let u := {s with subset := next, cursor := s.cursor + 1}
    simp only [decide_eq_true member, ite_true] at ran
    change (k u).map _ = _ at ran
    cases moved : k u with
    | error e => simp [moved, Except.map] at ran
    | ok tail =>
      rw [moved] at ran
      obtain rfl := Except.ok.inj ran
      exact .hit member ch p (cont u valid tail moved)
  · simp only [decide_eq_false member, Bool.false_eq_true, ite_false] at ran
    by_cases full : x.cap ≤ (laws.project s.seen).card
    · simp only [ge_iff_le, ite_eq_left full, Except.ok.injEq] at ran
      subst out
      exact .refuse member full _ _ _
    · have inserted := laws.insertExact s.seen valid next
      let u := {s with subset := next, seen := (seen.insert s.seen next).2, cursor := s.cursor + 1}
      simp only [ge_iff_le, ite_eq_right full] at ran
      change (k u).map _ = _ at ran
      cases moved : k u with
      | error e => simp [moved, Except.map] at ran
      | ok tail =>
        rw [moved] at ran
        obtain rfl := Except.ok.inj ran
        have later := cont u inserted.1 tail moved
        have exactSeen : laws.project u.seen = insert next (laws.project s.seen) := inserted.2.1
        rw [exactSeen] at later
        exact .insertKey member (Nat.lt_of_not_ge full) ch p later

theorem drive_tracks (laws : Laws seen) (m : Methods) (x : Invocation) (fuel offset : Nat)
    (s : LiveRunning T) (valid : laws.valid s.seen) :
    Tracks laws x.cap s (drive seen m x fuel offset s) := by
  induction fuel generalizing offset s with
  | zero => simp [Tracks, drive]
  | succ n ih =>
    intro out ran
    cases read : Subject.read x.subject.toByteArray offset with
    | none => simp [drive, read] at ran
    | some iter =>
      cases iter with
      | none =>
        cases accepted : m.accept x.graph s.subset with
        | none => simp [drive, read, eof, accepted] at ran
        | some b =>
          simp only [drive, read, eof, accepted, Except.ok.injEq] at ran
          subst out
          exact .done _ _ _
      | some pair =>
        obtain ⟨ch, after⟩ := pair
        simp only [drive, read, attempt] at ran
        by_cases late : nanos x.samples s.reads ≥ asNanos x.deadlineMs
        · simp only [ite_eq_left late, Except.ok.injEq] at ran
          subst out
          exact .timeout _ _ _ _
        · simp only [ite_eq_right late] at ran
          by_cases overflow : (addOne s.generated).2 = true
          · simp [overflow] at ran
          cases step : m.advance x.graph x.slots s.subset ch with
          | none => simp [overflow, step] at ran
          | some next =>
            simp only [ite_eq_right overflow, step] at ran
            exact admit_tracks laws x after
              {s with reads := s.reads + 1, generated := (addOne s.generated).1}
              valid ch (nanos x.samples s.reads) next _ (ih after) out ran

theorem run_history (laws : Laws seen) {out : Output T} (ran : run seen m x = .ok out) :
    ∃ start, m.start x.graph x.slots = some start ∧
      History x.cap {start} out.trace (laws.project out.live.state.seen) := by
  cases first : m.start x.graph x.slots with
  | none => simp [run, first] at ran
  | some initial =>
    simp only [run, first] at ran
    obtain ⟨valid, rep⟩ := MatchRelC3Seen.seed_exact seen laws initial
    refine ⟨initial, rfl, ?_⟩
    rw [← rep]
    exact drive_tracks laws m x (x.subject.length + 1) 0
      ⟨initial, MatchRelC3Seen.seed seen initial, 0, 0, 0⟩ valid out ran

/-- At zero cap Rust still seeds the initial key. Every actual insertion
in the loop raises the cardinality by one. The terminal refusal excludes
the rejected successor from the final, physically stored collection. -/
theorem seen_accounting {laws : Laws seen} {out : Output T} {r : Report}
    (ran : run seen m x = .ok out) (good : Correct laws x 0 r out) :
    out.live.report.visitedStates = 1 + (out.trace.filterMap Action.installed).length ∧
    (0 < x.cap → out.live.report.visitedStates ≤ x.cap) ∧
    (∀ key, r.stop = .stateLimit key →
      key ∉ laws.project out.live.state.seen ∧ x.cap ≤ out.live.report.visitedStates) := by
  obtain ⟨start, _, h⟩ := run_history laws ran
  have projected : laws.project out.live.state.seen = r.position.seen :=
    congrArg (fun z => z.worker.position.seen) good.project
  have card : out.live.report.visitedStates = (laws.project out.live.state.seen).card := by
    rw [projected, good.observations.1]
    cases stop : r.stop with
    | decided b => cases b <;> simp [MatchRelC3Timed.projectReport, stop]
    | timeout | stateLimit => simp [MatchRelC3Timed.projectReport, stop]
  rw [card]
  refine ⟨by simpa only [Finset.card_singleton] using h.installed_keys.2,
    fun pos => h.charge_limit (by rw [Finset.card_singleton]; exact pos), ?_⟩
  intro key limit
  exact h.refused_fresh (limit ▸ good.path)

end RegexRel.SourceMatch.Timed
