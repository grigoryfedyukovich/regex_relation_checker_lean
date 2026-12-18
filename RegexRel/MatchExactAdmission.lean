module

public import RegexRel.MatchPolledLoop

@[expose] public section
namespace RegexRel.MatchExactAdmission

open RustNfaArena RustNfaMatch
open RustPublicParsedMatch (sourceWord)
open RustSearchExpand (ObservationSupply)
open MatchPolledLoop (backend backend_eq)

/-- The initial key is installed even if the raw cap is zero. -/
theorem effective_cap (g : Nfa) (slots cap d : Nat) (clock : ObservationSupply)
    (w : List Scalar) (p : Position) (nonempty : p.seen.Nonempty) :
    loop g slots cap d clock w p = loop g slots (max 1 cap) d clock w p := by
  induction w generalizing p with
  | nil => rfl
  | cons c rest ih =>
    have pos := Finset.card_pos.mpr nonempty
    have cut : max 1 cap ≤ p.seen.card ↔ cap ≤ p.seen.card := by omega
    rw [loop, loop]
    by_cases late : d ≤ clock p.cursor
    · simp [late]
    simp only [late, ↓reduceIte, cut, Option.bind_eq_bind]
    cases RustNfaStep.step g slots p.subset c with
    | none => rfl
    | some next =>
      have n : (advance p next).seen.Nonempty := ⟨next, by simp [advance]⟩
      simp [ih _ n]

theorem route_function {g slots start w keys} (route : Route g slots start w keys) :
    prefixStates g slots w start = some keys := by
  induction route with
  | done => rfl
  | next moved _ ih => simp [prefixStates, moved, ih]

theorem decision_facts {g slots cap d clock w p report answer}
    (trace : Trace g slots cap d clock w p report) (decision : report.stop = .decided answer)
    (registered : p.subset ∈ p.seen) :
    (∀ j, j < w.length → clock (p.cursor + j) < d) ∧
    ∃ keys, prefixStates g slots w p.subset = some keys ∧
      report.position.seen = p.seen ∪ keys.toFinset := by
  induction trace with
  | finish =>
    refine ⟨by simp, [ _ ], rfl, ?_⟩
    simp [finish, registered]
  | timeout => contradiction
  | limit => contradiction
  | @take p c rest next result timely moved _ _ ih =>
    obtain ⟨live, keys, path, seen⟩ := ih decision (by simp [advance])
    change prefixStates g slots rest next = some keys at path
    refine ⟨?_, p.subset :: keys, by simp [prefixStates, moved, path], ?_⟩
    · intro j hj
      cases j with
      | zero => simpa using timely
      | succ j =>
        simpa [advance, Nat.add_assoc, Nat.add_comm 1] using live j (by simpa using hj)
    · have present : next ∈ keys := by
        cases rest with
        | nil => simp [prefixStates] at path; simp [← path]
        | cons h t =>
          simp only [prefixStates, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at path
          obtain ⟨_, _, _, _, rfl⟩ := path
          simp
      rw [seen]
      ext x
      simp only [advance, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      grind

theorem exact_completion {r g slots cap d clock s start keys}
    (wf : NfaWF r g) (room : g.states.length ≤ slots)
    (first : RustNfaStep.startSubset g slots = some start)
    (route : Route g slots start (sourceWord s) keys) :
    (∃ report b, backend g slots cap d clock s = some report ∧ report.stop = .decided b) ↔
      keys.toFinset.card ≤ max 1 cap ∧ (∀ i, i < s.length → clock i < d) := by
  have eq : backend g slots cap d clock s =
      run g slots (max 1 cap) d clock (sourceWord s) := by
    rw [backend_eq, run, run, first]
    exact effective_cap _ _ _ _ _ _ _ ⟨start, by simp [initial]⟩
  simp only [eq, ← MatchSubjectIdentity.source_length]
  constructor
  · rintro ⟨report,b,ran,dec⟩
    have bound := (match_input_contract wf room ran).2.2.1 (by omega)
    simp only [run, first, Option.bind_eq_bind, Option.bind_some] at ran
    obtain ⟨live, actual, path, seen⟩ :=
      decision_facts ((loop_trace _ _ _ _ _ _ _ _).mp ran) dec (by simp [initial])
    have same := Option.some.inj (path.symm.trans (route_function route))
    subst actual
    rw [seen] at bound
    exact ⟨(Finset.card_le_card Finset.subset_union_right).trans bound, by simpa [initial] using live⟩
  · rintro ⟨fits,live⟩
    obtain ⟨report,b,ran,stop,_⟩ := checked_distinct_prefix_bound wf room first route fits live
    exact ⟨report,b,ran,stop⟩

def Charges (n : Nat) (report : Report) : Prop :=
  match report.stop with
  | .decided _ => report.position.cursor = n ∧ report.polls = n ∧ report.transitions = n
  | .timeout => report.position.cursor < n ∧ report.polls = report.position.cursor + 1 ∧
      report.transitions = report.position.cursor
  | .stateLimit key => report.position.cursor < n ∧ key ∉ report.position.seen ∧
      report.polls = report.position.cursor + 1 ∧ report.transitions = report.polls

theorem exact_charges {g slots cap d clock s report}
    (ran : backend g slots cap d clock s = some report) : Charges s.length report := by
  rw [backend_eq, run] at ran
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ran
  have flags := (trace_resource_contract ((loop_trace _ _ _ _ _ _ _ _).mp h)).2.2.2.2
  cases stop : report.stop <;>
    simp [stop, initial, Charges, MatchSubjectIdentity.source_length] at flags ⊢ <;> grind

end RegexRel.MatchExactAdmission
