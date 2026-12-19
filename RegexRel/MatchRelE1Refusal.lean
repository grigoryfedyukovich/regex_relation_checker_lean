module

public import RegexRel.MatchRelE1KeyAccounting

@[expose] public section
namespace RegexRel.MatchRelE1

open RustNfaMatch

/-- On a timely path, the first excessive prefix determines the refused
successor and the exact installed set and charges at the stop. -/
theorem loop_prefix_limit {g slots cap deadline clock w p keys} (n : Nat)
    (path : Route g slots p.subset w keys) (registered : p.subset ∈ p.seen)
    (active : n < w.length)
    (fit : ∀ j ≤ n, (p.seen ∪ (keys.take (j + 1)).toFinset).card ≤ cap)
    (excess : cap < (p.seen ∪ (keys.take (n + 2)).toFinset).card)
    (timely : ∀ j ≤ n, clock (p.cursor + j) < deadline) :
    ∃ report refused,
      loop g slots cap deadline clock w p = some report ∧
      report.stop = .stateLimit refused ∧ keys[n + 1]? = some refused ∧
      report.position.seen = p.seen ∪ (keys.take (n + 1)).toFinset ∧
      report.position.seen.card = cap ∧ refused ∉ report.position.seen ∧
      report.polls = p.cursor + n + 1 ∧ report.transitions = report.polls := by
  induction n generalizing w p keys with
  | zero =>
    cases path with
    | done => simp at active
    | @next _ next c rest tail moved later =>
      have head : tail[0]? = some next := by cases later <;> rfl
      have one : tail.take 1 = [next] := by cases later <;> rfl
      have before : p.seen ∪ ((p.subset :: tail).take 1).toFinset = p.seen := by
        ext x
        simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
          Finset.insert_empty, Finset.mem_union, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun h => h.symm ▸ registered), Or.inl⟩
      have after : p.seen ∪ ((p.subset :: tail).take 2).toFinset = (advance p next).seen := by
        ext x
        simp only [List.take_succ_cons, one, List.toFinset_cons, List.toFinset_nil,
          Finset.insert_empty, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, advance]
        grind
      have early : clock p.cursor < deadline := by simpa using timely 0 (Nat.le_refl _)
      have count := fit 0 (Nat.le_refl _)
      rw [before] at count
      rw [after, advance_card] at excess
      have fresh : next ∉ p.seen := by
        intro mem
        simp [mem] at excess
        omega
      have full : p.seen.card = cap := by
        simp only [fresh, ite_false] at excess
        omega
      refine ⟨atLimit p next, next, ?_, rfl, head, before.symm, full, fresh, ?_, rfl⟩
      · exact (loop_trace ..).mpr (.limit early moved fresh full.ge)
      · simp [atLimit]
  | succ n ih =>
    cases path with
    | done => simp at active
    | @next _ next c rest tail moved later =>
      have early : clock p.cursor < deadline := by simpa using timely 0 (Nat.zero_le _)
      have transfer (j : Nat) :
          (advance p next).seen ∪ (tail.take (j + 1)).toFinset =
          p.seen ∪ ((p.subset :: tail).take (j + 2)).toFinset := by
        have member := route_starts (route_take later j)
        ext x
        simp only [advance, List.take_succ_cons, List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert, List.mem_toFinset]
        grind
      have afterFit : ∀ j ≤ n, ((advance p next).seen ∪
          (tail.take (j + 1)).toFinset).card ≤ cap := by
        intro j bound
        rw [transfer]
        exact fit (j + 1) (by omega)
      have room : next ∈ p.seen ∨ p.seen.card < cap := by
        by_cases old : next ∈ p.seen
        · exact Or.inl old
        have bound := (Finset.card_le_card Finset.subset_union_left).trans (afterFit 0 (Nat.zero_le _))
        rw [advance_card, ite_eq_right old] at bound
        exact Or.inr (by omega)
      obtain ⟨r,refused,ran,stop,ref,keyset,count,fresh,polls,trans⟩ :=
        ih later (by simp [advance]) (by simp at active; omega) afterFit
          (by rw [transfer]; exact excess)
          (fun j bound => by
            simpa [advance, Nat.add_assoc, Nat.add_comm 1] using timely (j + 1) (by omega))
      refine ⟨r,refused,?_,stop,ref,keyset.trans (transfer n),count,fresh,?_,trans⟩
      · exact (loop_trace ..).mpr (.take early moved room ((loop_trace ..).mp ran))
      · simpa [advance, Nat.add_assoc, Nat.add_comm 1] using polls

/-- Once the refused scalar's observation has been supplied, every later
clock observation can change without changing the worker's report. -/
theorem loop_limit_clock_suffix {g slots cap deadline clock w p report refused}
    (ran : loop g slots cap deadline clock w p = some report)
    (limit : report.stop = .stateLimit refused)
    {later : Nat → Nat} (same : ∀ j ≤ report.position.cursor, later j = clock j) :
    loop g slots cap deadline later w p = some report := by
  have trace := (loop_trace ..).mp ran
  clear ran
  apply (loop_trace ..).mpr
  induction trace with
  | finish => cases limit
  | timeout => cases limit
  | @limit p c rest next timely moved fresh full =>
    exact .limit (by rw [same p.cursor (Nat.le_refl _)]; exact timely) moved fresh full
  | @take p c rest next report timely moved room tail ih =>
    have lower := (trace_resource_contract tail).2.1
    have eq := same p.cursor (by change p.cursor + 1 ≤ _ at lower; omega)
    exact .take (eq ▸ timely) moved room (ih limit same)

end RegexRel.MatchRelE1
