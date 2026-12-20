module

public import RegexRel.SourceMatch.EpsilonPin

/-!
# Exact worklist event counts

Count visits to the two push sites (12 and 23), the pop site (13) and the
successful row read (15) directly on the checked path. Repeated paths and
cycles cannot cause a second push of a previously visited ID.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Epsilon

open RustNfaArena (Nfa)
open MatchRelA4ClosureStorage (arrayPop)

variable {pc mid exit : Nat} {α β : Type}

theorem Run.prepend_trace (s : Segment pc mid) (r : Run mid exit α) :
    (r.prepend s).trace = s.entered ++ r.trace := by cases r <;> rfl

theorem Run.split_success {r : Run pc mid α} {f : α → Run mid exit β} {y : β}
    (h : (r.andThen f).result = some y) :
    ∃ x, r.result = some x ∧ (f x).result = some y ∧
      (r.andThen f).trace = r.trace ++ (f x).trace := by
  cases r with
  | stop => contradiction
  | ok s x =>
    change ((f x).prepend s).result = _ at h
    rw [Run.prepend_result] at h
    exact ⟨x,rfl,h,Run.prepend_trace s _⟩

def pushes (trace : List Nat) := trace.count 12 + trace.count 23

theorem pushes_append (left right : List Nat) :
    pushes (left ++ right) = pushes left + pushes right := by
  simp only [pushes, List.count_append]
  omega

def marked (w : Frame) := w.flags.toList.count true

theorem changed_count (xs : List Bool) (i : Nat) (read : xs[i]? = some false) :
    (xs.set i true).count true = xs.count true + 1 := by
  induction xs generalizing i with
  | nil => simp at read
  | cons b xs ih =>
    cases i with
    | zero =>
      simp at read
      subst b
      simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at read
      rw [List.set_cons_succ, List.count_cons, ih i read, List.count_cons]
      omega

def ScanBalance (w v : Frame) (tr : List Nat) (exits : Nat) : Prop :=
  v.pending.size = w.pending.size + pushes tr ∧
  marked v = marked w + pushes tr ∧
  tr.count 15 = 0 ∧ tr.count 13 = exits

theorem visit_balance (p : Site) {w v : Frame} {slots id : Nat}
    (h : (visit p slots id w).result = some v) :
    ScanBalance w v (visit p slots id w).trace 0 := by
  cases read : w.flags[id]? with
  | none => simp [visit, read, Run.result] at h
  | some bit =>
    cases bit with
    | true =>
      simp [visit, read, Run.result] at h
      subst v
      cases p <;> simp [visit, read, ScanBalance, Run.trace, Segment.chain, present, duplicate,
        pushes]
    | false =>
      by_cases room : w.pending.size < slots
      · simp [visit, read, room, Run.result] at h
        subst v
        have change := changed_count w.flags.toList id (by simpa using read)
        cases p <;> simp [visit, read, room, ScanBalance, Run.trace, Segment.chain, present, mark,
          repeatLoop, pushes, marked, change]
      · simp [visit, read, room, Run.result] at h

theorem scan_balance (p : Site) {w v : Frame} {slots : Nat} {ids : List Nat}
    (h : (scan p slots ids w).result = some v) :
    ScanBalance w v (scan p slots ids w).trace 1 := by
  induction ids generalizing w with
  | nil =>
    have same : w = v := Option.some.inj h
    subst v
    cases p <;> simp [ScanBalance, scan, Run.trace, exhausted, pushes]
  | cons id ids ih =>
    rw [scan] at h ⊢
    obtain ⟨x, head, tail, path⟩ := Run.split_success h
    obtain ⟨sp, sm, sr, se⟩ := visit_balance p head
    obtain ⟨tp, tm, tr, te⟩ := ih tail
    rw [path]
    simp only [ScanBalance, pushes_append, List.count_append, sp, sm, sr, se, tp, tm, tr, te,
      Nat.zero_add, Nat.add_assoc]
    simp


def DrainBalance (w v : Frame) (tr : List Nat) (fuel : Nat) : Prop :=
  tr.count 15 = w.pending.size + pushes tr ∧
  marked v = marked w + pushes tr ∧
  tr.count 13 = tr.count 15 ∧ tr.count 15 ≤ fuel ∧ v.pending.size = 0

theorem pop_shape {a rest : Array Nat} {id : Nat} (popped : arrayPop a = some (id,rest)) :
    a.size = rest.size + 1 := by
  have last : a.back? = some id := by
    simpa [arrayPop] using congrArg (Option.map Prod.fst) popped
  obtain ⟨base,rfl⟩ := Array.back?_eq_some_iff.mp last
  simp [arrayPop] at popped
  simp [← popped]

theorem pop_empty {a : Array Nat} (done : arrayPop a = none) : a.size = 0 := by
  have endOfStack : a.back? = none := by simpa [arrayPop] using done
  rw [Array.back?_eq_none_iff.mp endOfStack]
  rfl

theorem drain_balance {g : Nfa} {w v : Frame} {slots fuel : Nat}
    (h : (drain g slots fuel w).result = some v) :
    DrainBalance w v (drain g slots fuel w).trace fuel := by
  induction fuel generalizing w with
  | zero =>
    by_cases done : w.pending.size = 0
    · simp [drain,done,Run.result] at h
      subst v
      simp [drain,done,DrainBalance,Run.trace,pushes]
    · simp [drain,done,Run.result] at h
  | succ n ih =>
    rw [drain] at h ⊢
    cases p : arrayPop w.pending with
    | none =>
      rw [p] at h
      have same : w = v := Option.some.inj h
      subst v
      simp [DrainBalance, Run.trace, pushes, pop_empty p]
    | some pair =>
      obtain ⟨id,rest⟩ := pair
      rw [p] at h
      dsimp only at h ⊢
      cases rowRead : g.states.toArray[id]? with
      | none => rw [rowRead] at h; contradiction
      | some row =>
        rw [rowRead] at h
        dsimp only at h ⊢
        erw [Run.prepend_result] at h
        obtain ⟨after, scanned, ran, path⟩ := Run.split_success h
        obtain ⟨s1,s2,s3,s4⟩ := scan_balance .target scanned
        obtain ⟨t1,t2,t3,t4,t5⟩ := ih ran
        have size := pop_shape p
        erw [Run.prepend_trace, path]
        simp only [Site.next] at s1 s2 s3 s4
        change marked after = marked w + _ at s2
        simp only [DrainBalance, pushes_append, List.count_append, s1, s2, s3, s4,
          t1, t2, t3, t5, size]
        simp only [show pushes [14,15,16,17,18] = 0 from rfl,
          show List.count 15 [14,15,16,17,18] = 1 from rfl,
          show List.count 13 [14,15,16,17,18] = 0 from rfl]
        simp only [and_true]
        omega


theorem enumerate_length (flags : List Bool) (startIndex : Nat) :
    (enumerate startIndex flags).length = flags.count true := by
  rw [enumerate_eq]
  induction flags generalizing startIndex with
  | nil => rfl
  | cons b more ih => cases b <;> simp [MatchRelA4Closure.collect, ih]

def Accounting (count : Nat) (ids tr : List Nat) : Prop :=
  pushes tr = ids.length ∧ tr.count 15 = ids.length ∧
  tr.count 13 = ids.length + 1 ∧ ids.length ≤ count

/-- Every positive pop visits one row. The only extra pop is the empty
check. Fuel counts positive pops, not bitmap probes or edge occurrences. -/
theorem execute_accounting {g : Nfa} {slots : Nat} {seeds ids : List Nat}
    (h : (execute g slots seeds).result = some ids) :
    Accounting g.states.length ids (execute g slots seeds).trace := by
  unfold execute at h ⊢
  simp only [List.size_toArray] at h ⊢
  erw [Run.prepend_result] at h
  obtain ⟨v, drained, output, joined⟩ := Run.split_success h
  obtain ⟨w, scanned, ran, path⟩ := Run.split_success drained
  obtain ⟨s1, s2, s3, s4⟩ := scan_balance .seed scanned
  obtain ⟨d1, d2, d3, d4, _⟩ := drain_balance ran
  have size : ids.length = marked v := by
    have emitted : enumerate 0 v.flags.toList = ids := Option.some.inj output
    rw [← emitted]
    exact enumerate_length _ _
  have initial (n : Nat) : marked ⟨Array.replicate n false,#[]⟩ = 0 := by
    simp [marked, List.count_eq_zero]
  simp only [Site.next, initial, Array.size_empty, Nat.zero_add] at s1 s2 s3 s4
  erw [Run.prepend_trace, joined, path]
  simp only [Accounting, pushes_append, List.count_append,
    show pushes [1,2,3,4,5] = 0 from rfl,
    show List.count 15 [1,2,3,4,5] = 0 from rfl,
    show List.count 13 [1,2,3,4,5] = 0 from rfl,
    show pushes (finish v).trace = 0 from rfl,
    show (finish v).trace.count 15 = 0 from rfl,
    show (finish v).trace.count 13 = 0 from rfl,
    Nat.add_zero, Nat.zero_add, s3, s4]
  omega


/-- Both iterator specializations terminate with precisely one push and
one positive pop per reachable state, plus the final empty pop. -/
theorem closure_checked {rs : RustNfaArena.Resources} {g : Nfa} (wf : RustNfaArena.NfaWF rs g)
    {slots : Nat} (room : g.states.length ≤ slots) (initial : Initial)
    (valid : ∀ id ∈ initial.iter, id < g.states.length) :
    ∃ ids, (call g slots initial).result = some ids ∧
      walk 1 0 (call g slots initial).trace = some 29 ∧
      7 ∉ (call g slots initial).trace ∧ (call g slots initial).fault = none ∧
      Accounting g.states.length ids (call g slots initial).trace ∧
      RustNfaSubset.Canonical g.states.length ids ∧ ids.Nodup ∧
      (∀ id, id ∈ ids ↔ RustNfaClosure.Reach g initial.iter id) ∧
      ∀ q : Fin g.states.length, q.val ∈ ids ↔
        q ∈ (RustNfaArena.interpret g wf).toMathlib.εClosure {p | p.val ∈ initial.iter} := by
  obtain ⟨ids, ran, path, live, safe, order, distinct, _, reachable, semantic⟩ :=
    closure_reaches wf room initial valid
  exact ⟨ids, ran, path, live, safe, execute_accounting ran, order, distinct, reachable, semantic⟩

namespace Controls

def cyclic : Nfa := ⟨[⟨[1,1,0],[]⟩,⟨[2],[]⟩,⟨[0,1],[]⟩,⟨[],[]⟩],0,2⟩
def dangling : Nfa := ⟨[⟨[1],[]⟩],0,0⟩

theorem cyclic_admitted : RustNfaArena.NfaWF ⟨4,6,6⟩ cyclic :=
  (RustNfaArena.checkNfa_iff _ _).mp (by decide +kernel)

theorem repeated_paths :
    start cyclic 4 = some [0,1,2] ∧
    close cyclic 4 [2,0,2] = some [0,1,2] ∧
    (execute cyclic 4 [2,0,2]).trace.count 12 = 2 ∧
    (execute cyclic 4 [2,0,2]).trace.count 23 = 1 ∧
    (execute cyclic 4 [2,0,2]).trace.count 13 = 4 := by
  decide +kernel

theorem no_seeds :
    close cyclic 4 [] = some [] ∧
    (execute cyclic 4 []).trace = [1,2,3,4,5,6,9,13,14,24,25,26,27,28,29] := by
  decide +kernel

theorem error_sites :
    (execute cyclic 4 [4]).fault = some (8, .bitmap 4) ∧
    (execute cyclic 1 [1,2]).fault = some (12, .stack 1) ∧
    (execute dangling 1 [0]).fault = some (20, .bitmap 1) ∧
    RustNfaArena.checkNfa ⟨1,1,1⟩ dangling = false ∧ start dangling 1 = none := by
  decide +kernel

end Controls
end RegexRel.SourceMatch.Epsilon
