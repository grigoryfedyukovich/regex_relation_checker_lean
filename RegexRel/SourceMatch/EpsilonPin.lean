module

public import RegexRel.SourceMatch.Epsilon
public import RegexRel.SourceMatch.NfaPin

/-!
# Checking the closure against the three pinned control-flow graphs

The equality tests include destinations of invalid discriminants. A successful
trace ends in the return block and never visits the unreachable block.
The operand-to-operation interpretation still uses the pinned frontend.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Epsilon

open RustNfaArena (Nfa NfaWF Resources)
open RustNfaClosure (Reach)

theorem entry_edges (i : Nat) : entryEdges i = NfaPin.succ 0 i := by
  match i with
  | 0 | 1 | _ + 2 => rfl

theorem keep_edges (i : Nat) : keepEdges i = NfaPin.succ 2 i := by
  match i with
  | 0 | 1 | _ + 2 => rfl

set_option maxHeartbeats 800000 in
theorem all_edges (i : Nat) : edges i = NfaPin.succ 1 i := by
  by_cases inside : i < 30
  · have eq : ∀ j : Fin 30, edges j.val = NfaPin.succ 1 j.val := by decide +kernel
    exact eq ⟨i,inside⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt inside)
    rw [Nat.add_comm]
    rfl

def walk (body pc : Nat) : List Nat → Option Nat
  | [] => some pc
  | next :: more => if next ∈ NfaPin.succ body pc then walk body next more else none

theorem walk_eq (pc : Nat) (trace : List Nat) : walk 1 pc trace = follows pc trace := by
  induction trace generalizing pc with
  | nil => rfl
  | cons next more ih =>
    rw [walk, follows, all_edges, ih]

theorem no_unreachable (pc : Nat) (trace : List Nat) (returned : follows pc trace = some 29) :
    7 ∉ pc :: trace := by
  induction trace generalizing pc with
  | nil =>
    have eq : pc = 29 := Option.some.inj returned
    simp [eq]
  | cons next more ih =>
    rw [follows] at returned
    split at returned
    next allowed =>
      have ne : 7 ≠ pc := by
        rintro rfl
        simp [edges] at allowed
      simpa only [List.mem_cons, ne, false_or] using ih next returned
    next => contradiction

theorem keep_exact (state : Nat) (bit : Bool) :
    walk 2 0 [1] = some 1 ∧
    (keep (state,bit) = some state ↔ bit = true) ∧ (keep (state,bit) = none ↔ bit = false) := by
  cases bit <;> simp [keep] <;> rfl

/-- A successful closure call reaches the return block. It cannot take
the invalid discriminant edge of an iterator or stack pop. -/
theorem successful_trace {g : Nfa} {slots : Nat} {initial : Initial} {ids : List Nat}
    (success : (call g slots initial).result = some ids) :
    walk 1 0 (call g slots initial).trace = some 29 ∧
    7 ∉ (call g slots initial).trace ∧ (call g slots initial).fault = none := by
  have ⟨followsPath, noFault⟩ := Run.success success
  exact ⟨(walk_eq 0 _).trans followsPath, fun h =>
    no_unreachable 0 _ followsPath (List.mem_cons_of_mem _ h), noFault⟩

theorem failed_trace {g : Nfa} {slots : Nat} {initial : Initial}
    (failed : (call g slots initial).result = none) :
    ∃ k e, walk 1 0 (call g slots initial).trace = some k ∧
      (call g slots initial).fault = some (k,e) := by
  rw [walk_eq]
  exact Run.failure failed

theorem closure_reaches {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    {slots : Nat} (room : g.states.length ≤ slots) (initial : Initial)
    (valid : ∀ seed ∈ initial.iter, seed < g.states.length) :
    ∃ ids, (call g slots initial).result = some ids ∧
      walk 1 0 (call g slots initial).trace = some 29 ∧
      7 ∉ (call g slots initial).trace ∧ (call g slots initial).fault = none ∧
      RustNfaSubset.Canonical g.states.length ids ∧ ids.Nodup ∧ ids.length ≤ g.states.length ∧
      (∀ id, id ∈ ids ↔ Reach g initial.iter id) ∧
      ∀ q : Fin g.states.length, q.val ∈ ids ↔
        q ∈ (RustNfaArena.interpret g wf).toMathlib.εClosure {p | p.val ∈ initial.iter} := by
  obtain ⟨ids, closed, canonical, nodup, fits, reachable⟩ :=
    RustNfaSubset.closure_canonical rs g wf slots room initial.iter valid
  have ran : (call g slots initial).result = some ids :=
    (execute_eq g slots initial.iter).trans closed
  obtain ⟨ok,live,safe⟩ := successful_trace ran
  exact ⟨ids,ran,ok,live,safe,canonical,nodup,fits,reachable,fun q =>
    (reachable q.val).trans (RustNfaClosure.closure_semantics wf initial.iter q)⟩

theorem start_reaches {rs : Resources} {g : Nfa} (wf : NfaWF rs g)
    {slots : Nat} (room : g.states.length ≤ slots) :
    walk 0 0 [1] = some 1 ∧ ∃ ids, start g slots = some ids ∧
      walk 1 0 (call g slots (.singleton g.start)).trace = some 29 ∧
      RustNfaSubset.Canonical g.states.length ids ∧
      ∀ id, id ∈ ids ↔ Reach g [g.start] id := by
  obtain ⟨ids, ran, path, _, _, canonical, _, _, reachable, _⟩ :=
    closure_reaches wf room (.singleton g.start) (by simpa [Initial.iter] using wf.startValid)
  exact ⟨rfl, ids, ran, path, canonical, reachable⟩

end RegexRel.SourceMatch.Epsilon
