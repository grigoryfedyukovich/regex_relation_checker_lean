module

public import RegexRel.MatchGuardedLookup

@[expose] public section
namespace RegexRel.MatchTransitionScan

open RustNfaArena RustNfaClosure

/-- Target order follows Vec.push. The closure worklist puts the top at the head. -/
structure Scan where
  seen : List Bool
  hits : List Nat

def view (s : Scan) : Worklist := ⟨s.seen, s.hits.reverse⟩

def pushFresh (slots id : Nat) (s : Scan) : Option Scan := do
  let old ← s.seen[id]?
  if old then some s
  else if s.hits.length < slots then some ⟨s.seen.set id true, s.hits ++ [id]⟩
  else none

theorem push_refines (slots id : Nat) (s : Scan) :
    (pushFresh slots id s).map view = mark slots id (view s) := by
  unfold pushFresh mark
  cases h : s.seen[id]? with
  | none => simp [view, h]
  | some b =>
    cases b <;> by_cases room : s.hits.length < slots <;> simp [view, h, room]

def row (slots : Nat) (c : Scalar) : List Transition → Scan → Option Scan
  | [], s => some s
  | e :: more, s => do
    let hit ← MatchGuardedLookup.eval MatchGuardedLookup.captured e.label.val c.val
    if hit then (pushFresh slots e.target s).bind (row slots c more)
    else row slots c more s

theorem row_refines (slots : Nat) (c : Scalar) (edges : List Transition) (s : Scan) :
    (row slots c edges s).map view = RustNfaStep.collectRow slots c edges (view s) := by
  induction edges generalizing s with
  | nil => rfl
  | cons e more ih =>
    simp only [row, MatchGuardedLookup.transition_test,
      RustNfaStep.collectRow, ← push_refines]
    cases hit : RustNfaStep.labelMatches c e <;>
      cases pushed : pushFresh slots e.target s <;> simp [ih]

def rows (g : Nfa) (slots : Nat) (c : Scalar) : List Nat → Scan → Option Scan
  | [], s => some s
  | i :: more, s => do
    let r ← g.states[i]?
    let next ← row slots c r.transitions s
    rows g slots c more next

theorem rows_refine (g : Nfa) (slots : Nat) (c : Scalar) (ids : List Nat) (s : Scan) :
    (rows g slots c ids s).map view = RustNfaStep.collectRows g slots c ids (view s) := by
  induction ids generalizing s with
  | nil => rfl
  | cons i more ih =>
    simp only [rows, RustNfaStep.collectRows, readState]
    cases h : g.states[i]? with
    | none => rfl
    | some r =>
      simp only [← row_refines]
      cases hr : row slots c r.transitions s <;> simp [hr, ih]

def collect (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) : Option (List Nat) :=
  (rows g slots c ids ⟨List.replicate g.states.length false, []⟩).map Scan.hits

theorem exact_targets (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :
    collect g slots ids c = RustNfaStep.targets g slots c ids := by
  let init : Scan := ⟨List.replicate g.states.length false, []⟩
  unfold RustNfaStep.targets
  rw [show initial g.states.length = view init from rfl, ← rows_refine]
  change (rows g slots c ids init).map Scan.hits = _
  cases rows g slots c ids init <;> simp [view]

end RegexRel.MatchTransitionScan
