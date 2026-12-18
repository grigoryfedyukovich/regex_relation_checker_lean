module

public import RegexRel.SliceClosure

@[expose] public section
namespace RegexRel.SliceTransition

open SliceGrammar RustNfaArena MatchTransitionScan

abbrev Program := Bool × Bool × SliceMark.Program

def grammar : Codec Program :=
  pair (frame "    pub fn step(&self, subset: &[usize], ch: char) -> Vec<usize> {\n        let mut seen = vec!["
    boolean "; self.states.len()];\n        let mut targets = Vec::new();\n        for state_id in subset {\n            for transition in &self.states[*state_id].transitions {\n                if ")
    (pair (frame "" (branch 't' '!' "ransition.set.contains(ch)" "transition.set.contains(ch)") " && ")
      (frame "" (SliceMark.grammar "seen[transition.target]" "targets" "transition.target" "                ")
        "\n            }\n        }\n        self.epsilon_closure(targets)\n    }\n"))

def original : Program := (false,true,SliceMark.original)
def source := printCode grammar original

def visit (test : SliceInterval.Program) (p : Program) (slots : Nat) (c : Scalar)
    (e : Transition) (s : Scan) : Option Scan := do
  let hit ← SliceInterval.execute test e.label.val c.val
  if hit == p.2.1 then SliceMark.execute p.2.2 slots e.target s else return s

def row (test : SliceInterval.Program) (p : Program) (slots : Nat) (c : Scalar)
    (edges : List Transition) (s : Scan) :=
  edges.foldlM (fun acc e => visit test p slots c e acc) s

def rows (test : SliceInterval.Program) (p : Program) (g : Nfa) (slots : Nat) (c : Scalar)
    (ids : List Nat) (s : Scan) : Option Scan :=
  ids.foldlM (fun acc i => do
    let r ← g.states.toArray[i]?
    row test p slots c r.transitions acc) s

def execute (test : SliceInterval.Program) (closure : SliceClosure.Program) (p : Program)
    (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) := do
  let t ← rows test p g slots c ids ⟨List.replicate g.states.length p.1, []⟩
  SliceClosure.execute closure g slots t.hits

theorem short_circuit {c : Scalar} {e : Transition}
    (miss : RustNfaStep.labelMatches c e = false) (slots : Nat) (s : Scan) :
    visit SliceInterval.original original slots c e s = some s := by
  rw [visit, SliceInterval.execute_eq, MatchGuardedLookup.transition_test, miss]
  rfl

theorem row_eq (slots : Nat) (c : Scalar) (edges : List Transition) (s : Scan) :
    row SliceInterval.original original slots c edges s =
      MatchTransitionScan.row slots c edges s := by
  unfold row
  induction edges generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldlM_cons, MatchTransitionScan.row]
    simp only [visit, SliceInterval.execute_eq, MatchGuardedLookup.transition_test,
      Option.bind_eq_bind, Option.bind_some, original, SliceMark.refines] at ih ⊢
    cases RustNfaStep.labelMatches c e with
    | false => exact ih s
    | true =>
      change Option.bind (pushFresh slots e.target s) _ = Option.bind (pushFresh slots e.target s) _
      cases pushFresh slots e.target s with
      | none => rfl
      | some next => exact ih next

theorem rows_eq (g : Nfa) (slots : Nat) (c : Scalar) (ids : List Nat) (s : Scan) :
    rows SliceInterval.original original g slots c ids s =
      MatchTransitionScan.rows g slots c ids s := by
  unfold rows
  induction ids generalizing s with
  | nil => rfl
  | cons i ids ih =>
    rw [List.foldlM_cons, MatchTransitionScan.rows]
    simp only [List.getElem?_toArray, row_eq, Option.bind_eq_bind] at ih ⊢
    cases g.states[i]? with
    | none => rfl
    | some state =>
      simp only [Option.bind_some]
      cases MatchTransitionScan.row slots c state.transitions s with
      | none => rfl
      | some next => exact ih next

theorem refines (g : Nfa) (slots : Nat) (ids : List Nat) (c : Scalar) :
    execute SliceInterval.original SliceClosure.original original g slots ids c =
      MatchClosureStep.move g slots ids c := by
  unfold execute
  rw [rows_eq, MatchClosureStep.move, collect]
  simp only [SliceClosure.refines, original, Option.bind_eq_bind]
  cases MatchTransitionScan.rows g slots c ids ⟨List.replicate g.states.length false, []⟩ <;> rfl

end RegexRel.SliceTransition
