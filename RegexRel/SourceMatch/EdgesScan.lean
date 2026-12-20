module

public import RegexRel.SourceMatch.EdgesLookup

/-!
# Nested iterators of Nfa::step

The outer iterator borrows state IDs and the inner iterator borrows
transitions in storage order. A list is the remaining suffix of an
iterator, so the only discriminants are None and Some, never bb7. The
trace records each inner branch separately, including misses and revisits.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Edges

open RustNfaArena (Nfa NfaWF Resources State Transition readState)
open MatchRelA1MirDecode (Lookup)
open MatchRelA4StepArrays (Scratch)
open MatchRelA4StepCaptured (captured)
open MatchRelA4StepRefine (lookup)
open MatchRelA4ClosureStorage (offer arrays)

variable {g : Nfa} {rs : Resources} {src mir : ByteArray} {p : Lookup} {f : Service}
  {mem : Memory} {state : State} {i : Nat}

/-- bb12-bb19. The iterator moves past each entry whatever the lookup bit. -/
def row (f : Service) (mem : Memory) (slots : Nat) (ch : Scalar) (i : Nat) :
    List Transition → Nat → Scratch → Option (List Arm × Scratch)
  | [], _, w => some ([], w)
  | e :: es, j, w => do
    let (arm, next) ← visit f mem slots ch i j e w
    let (trace, last) ← row f mem slots ch i es (j+1) next
    return (arm :: trace, last)

/-- bb5-bb8, bb10-bb11. Each ID is indexed before taking the transition
borrow. The empty outer suffix transfers ownership of targets to bb9. -/
def rows (f : Service) (mem : Memory) (g : Nfa) (slots : Nat) (ch : Scalar) :
    List Nat → Scratch → Option (List (List Arm) × Scratch)
  | [], w => some ([], w)
  | id :: ids, w => do
    let state ← g.states.toArray[id]?
    let (path, next) ← row f mem slots ch id state.transitions 0 w
    let (tail, last) ← rows f mem g slots ch ids next
    return (path :: tail, last)

def rowBlocks : List Arm → List Nat
  | [] => [12,13]
  | arm :: rest => [12,13] ++ arm.blocks ++ rowBlocks rest

def outerBlocks : List (List Arm) → List Nat
  | [] => [5,6,9,20,21]
  | path :: tail => [5,6,8,10,11] ++ rowBlocks path ++ outerBlocks tail

def blocks (trace : List (List Arm)) : List Nat := [0,1,2,3,4] ++ outerBlocks trace

theorem row_shape (f : Service) (mem : Memory) (slots : Nat) (ch : Scalar) (i : Nat)
    (es : List Transition) (j : Nat) (w : Scratch)
    {trace : List Arm} {last : Scratch} (ok : row f mem slots ch i es j w = some (trace, last)) :
    trace.length = es.length := by
  induction es generalizing trace j w with
  | nil =>
    rw [row] at ok
    exact (congrArg (fun x => x.1.length) (Option.some.inj ok)).symm
  | cons edge rest ih =>
    rw [row] at ok
    cases hv : visit f mem slots ch i j edge w with
    | none => simp [hv] at ok
    | some pair =>
      obtain ⟨arm,next⟩ := pair
      cases hr : row f mem slots ch i rest (j+1) next with
      | none => simp [hv,hr] at ok
      | some pair =>
        obtain ⟨path,updated⟩ := pair
        simp only [hv,hr,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact congrArg Nat.succ (ih _ _ hr)


/-- Every transition of every selected row was visited once, including
rows with no matching labels and rows containing only duplicate targets. -/
theorem rows_shape (f : Service) (mem : Memory) (g : Nfa) (slots : Nat) (ch : Scalar)
    (ids : List Nat) (w : Scratch) {trace : List (List Arm)} {last : Scratch}
    (ok : rows f mem g slots ch ids w = some (trace,last)) :
    List.Forall₂ (fun i path => ∃ state, g.states[i]? = some state ∧
      path.length = state.transitions.length) ids trace := by
  induction ids generalizing trace w with
  | nil =>
    rw [rows] at ok
    cases Option.some.inj ok
    exact .nil
  | cons id ids ih =>
    rw [rows, List.getElem?_toArray] at ok
    cases hs : g.states[id]? with
    | none => simp [hs] at ok
    | some state =>
      cases hr : row f mem slots ch id state.transitions 0 w with
      | none => simp [hs,hr] at ok
      | some pair =>
        obtain ⟨path,next⟩ := pair
        cases ht : rows f mem g slots ch ids next with
        | none => simp [hs,hr,ht] at ok
        | some pair =>
          obtain ⟨tail,updated⟩ := pair
          simp only [hs,hr,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
            Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          exact .cons ⟨state,hs,row_shape _ _ _ _ _ _ _ _ hr⟩ (ih _ ht)

private theorem chain {α β : Type}
    (head : Option (α × Scratch)) (tail : Scratch → Option (List β × Scratch))
    (grow : α → List β → List β) (project : Scratch → Option Scratch)
    (same : ∀ w, (tail w).map Prod.snd = project w) :
    ((do
        let (a, next) ← head
        let (path,last) ← tail next
        return (grow a path,last) : Option (List β × Scratch))).map Prod.snd =
      (head.map Prod.snd).bind project := by
  cases head with
  | none => rfl
  | some pair =>
    obtain ⟨a,next⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,← same]
    cases tail next <;> rfl


theorem row_eq (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (live : g.states[i]? = some state) (slots : Nat) (ch : Scalar)
    (es : List Transition) (j : Nat)
    (locals : ∀ k edge, es[k]? = some edge → state.transitions[j + k]? = some edge) (w : Scratch) :
    (row f mem slots ch i es j w).map Prod.snd =
      MatchRelA4StepArrays.scanRow captured lookup slots ch es w := by
  induction es generalizing j w with
  | nil => rfl
  | cons edge rest ih =>
    have here : state.transitions[j]? = some edge := locals 0 edge rfl
    have later : ∀ k e, rest[k]? = some e → state.transitions[j+1+k]? = some e := by
      intro k e stored
      rw [show j+1+k = j+(k+1) by omega]
      exact locals (k+1) e stored
    rw [row, chain _ _ List.cons _ (ih (j+1) later), visit_eq bound valid rep live here,
      MatchRelA4StepArrays.scanRow]
    cases (MatchRelA1Execute.run 7 lookup edge.label.val ch).toOption with
    | none => rfl
    | some bit => cases bit <;> rfl

theorem rows_eq (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (slots : Nat) (ch : Scalar) (ids : List Nat) (w : Scratch) :
    (rows f mem g slots ch ids w).map Prod.snd =
      MatchRelA4StepArrays.scanSubset captured lookup g slots ch ids w := by
  induction ids generalizing w with
  | nil => rfl
  | cons id ids ih =>
    rw [rows, MatchRelA4StepArrays.scanSubset, readState, List.getElem?_toArray]
    cases live : g.states[id]? with
    | none => rfl
    | some state =>
      refine (chain (row f mem slots ch id state.transitions 0 w) _ List.cons _ ih).trans ?_
      rw [row_eq bound valid rep live slots ch _ 0 (by simp)]
      rfl


def initial (g : Nfa) : Scratch := ⟨Array.replicate g.states.length false, #[]⟩

def targets (f : Service) (mem : Memory) (g : Nfa) (slots : Nat) (ids : List Nat)
    (ch : Scalar) : Option (List Nat) :=
  (rows f mem g slots ch ids (initial g)).map fun out => out.2.pending.toList

theorem targets_eq (bound : Binding.load src mir = some p) (valid : Service.Valid f)
    (rep : Represents mem g) (slots : Nat) (ids : List Nat) (ch : Scalar) :
    targets f mem g slots ids ch = RustNfaStep.targets g slots ch ids := by
  rw [← MatchRelA4StepRefine.translated_targets, ← MatchRelA4StepArrays.targets_exact]
  change _ = (MatchRelA4StepArrays.scanSubset captured lookup g slots ch ids (initial g)).map _
  rw [← rows_eq bound valid rep, Option.map_map]
  rfl

/-- The actual push sequence, prior to epsilon closure, is duplicate-free
and includes precisely the direct successors. Its size is bounded by the
state vector independently of the number of edges scanned. -/
theorem targets_total (wf : NfaWF rs g) (bound : Binding.load src mir = some p)
    (valid : Service.Valid f) (rep : Represents mem g) {slots : Nat}
    (room : g.states.length ≤ slots) (ids : List Nat)
    (inside : ∀ id ∈ ids, id < g.states.length) (ch : Scalar) :
    ∃ trace last,
      rows f mem g slots ch ids (initial g) = some (trace,last) ∧
      List.Forall₂ (fun id path => ∃ state, g.states[id]? = some state ∧
        path.length = state.transitions.length) ids trace ∧
      last.pending.toList.Nodup ∧ last.pending.size ≤ g.states.length ∧
      (∀ id ∈ last.pending.toList, id < g.states.length) ∧
      ∀ id, id ∈ last.pending.toList ↔ RustNfaStep.direct g ch ids id := by
  obtain ⟨seeds, run, distinct, range, hits⟩ :=
    RustNfaStep.targets_contract wf slots room ch ids inside
  have size := MatchRelA4ArrayReach.vector_fits distinct range
  rw [← targets_eq bound valid rep, targets] at run
  obtain ⟨⟨trace,last⟩, scanned, result⟩ := Option.map_eq_some_iff.mp run
  subst seeds
  exact ⟨trace,last,scanned,rows_shape _ _ _ _ _ _ _ scanned,distinct,
    by simpa only [Array.length_toList] using size,range,hits⟩

end RegexRel.SourceMatch.Edges
