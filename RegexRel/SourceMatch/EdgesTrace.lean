module

public import RegexRel.SourceMatch.Edges

/-!
# Successful step, callback counts and controls

Trace rows are in subset order and have one arm for each transition,
including the short-circuit cases. The final caller blocks include the
owned-vector closure call and the subsequent local drop.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Edges

open RustNfaArena (Nfa NfaWF Resources interpret)
open RustNfaSubset (Canonical)
open RustNfaStep (represented)
open MatchRelA1MirDecode (Lookup)

variable {g : Nfa} {rs : Resources} {src mir : ByteArray} {p : Lookup} {f : Service}
  {mem : Memory}

theorem step_trace (wf : NfaWF rs g) (bound : Binding.load src mir = some p)
    (valid : Service.Valid f) (rep : Represents mem g) {slots : Nat} (room : g.states.length ≤ slots)
    (ids : List Nat) (ch : Scalar) (canonical : Canonical g.states.length ids) :
    ∃ trace work next,
      rows f mem g slots ch ids (initial g) = some (trace,work) ∧
      Path 3 0 (blocks trace).tail ∧ 7 ∉ blocks trace ∧
      List.Forall₂ (fun id path => ∃ state, g.states[id]? = some state ∧
        path.length = state.transitions.length) ids trace ∧
      work.pending.toList.Nodup ∧ work.pending.size ≤ g.states.length ∧
      (∀ id, id ∈ work.pending.toList ↔ RustNfaStep.direct g ch ids id) ∧
      (Epsilon.call g slots (.owned work.pending)).result = some next ∧
      step f mem g slots ids ch = some next ∧
      Canonical g.states.length next ∧ next.Nodup ∧ next.length ≤ g.states.length ∧
      (∀ id, id ∈ next ↔ RustNfaClosure.Reach g work.pending.toList id) ∧
      represented g next = (interpret g wf).toMathlib.stepSet (represented g ids) ch ∧
      acceptCall g next = .ok (next.length-1,decide (g.accept ∈ next)) := by
  obtain ⟨trace,work,scan,shape,unique,size,inside,hits⟩ :=
    targets_total wf bound valid rep room ids canonical.2 ch
  obtain ⟨next,run,ordered,distinct,len,reaches⟩ :=
    RustNfaSubset.closure_canonical rs g wf slots room work.pending.toList inside
  have closed := (Epsilon.close_eq g slots work.pending.toList).trans run
  have stepped : step f mem g slots ids ch = some next := by
    rw [step, targets,scan,Option.map_some,Option.bind_some]
    exact closed
  obtain ⟨result,executed,_,same⟩ := step_semantics wf bound valid rep room ids ch canonical
  have sameId := Option.some.inj (stepped.symm.trans executed)
  subst result
  refine ⟨trace,work,next,scan,(step_path trace).1,(step_path trace).2,shape,unique,size,hits,
    ?_,stepped,ordered,distinct,len,reaches,same,(accept_exact g next ordered).1⟩
  simpa only [Epsilon.close, Array.toArray_toList] using closed


open RustNfaStep.Controls (graph snow ascii)

/-- Two equal snow-labelled transitions exercise two distinct iterator
positions and only one push. State 2 is reached via the epsilon edge. -/
theorem duplicate_path (swapped : Bool) :
    rows binary (packed swapped) graph 3 snow [0] (initial graph) =
      some ([[.fresh,.duplicate]],⟨#[false,true,false],#[1]⟩) ∧
    step binary (packed swapped) graph 3 [0] snow = some [1,2] := by
  cases swapped <;> constructor <;> cbv

theorem misses_and_empty :
    rows binary (packed false) graph 3 ascii [0] (initial graph) =
      some ([[.miss,.miss]],initial graph) ∧
    step binary (packed false) graph 3 [0] ascii = some [] ∧
    step binary (packed false) graph 3 [] snow = some [] ∧
    step binary (packed false) graph 3 [3] snow = none :=
  by repeat' apply And.intro
     all_goals cbv


/-- A malformed graph with one target outside the bitmap is a control
only. The invalid target is left unread exactly on the miss arm. -/
def pastEnd : Nfa :=
  ⟨[⟨[],[⟨RustNfaStep.Controls.label,1⟩]⟩],0,0⟩

theorem early_guard :
    (∀ resources, ¬ NfaWF resources pastEnd) ∧
    targets binary (packed false) pastEnd 1 [0] snow = none ∧
    targets binary (packed false) pastEnd 1 [0] ascii = some [] ∧
    targets binary (packed false) graph 0 [0] snow = none ∧
    mark 1 0 ⟨#[true],#[0]⟩ = some (.duplicate,⟨#[true],#[0]⟩) := by
  constructor
  · intro resources wf
    have bad := wf.labeledTargets ⟨[],[⟨RustNfaStep.Controls.label,1⟩]⟩ List.mem_cons_self
      ⟨RustNfaStep.Controls.label,1⟩ List.mem_cons_self
    exact Nat.lt_irrefl 1 bad
  · repeat' apply And.intro
    all_goals cbv

/-- The two assertions and panic are distinguishable. Changing the
accept field to the start changes the result on a sorted subset. -/
theorem accept_controls :
    window #[] = .error .firstIndex ∧
    window #[1] = .error .secondIndex ∧
    windows [3,2,1] = .ok (1,false) ∧
    acceptCall graph [1,1] = .error .unsorted ∧
    acceptCall graph [2,1] = .error .unsorted ∧
    acceptCall graph [] = .ok (0,false) ∧
    acceptCall graph [1,2] = .ok (1,true) ∧
    acceptCall {graph with accept := graph.start} [1,2] = .ok (1,false) := by
  repeat' apply And.intro
  all_goals cbv

end RegexRel.SourceMatch.Edges
