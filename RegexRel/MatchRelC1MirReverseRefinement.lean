module

public import RegexRel.MatchRelC1MirReverseCaptured

@[expose] public section
namespace RegexRel.MatchRelC1MirReverse

open RustAstAdapter (CheckedSet)
open RustNfaArena (Nfa NfaWF Resources State Transition interpret)
open MatchSource (blankArray nestedRows reverseArray rowWrites)
open MatchRelC1MirReverseCaptured

/-- The captured loops produce the exact array of the established checked
    reversal, including duplicate epsilon entries and ordered labeled pushes. -/
theorem captured_rows_exact (cloneLabel : CheckedSet → CheckedSet)
    (cloneExact : ∀ label, cloneLabel label = label) (source : Nat) (rows : List State)
    (states : Array State) :
    reversed.rows cloneLabel source rows states = nestedRows source rows states := by
  induction rows generalizing source states with
  | nil => rfl
  | cons row rest ih =>
    have writes : row.epsilon.map (reversed.epsilonWrite source) ++
        row.transitions.map (reversed.labelWrite cloneLabel source) = rowWrites source row := by
      have epsilon : reversed.epsilonWrite source = (fun t => MatchSource.Write.epsilon t source) := rfl
      have labeled : reversed.labelWrite cloneLabel source =
          (fun e => MatchSource.Write.labeled e.target source e.label) := by
        funext edge
        simp [Control.labelWrite, reversed, EdgeEnd.pick, cloneExact]
      rw [rowWrites, epsilon, labeled]
    simp only [Control.rows, nestedRows, Option.bind_eq_bind, ← Option.bind_assoc,
      row_loops_writes, writes, ih]

theorem captured_reverse_exact (cloneLabel : CheckedSet → CheckedSet)
    (cloneExact : ∀ label, cloneLabel label = label) (graph : Nfa) :
    reversed.run cloneLabel graph = reverseArray graph := by
  rw [Control.run, captured_allocation, captured_rows_exact cloneLabel cloneExact]
  simp only [reverseArray, (captured_endpoints graph).1, (captured_endpoints graph).2]

theorem captured_reverse_mirror {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph)
    (cloneLabel : CheckedSet → CheckedSet) (cloneExact : ∀ label, cloneLabel label = label) :
    reversed.run cloneLabel graph = some (MatchArena.mirror graph) :=
  (captured_reverse_exact cloneLabel cloneExact graph).trans (MatchRelC1.array_eq_mirror wf).1

theorem captured_reverse_language {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph)
    (cloneLabel : CheckedSet → CheckedSet) (cloneExact : ∀ label, cloneLabel label = label) :
    reversed.run cloneLabel graph = some (MatchArena.mirror graph) ∧
      ∀ word : List Scalar,
        word ∈ (interpret (MatchArena.mirror graph) (MatchArena.mirror_wf wf)).toMathlib.accepts ↔
          word.reverse ∈ (interpret graph wf).toMathlib.accepts :=
  ⟨captured_reverse_mirror wf cloneLabel cloneExact, MatchArena.mirror_language wf⟩

namespace Controls

open MatchRelC1.Controls (parallelGraph parallelReversed)

theorem captured_parallel_vectors : reversed.run id parallelGraph = some parallelReversed :=
  (captured_reverse_exact id (fun _ => rfl) _).trans MatchRelC1.Controls.t06_vectors.1

/-- Each admitted MIR edit changes a checked result. Array projections show
    which destination or written value changed, separately for each vector. -/
theorem captured_reverse_mutations :
    let firstEpsilon := fun (result : Option Nfa) =>
      result.bind (fun graph => graph.states[0]?.map State.epsilon)
    let firstLabelTargets := fun (result : Option Nfa) =>
      result.bind (fun graph => graph.states[0]?.map (fun row => row.transitions.map Transition.target))
    shortAllocation.run id parallelGraph = none ∧
    firstEpsilon (reversed.run id parallelGraph) = some [0, 1] ∧
    firstEpsilon (epsilonIndexChanged.run id parallelGraph) = some [0, 0, 0] ∧
    firstEpsilon (epsilonValueChanged.run id parallelGraph) = some [0, 0] ∧
    firstLabelTargets (reversed.run id parallelGraph) = some [0, 1, 1] ∧
    firstLabelTargets (labelIndexChanged.run id parallelGraph) = some [0, 0, 0, 0] ∧
    firstLabelTargets (labelValueChanged.run id parallelGraph) = some [0, 0, 0] ∧
    endpointsChanged.run id parallelGraph = some {parallelReversed with start := 0, accept := 1} := by
  decide +kernel

end Controls
end RegexRel.MatchRelC1MirReverse
