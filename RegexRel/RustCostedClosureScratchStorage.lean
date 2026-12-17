module

public import RegexRel.RustCostedLiveTracePrefixSplit
public import RegexRel.RustCostedClosure

@[expose] public section

namespace RegexRel.RustCostedClosureScratchStorage

open RustNfaClosure (Worklist mark scan drain initial)
open RustNfaArena (Nfa readState)

structure ScratchBound (states capacity : Nat) (work : Worklist) : Prop where
  marks_exact : work.marks.length = states
  pending_bounded : work.pending.length ≤ capacity

def scratchCells (work : Worklist) : Nat := work.marks.length + work.pending.length

theorem mark_preserves_scratch_bound {states capacity id : Nat} {work next : Worklist}
    (safe : ScratchBound states capacity work) (marked : mark capacity id work = some next) :
    ScratchBound states capacity next := by
  unfold mark at marked
  split at marked
  · cases marked
  · cases Option.some.inj marked
    exact safe
  · split at marked
    · next room =>
      cases Option.some.inj marked
      constructor
      · simpa only [List.length_set] using safe.marks_exact
      · simpa only [List.length_cons] using Nat.succ_le_of_lt room
    · cases marked

theorem scan_preserves_scratch_bound {states capacity : Nat} (items : List Nat) {work next : Worklist}
    (safe : ScratchBound states capacity work) (scanned : scan capacity items work = some next) :
    ScratchBound states capacity next := by
  induction items generalizing work with
  | nil =>
    cases Option.some.inj scanned
    exact safe
  | cons id rest ih =>
    obtain ⟨marked,one,rest⟩ := Option.bind_eq_some_iff.mp scanned
    exact ih (mark_preserves_scratch_bound safe one) rest

theorem drain_preserves_scratch_bound (graph : Nfa) {states capacity : Nat} (fuel : Nat)
    {work next : Worklist} (safe : ScratchBound states capacity work)
    (drained : drain graph capacity fuel work = some next) :
    ScratchBound states capacity next := by
  induction fuel generalizing work with
  | zero =>
    unfold drain at drained
    split at drained
    · cases Option.some.inj drained
      exact safe
    · cases drained
  | succ fuel ih =>
    cases pending : work.pending with
    | nil =>
      have equal : work = next := by simpa only [drain,pending,Option.some.injEq] using drained
      exact equal ▸ safe
    | cons id rest =>
      have trace : (do
          let node ← readState graph.states id
          let marked ← scan capacity node.epsilon {work with pending := rest}
          drain graph capacity fuel marked) = some next := by
        simpa only [drain,pending] using drained
      obtain ⟨node,_,continued⟩ := Option.bind_eq_some_iff.mp trace
      obtain ⟨marked,scanned,remaining⟩ := Option.bind_eq_some_iff.mp continued
      have afterPop : ScratchBound states capacity {work with pending := rest} := by
        refine ⟨safe.marks_exact,?_⟩
        have bound := safe.pending_bounded
        rw [pending,List.length_cons] at bound
        exact Nat.le_of_succ_le bound
      exact ih (scan_preserves_scratch_bound node.epsilon afterPop scanned) remaining

theorem closure_scratch_cells_bounded (graph : Nfa) (capacity : Nat) (seeds : List Nat)
    {seeded closed : Worklist}
    (admitted : scan capacity seeds (initial graph.states.length) = some seeded)
    (computed : drain graph capacity graph.states.length seeded = some closed) :
    scratchCells seeded ≤ graph.states.length + capacity ∧
      scratchCells closed ≤ graph.states.length + capacity := by
  have start : ScratchBound graph.states.length capacity (initial graph.states.length) := by
    constructor <;> simp [initial]
  have seededBound := scan_preserves_scratch_bound seeds start admitted
  have closedBound := drain_preserves_scratch_bound graph _ seededBound computed
  exact ⟨Nat.add_le_add seededBound.marks_exact.le seededBound.pending_bounded,
    Nat.add_le_add closedBound.marks_exact.le closedBound.pending_bounded⟩

end RegexRel.RustCostedClosureScratchStorage
