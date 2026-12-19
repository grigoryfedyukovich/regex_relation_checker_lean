module

public import RegexRel.MatchArena
public import RegexRel.MatchSource

@[expose] public section

namespace RegexRel.MatchRelC1

open RustNfaArena
open MatchSource (Write destination push indexed rowWrites executeWrites flattenRows nestedRows
  blankArray reverseArray)
open MatchArena (Op Push put emitRow stream store checked blank allocate mirror reverseChecked)

def opOfWrite : Write → Op
  | .epsilon target source => ⟨target, .eps source⟩
  | .labeled target source label => ⟨target, .label ⟨label, source⟩⟩

@[simp] theorem op_destination (write : Write) : (opOfWrite write).dst = destination write := by
  cases write <;> rfl

theorem epsilon_sources (writes : List Write) (target : Nat) :
    (writes.map opOfWrite).filterMap (fun op =>
      if op.dst = target then MatchArena.epsPart op.write else none) =
    writes.filterMap (fun
      | .epsilon t source => if t = target then some source else none
      | .labeled _ _ _ => none) := by
  rw [List.filterMap_map]
  congr 1
  funext write
  cases write with
  | epsilon t source => by_cases same : t = target <;> simp [opOfWrite, MatchArena.epsPart, same]
  | labeled t source label => by_cases same : t = target <;> simp [opOfWrite, MatchArena.epsPart, same]

theorem labeled_payload (target source : Nat) (label : RustAstAdapter.CheckedSet) :
    MatchArena.labPart (opOfWrite (.labeled target source label)).write =
      some ⟨label, source⟩ := rfl

theorem row_writes_eq (source : Nat) (row : State) :
    (rowWrites source row).map opOfWrite = emitRow source row := by
  simp [rowWrites, emitRow, opOfWrite, List.map_map, Function.comp_def]

theorem rows_from_eq (offset : Nat) (rows : List State) :
    (flattenRows offset rows).map opOfWrite =
      (List.finRange rows.length).flatMap fun i => emitRow (offset + i.val) rows[i.val] := by
  induction rows generalizing offset with
  | nil => rfl
  | cons row rest ih =>
    simp only [flattenRows, List.map_append, row_writes_eq, ih, List.length_cons,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map, Fin.val_zero, Nat.add_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    apply congrArg (fun ops => emitRow offset row ++ ops)
    apply congrArg (fun f => (List.finRange rest.length).flatMap f)
    funext i
    congr 1
    omega

theorem stream_eq (graph : Nfa) :
    (flattenRows 0 graph.states).map opOfWrite = stream graph := by
  simp [rows_from_eq, stream]

theorem blank_projection (count : Nat) : (blankArray count).toList = allocate count := by
  simp [blankArray, allocate, blank]

private theorem push_eq (write : Write) (row : State) :
    push write row = put row (opOfWrite write).write := by
  cases write <;> rfl

theorem indexed_projection {array updated : Array State} {write : Write}
    (applied : indexed array write = some updated) :
    updated.toList = store array.toList (opOfWrite write) := by
  unfold indexed at applied
  split at applied
  next inside =>
    cases applied
    rw [Array.toList_set]
    apply List.ext_getElem?
    intro i
    rw [(MatchArena.store_spec _ _ i).2, List.getElem?_set, op_destination]
    by_cases same : destination write = i
    · subst i
      simp [inside, push_eq]
    · simp [same]
  · cases applied

theorem bounds_refusal (array : Array State) (write : Write) :
    indexed array write = none ↔ checked array.toList [opOfWrite write] = none := by
  by_cases inside : destination write < array.size <;> simp [indexed, checked, inside]

theorem checked_execute (array : Array State) (writes : List Write) :
    (executeWrites array writes).map Array.toList = checked array.toList (writes.map opOfWrite) := by
  induction writes generalizing array with
  | nil => rfl
  | cons write rest ih =>
    cases updated : indexed array write with
    | none =>
      have outside : ¬ destination write < array.size := by
        intro inside
        obtain ⟨after, found⟩ := (MatchSource.indexed_domain array write).mpr inside
        simp [updated] at found
      simp [executeWrites, updated, checked, outside]
    | some next =>
      have inside := (MatchSource.indexed_domain array write).mp ⟨next, updated⟩
      simp only [executeWrites, updated, Option.bind_some, List.map_cons, checked, op_destination,
        Array.length_toList, inside, ite_true]
      rw [ih, indexed_projection updated]

theorem first_refusal {array reached : Array State} {initialWrites : List Write}
    (prefixRan : executeWrites array initialWrites = some reached)
    (write : Write) (remaining : List Write) (refused : reached.size ≤ destination write) :
    checked array.toList (initialWrites.map opOfWrite) = some reached.toList ∧
      executeWrites array (initialWrites ++ write :: remaining) = none ∧
      checked array.toList ((initialWrites ++ write :: remaining).map opOfWrite) = none := by
  have initialAgreement := (checked_execute array initialWrites).symm
  rw [prefixRan] at initialAgreement
  have noWrite : indexed reached write = none := by
    simp [indexed, Nat.not_lt.mpr refused]
  have arrayStops : executeWrites array (initialWrites ++ write :: remaining) = none := by
    rw [MatchSource.execute_append]
    simp [prefixRan, executeWrites, noWrite]
  exact ⟨initialAgreement, arrayStops, (checked_execute _ _).symm.trans (by rw [arrayStops]; rfl)⟩

theorem array_eq_checked (graph : Nfa) : reverseArray graph = reverseChecked graph := by
  simp only [reverseArray, MatchSource.nested_flat, reverseChecked, ← stream_eq graph,
    ← blank_projection graph.states.length, ← checked_execute, Option.map_map, Function.comp_def]

theorem array_eq_mirror {resources : Resources} {graph : Nfa} (wf : NfaWF resources graph) :
    reverseArray graph = some (mirror graph) ∧
      (mirror graph).start = graph.accept ∧ (mirror graph).accept = graph.start := by
  rw [array_eq_checked]
  exact MatchArena.reversed_ok wf

theorem array_compressed_agrees {resources : Resources} {graph reversed : Nfa}
    (wf : NfaWF resources graph) (ran : reverseArray graph = some reversed)
    (cap deadline : Nat) (clock : RustSearchExpand.ObservationSupply) (word : List Scalar) :
    let compressed := RustReverseSearch.reversedNfa graph
    (interpret reversed (MatchSource.reverse_valid wf ran)).toMathlib.accepts =
      (interpret compressed (MatchArena.compressed_wf wf)).toMathlib.accepts ∧
      RustNfaMatch.run reversed resources.stateSlots cap deadline clock word =
        RustNfaMatch.run compressed resources.stateSlots cap deadline clock word := by
  obtain rfl := Option.some.inj (ran.symm.trans (array_eq_mirror wf).1)
  have agreement := MatchArena.same_mirror graph
  let originalSide := MatchArena.original (MatchArena.mirror_wf wf)
  let compressedSide := MatchArena.original (MatchArena.compressed_wf wf)
  exact ⟨MatchArena.language_eq agreement originalSide compressedSide,
    MatchArena.run_eq agreement originalSide compressedSide cap deadline clock word⟩

namespace Controls

def labelAC : RustAstAdapter.CheckedSet := ⟨[⟨0x61, 0x61⟩, ⟨0x63, 0x63⟩], by
  simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def labelB : RustAstAdapter.CheckedSet := ⟨[⟨0x62, 0x62⟩], by
  simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def parallelGraph : Nfa :=
  ⟨[⟨[1, 1, 0], [⟨labelAC, 1⟩, ⟨labelB, 0⟩, ⟨labelB, 1⟩, ⟨labelAC, 1⟩]⟩,
    ⟨[1, 0, 1], [⟨labelB, 1⟩, ⟨labelAC, 0⟩, ⟨labelB, 0⟩]⟩], 0, 1⟩

def parallelReversed : Nfa :=
  ⟨[⟨[0, 1], [⟨labelB, 0⟩, ⟨labelAC, 1⟩, ⟨labelB, 1⟩]⟩,
    ⟨[0, 0, 1, 1], [⟨labelAC, 0⟩, ⟨labelB, 0⟩, ⟨labelAC, 0⟩, ⟨labelB, 1⟩]⟩], 1, 0⟩

theorem parallel_wf : NfaWF ⟨2, 13, 2⟩ parallelGraph :=
  (checkNfa_iff _ _).mp (by decide +kernel)

theorem t06_vectors : reverseArray parallelGraph = some parallelReversed ∧
    mirror parallelGraph = parallelReversed := by decide +kernel

theorem t06_language (word : List Scalar) :
    word ∈ (interpret parallelReversed (MatchSource.reverse_valid parallel_wf t06_vectors.1)).toMathlib.accepts ↔
      word.reverse ∈ (interpret parallelGraph parallel_wf).toMathlib.accepts :=
  MatchSource.array_reverse_language parallel_wf t06_vectors.1 word

theorem refusal_after_valid_push :
    executeWrites (blankArray 2) [.epsilon 1 0] =
        some #[⟨[], []⟩, ⟨[0], []⟩] ∧
      checked (allocate 2) [opOfWrite (.epsilon 1 0)] = some [⟨[], []⟩, ⟨[0], []⟩] ∧
      executeWrites (blankArray 2) [.epsilon 1 0, .labeled 2 1 labelAC, .epsilon 0 1] = none ∧
      checked (allocate 2) ([.epsilon 1 0, .labeled 2 1 labelAC, .epsilon 0 1].map opOfWrite) = none :=
  by decide +kernel

end Controls

end RegexRel.MatchRelC1
