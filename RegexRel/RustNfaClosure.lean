module

public import RegexRel.RustNfaCompile
public import RegexRel.EpsilonClosure

@[expose] public section

namespace RegexRel.RustNfaClosure

open RustNfaArena

def Epsilon (nfa : Nfa) (source target : Nat) : Prop :=
  ∃ state, readState nfa.states source = some state ∧ target ∈ state.epsilon

inductive Reach (nfa : Nfa) (seeds : List Nat) : Nat → Prop where
  | seed {id} : id ∈ seeds → Reach nfa seeds id
  | step {p q} : Reach nfa seeds p → Epsilon nfa p q → Reach nfa seeds q

structure Worklist where
  marks : List Bool
  pending : List Nat
  deriving DecidableEq

def initial (count : Nat) : Worklist := ⟨List.replicate count false, []⟩

/-- The head of the list is the Rust vector's stack top. As in Rust, set the
mark before creating the next pending item, including during seed admission. -/
def mark (capacity id : Nat) (work : Worklist) : Option Worklist :=
  match work.marks[id]? with
  | none => none
  | some true => some work
  | some false =>
    if work.pending.length < capacity then
      some ⟨work.marks.set id true, id :: work.pending⟩
    else none

def scan (capacity : Nat) : List Nat → Worklist → Option Worklist
  | [], work => some work
  | id :: rest, work => (mark capacity id work).bind (scan capacity rest)

def drain (nfa : Nfa) (capacity : Nat) : Nat → Worklist → Option Worklist
  | 0, work => if work.pending.isEmpty then some work else none
  | fuel + 1, work =>
    match work.pending with
    | [] => some work
    | id :: rest => do
      let state ← readState nfa.states id
      let next ← scan capacity state.epsilon {work with pending := rest}
      drain nfa capacity fuel next

def closureMarks (nfa : Nfa) (capacity : Nat) (seeds : List Nat) : Option (List Bool) := do
  let seeded ← scan capacity seeds (initial nfa.states.length)
  let closed ← drain nfa capacity nfa.states.length seeded
  pure closed.marks

def Marked (work : Worklist) (id : Nat) : Prop := work.marks[id]? = some true

structure Invariant (nfa : Nfa) (seeds done : List Nat) (work : Worklist) : Prop where
  size : work.marks.length = nfa.states.length
  unique : (work.pending ++ done).Nodup
  bounded : ∀ id ∈ work.pending ++ done, id < nfa.states.length
  visible : ∀ id, Marked work id ↔ id ∈ work.pending ++ done
  sound : ∀ id, Marked work id → Reach nfa seeds id

def Expanded (nfa : Nfa) (done : List Nat) (work : Worklist) : Prop :=
  ∀ origin ∈ done, ∀ target, Epsilon nfa origin target → Marked work target

theorem count_bound {nfa : Nfa} {seeds done : List Nat} {work : Worklist}
    (valid : Invariant nfa seeds done work) :
    work.pending.length + done.length ≤ nfa.states.length := by
  have subset : (work.pending ++ done).toFinset ⊆ Finset.range nfa.states.length := by
    intro id present
    exact Finset.mem_range.mpr (valid.bounded id (List.mem_toFinset.mp present))
  have card := Finset.card_le_card subset
  simpa only [List.toFinset_card_of_nodup valid.unique, List.length_append, Finset.card_range] using card

theorem mark_contract {nfa : Nfa} {seeds done : List Nat} {work : Worklist}
    (valid : Invariant nfa seeds done work) {capacity id : Nat}
    (room : nfa.states.length ≤ capacity)
    (inside : id < nfa.states.length) (reachable : Reach nfa seeds id) :
    ∃ next, mark capacity id work = some next ∧ Invariant nfa seeds done next ∧
      (∀ other, Marked next other ↔ other = id ∨ Marked work other) := by
  have markBound : id < work.marks.length := by rw [valid.size]; exact inside
  let stored := work.marks[id]
  have read : work.marks[id]? = some stored := List.getElem?_eq_getElem markBound
  cases value : stored with
  | true =>
    have wasMarked : Marked work id := read.trans (congrArg some value)
    have raw : work.marks[id]? = some true := wasMarked
    exact ⟨work, by simp [mark, raw], valid,
      fun q => ⟨Or.inr, fun possible => possible.elim (fun same => same.symm ▸ wasMarked) _root_.id⟩⟩
  | false =>
    have raw : work.marks[id]? = some false := read.trans (congrArg some value)
    have missing : ¬ Marked work id := by simp [Marked, raw]
    have absent : id ∉ work.pending ++ done := fun present => missing ((valid.visible id).mpr present)
    let next : Worklist := ⟨work.marks.set id true, id :: work.pending⟩
    have unique : (next.pending ++ done).Nodup := List.nodup_cons.mpr ⟨absent, valid.unique⟩
    have newBounded : ∀ other ∈ next.pending ++ done, other < nfa.states.length := by
      intro other present
      rcases List.mem_cons.mp present with rfl | present
      · exact inside
      · exact valid.bounded other present
    have visible : ∀ other, Marked next other ↔ other = id ∨ Marked work other := by
      intro other
      by_cases same : other = id
      · subst other
        simp [next, Marked, List.getElem?_set_self markBound]
      · simp [next, Marked, List.getElem?_set_ne (fun equal => same equal.symm), same]
    have newInv : Invariant nfa seeds done next :=
      ⟨by simp [next, valid.size], unique, newBounded,
        fun other => (visible other).trans (by simp [next, valid.visible other, List.mem_cons]),
        fun other marked => ((visible other).mp marked).elim (fun same => same.symm ▸ reachable)
          (valid.sound other)⟩
    have enough := count_bound newInv
    have space : work.pending.length < capacity := by change work.pending.length + 1 + done.length ≤ _ at enough; omega
    exact ⟨next, by simp [mark, raw, space, next], newInv, visible⟩

private theorem scan_contract {nfa : Nfa} {seeds done : List Nat}
    (targets : List Nat) {capacity : Nat} (room : nfa.states.length ≤ capacity)
    (admitted : ∀ id ∈ targets, id < nfa.states.length ∧ Reach nfa seeds id)
    (work : Worklist) (valid : Invariant nfa seeds done work) :
    ∃ next, scan capacity targets work = some next ∧ Invariant nfa seeds done next ∧
      (∀ other, Marked next other ↔ other ∈ targets ∨ Marked work other) := by
  induction targets generalizing work with
  | nil => exact ⟨work, rfl, valid, by simp⟩
  | cons id rest ih =>
    obtain ⟨range, semantic⟩ := admitted id (by simp)
    obtain ⟨updated, marked, updateValid, step⟩ := mark_contract valid room range semantic
    obtain ⟨next, scanned, finalValid, exact⟩ :=
      ih (fun other member => admitted other (List.mem_cons_of_mem _ member)) updated updateValid
    refine ⟨next, by simp [scan, marked, scanned], finalValid, ?_⟩
    intro other
    rw [exact, step, List.mem_cons]
    tauto

theorem initial_valid (nfa : Nfa) (seeds : List Nat) :
    Invariant nfa seeds [] (initial nfa.states.length) := by
  have unmarked (id : Nat) : ¬ Marked (initial nfa.states.length) id := by
    intro impossible
    have present := List.mem_of_getElem? (show (List.replicate nfa.states.length false)[id]? = some true from impossible)
    simp at present
  exact ⟨by simp [initial], by simp [initial], by simp [initial],
    fun id => by simpa [initial] using unmarked id, fun id impossible => (unmarked id impossible).elim⟩

private theorem move_to_done {nfa : Nfa} {seeds done : List Nat} {work : Worklist}
    (valid : Invariant nfa seeds done work) {id : Nat} {rest : List Nat}
    (head : work.pending = id :: rest) :
    Invariant nfa seeds (id :: done) {work with pending := rest} := by
  have reorder : List.Perm (work.pending ++ done) (rest ++ id :: done) := by
    rw [head]
    exact List.perm_middle.symm
  exact ⟨valid.size, reorder.nodup_iff.mp valid.unique,
    fun q occurs => valid.bounded q (reorder.mem_iff.mpr occurs),
    fun q => (valid.visible q).trans reorder.mem_iff, valid.sound⟩

private theorem drain_contract (resources : Resources) (nfa : Nfa) (wf : NfaWF resources nfa)
    (seeds : List Nat) (capacity : Nat) (space : nfa.states.length ≤ capacity)
    (fuel : Nat) (done : List Nat) (work : Worklist)
    (valid : Invariant nfa seeds done work) (expanded : Expanded nfa done work)
    (enough : nfa.states.length - done.length ≤ fuel) :
    ∃ next finished, drain nfa capacity fuel work = some next ∧
      next.pending = [] ∧ Invariant nfa seeds finished next ∧ Expanded nfa finished next ∧
      (∀ id, Marked work id → Marked next id) := by
  induction fuel generalizing done work with
  | zero =>
    have count := count_bound valid
    have empty : work.pending = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨work, done, by simp [drain, empty], empty, valid, expanded, fun _ h => h⟩
  | succ fuel ih =>
    cases pending : work.pending with
    | nil =>
      exact ⟨work, done, by simp [drain, pending], pending, valid, expanded, fun _ h => h⟩
    | cons id rest =>
      have enqueued : id ∈ work.pending ++ done := by simp [pending]
      have idValid := valid.bounded id enqueued
      have idMarked := (valid.visible id).mpr enqueued
      have idReach := valid.sound _ idMarked
      have rowRead := read_state_admitted nfa.states id idValid
      let row := nfa.states[id]
      have rowMember : row ∈ nfa.states := List.getElem_mem idValid
      have recorded := move_to_done valid pending
      obtain ⟨after, scanned, admitted, marks⟩ :=
        scan_contract row.epsilon space (fun target member =>
          ⟨wf.epsilonTargets row rowMember target member, .step idReach ⟨row, rowRead, member⟩⟩)
          {work with pending := rest} recorded
      have keep (q : Nat) (marked : Marked work q) : Marked after q :=
        (marks q).mpr (Or.inr marked)
      have closed : Expanded nfa (id :: done) after := by
        intro origin seen target edge
        rcases List.mem_cons.mp seen with rfl | earlier
        · obtain ⟨observed, read, member⟩ := edge
          have : observed = row := Option.some.inj (read.symm.trans rowRead)
          subst observed
          exact (marks target).mpr (Or.inl member)
        · exact keep _ (expanded _ earlier _ edge)
      have moreFuel : nfa.states.length - (id :: done).length ≤ fuel := by
        simp only [List.length_cons]
        omega
      obtain ⟨next, finished, drained, empty, result, saturated, forward⟩ :=
        ih (id :: done) after admitted closed moreFuel
      refine ⟨next, finished, ?_, empty, result, saturated, fun q known => forward q (keep q known)⟩
      simp [drain, pending, rowRead, row, scanned, drained]

theorem closure_marks_contract (resources : Resources) (nfa : Nfa) (wf : NfaWF resources nfa)
    (capacity : Nat) (space : nfa.states.length ≤ capacity)
    (seeds : List Nat) (admitted : ∀ id ∈ seeds, id < nfa.states.length) :
    ∃ marks, closureMarks nfa capacity seeds = some marks ∧ marks.length = nfa.states.length ∧
      ∀ id, marks[id]? = some true ↔ Reach nfa seeds id := by
  obtain ⟨seeded, initialized, inv, seen⟩ := scan_contract seeds space
    (fun id mem => ⟨admitted id mem, .seed mem⟩) _ (initial_valid nfa seeds)
  obtain ⟨closed, processed, drained, empty, closedInv, expanded, preserves⟩ :=
    drain_contract resources nfa wf seeds capacity space nfa.states.length [] seeded inv
      (by simp [Expanded]) (by simp)
  refine ⟨closed.marks, by simp [closureMarks, initialized, drained], closedInv.size, ?_⟩
  intro id
  refine ⟨closedInv.sound id, ?_⟩
  intro reached
  induction reached with
  | seed member => exact preserves _ ((seen _).mpr (Or.inl member))
  | step reached edge ih =>
    have origin := (closedInv.visible _).mp ih
    rw [empty, List.nil_append] at origin
    exact expanded _ origin _ edge

theorem interpreted_epsilon {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (p q : Fin nfa.states.length) :
    (interpret nfa wf).edge p none q = true ↔ Epsilon nfa p.val q.val := by
  rw [interpret_edge_iff]
  have read := read_state_admitted nfa.states p.val p.isLt
  constructor
  · intro member
    exact ⟨_, read, member⟩
  · rintro ⟨row, found, present⟩
    obtain rfl := Option.some.inj (found.symm.trans read)
    exact present

theorem closure_semantics {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (seeds : List Nat) (q : Fin nfa.states.length) :
    Reach nfa seeds q.val ↔
      q ∈ (interpret nfa wf).toMathlib.εClosure {p | p.val ∈ seeds} := by
  let graph := (interpret nfa wf).toMathlib
  constructor
  · intro reached
    have reachable {id} (fact : Reach nfa seeds id) :
        ∀ valid : id < nfa.states.length, (⟨id, valid⟩ : Fin nfa.states.length) ∈
          graph.εClosure {p | p.val ∈ seeds} := by
      induction fact with
      | seed member => exact fun _ => graph.subset_εClosure _ member
      | @step p q reach edge ih =>
        intro qValid
        obtain ⟨state, read, member⟩ := edge
        have pValid := (List.getElem?_eq_some_iff.mp (show nfa.states[p]? = some state from read)).1
        exact graph.mem_εClosure_of_mem_step
          ((interpreted_epsilon wf ⟨p, pValid⟩ ⟨q, qValid⟩).mpr ⟨state, read, member⟩) (ih pValid)
    exact reachable reached q.isLt
  · intro finished
    induction finished using εNFA.εClosure_induction with
    | base state member => exact .seed member
    | step p q edge earlier ih =>
      exact .step ih ((interpreted_epsilon wf p q).mp edge)

namespace Controls

def cycle : Nfa := ⟨[⟨[0, 1], []⟩, ⟨[2], []⟩, ⟨[1], []⟩, ⟨[], []⟩], 0, 2⟩

theorem no_seeds : closureMarks cycle 4 [] = some [false, false, false, false] := by decide +kernel

theorem cycles_and_duplicate_seeds :
    closureMarks cycle 4 [0, 0] = some [true, true, true, false] := by decide +kernel

theorem invalid_seed : closureMarks cycle 4 [4] = none := by decide +kernel

theorem exact_reserve :
    closureMarks cycle 4 [0, 1, 2, 3] = some [true, true, true, true] ∧
    closureMarks cycle 3 [0, 1, 2, 3] = none := by decide +kernel

end Controls

end RegexRel.RustNfaClosure
