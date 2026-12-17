module

public import RegexRel.RustNfaSubset

@[expose] public section

namespace RegexRel.RustNfaStep

open RustNfaArena
open RustNfaClosure (Worklist Invariant Reach Marked)
open RustNfaSubset (Canonical closureSubset closure_canonical)

def labelMatches (scalar : Scalar) (edge : Transition) : Bool :=
  RustIntervals.test edge.label.val scalar

def collectRow (capacity : Nat) (scalar : Scalar) : List Transition → Worklist → Option Worklist
  | [], work => some work
  | edge :: rest, work =>
    if labelMatches scalar edge then
      (RustNfaClosure.mark capacity edge.target work).bind (collectRow capacity scalar rest)
    else collectRow capacity scalar rest work

def collectRows (nfa : Nfa) (capacity : Nat) (scalar : Scalar) :
    List Nat → Worklist → Option Worklist
  | [], work => some work
  | origin :: more, work => do
    let row ← readState nfa.states origin
    let collected ← collectRow capacity scalar row.transitions work
    collectRows nfa capacity scalar more collected

def direct (nfa : Nfa) (scalar : Scalar) (subset : List Nat) (target : Nat) : Prop :=
  ∃ origin ∈ subset, ∃ row, readState nfa.states origin = some row ∧
    ∃ edge ∈ row.transitions, labelMatches scalar edge = true ∧ edge.target = target

def targets (nfa : Nfa) (capacity : Nat) (scalar : Scalar) (subset : List Nat) : Option (List Nat) :=
  (collectRows nfa capacity scalar subset (RustNfaClosure.initial nfa.states.length)).map
    (fun work => work.pending.reverse)

private theorem collect_row_contract (nfa : Nfa) (capacity : Nat)
    (room : nfa.states.length ≤ capacity) (scalar : Scalar) (edges : List Transition)
    (bounds : ∀ edge ∈ edges, edge.target < nfa.states.length) (work : Worklist)
    (valid : Invariant nfa (List.range nfa.states.length) [] work) :
    ∃ next, collectRow capacity scalar edges work = some next ∧
      Invariant nfa (List.range nfa.states.length) [] next ∧
      ∀ id, Marked next id ↔ Marked work id ∨
        ∃ edge ∈ edges, labelMatches scalar edge = true ∧ edge.target = id := by
  induction edges generalizing work with
  | nil => exact ⟨work, rfl, valid, by simp⟩
  | cons edge rest ih =>
    have remaining : ∀ other ∈ rest, other.target < nfa.states.length :=
      fun other member => bounds other (List.mem_cons_of_mem _ member)
    cases hit : labelMatches scalar edge with
    | false =>
      obtain ⟨next, ran, checked, same⟩ := ih remaining work valid
      exact ⟨next, by simp [collectRow, hit, ran], checked, fun id => by
        simpa [hit, List.mem_cons, or_and_right, exists_or] using same id⟩
    | true =>
      have bounded := bounds edge (by simp)
      obtain ⟨middle, marked, updated, membership⟩ :=
        RustNfaClosure.mark_contract valid room bounded (.seed (List.mem_range.mpr bounded))
      obtain ⟨next, ran, checked, same⟩ := ih remaining middle updated
      refine ⟨next, by simp [collectRow, hit, marked, ran], checked, ?_⟩
      intro id
      rw [same, membership]
      constructor
      · rintro ((same | before) | ⟨other, present, seen, target⟩)
        · exact Or.inr ⟨edge, by simp, hit, same.symm⟩
        · exact Or.inl before
        · exact Or.inr ⟨other, List.mem_cons_of_mem _ present, seen, target⟩
      · rintro (prior | ⟨other, present, seen, target⟩)
        · exact Or.inl (Or.inr prior)
        · rcases List.mem_cons.mp present with rfl | present
          · exact Or.inl (Or.inl target.symm)
          · exact Or.inr ⟨other, present, seen, target⟩

private theorem collect_rows_contract {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (scalar : Scalar)
    (subset : List Nat) (inside : ∀ id ∈ subset, id < nfa.states.length)
    (work : Worklist) (valid : Invariant nfa (List.range nfa.states.length) [] work) :
    ∃ next, collectRows nfa capacity scalar subset work = some next ∧
      Invariant nfa (List.range nfa.states.length) [] next ∧
      ∀ id, Marked next id ↔ Marked work id ∨ direct nfa scalar subset id := by
  induction subset generalizing work with
  | nil => exact ⟨work, rfl, valid, by simp [direct]⟩
  | cons first rest ih =>
    have bound := inside first (by simp)
    let row := nfa.states[first]
    have read : readState nfa.states first = some row := read_state_admitted _ _ bound
    have admitted : row ∈ nfa.states := List.mem_of_getElem? read
    obtain ⟨middle, scanned, checked, marked⟩ :=
      collect_row_contract nfa capacity room scalar row.transitions (wf.labeledTargets row admitted) work valid
    obtain ⟨next, ran, final, same⟩ :=
      ih (fun id member => inside id (List.mem_cons_of_mem _ member)) middle checked
    refine ⟨next, by simp [collectRows, read, scanned, ran], final, ?_⟩
    intro id
    rw [same, marked]
    constructor
    · rintro ((previous | candidate) | ⟨origin, member, stored, fetched, witness⟩)
      · exact Or.inl previous
      · exact Or.inr ⟨first, by simp, row, read, candidate⟩
      · exact Or.inr ⟨origin, List.mem_cons_of_mem _ member, stored, fetched, witness⟩
    · rintro (previous | ⟨origin, member, stored, fetched, witness⟩)
      · exact Or.inl (Or.inl previous)
      · rcases List.mem_cons.mp member with rfl | member
        · obtain rfl := Option.some.inj (fetched.symm.trans read)
          exact Or.inl (Or.inr witness)
        · exact Or.inr ⟨origin, member, stored, fetched, witness⟩

theorem targets_contract {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (scalar : Scalar)
    (subset : List Nat) (inside : ∀ id ∈ subset, id < nfa.states.length) :
    ∃ ids, targets nfa capacity scalar subset = some ids ∧ ids.Nodup ∧
      (∀ id ∈ ids, id < nfa.states.length) ∧ ∀ id, id ∈ ids ↔ direct nfa scalar subset id := by
  let initial := RustNfaClosure.initial nfa.states.length
  have initialValid := RustNfaClosure.initial_valid nfa (List.range nfa.states.length)
  obtain ⟨final, ran, checked, exactMark⟩ :=
    collect_rows_contract wf capacity room scalar subset inside initial initialValid
  refine ⟨final.pending.reverse, by simp [targets, initial, ran], ?_, ?_, ?_⟩
  · simpa using checked.unique
  · intro id present
    exact checked.bounded id (by simpa using present)
  · intro id
    have unmarked : ¬ Marked initial id := by
      simpa [initial, RustNfaClosure.initial] using initialValid.visible id
    simpa [unmarked, checked.visible id] using exactMark id

def startSubset (nfa : Nfa) (capacity : Nat) : Option (List Nat) :=
  closureSubset nfa capacity [nfa.start]

def step (nfa : Nfa) (capacity : Nat) (subset : List Nat) (scalar : Scalar) : Option (List Nat) :=
  (targets nfa capacity scalar subset).bind (closureSubset nfa capacity)

theorem startSubset_contract {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) :
    ∃ ids, startSubset nfa capacity = some ids ∧ Canonical nfa.states.length ids ∧
      ∀ id, id ∈ ids ↔ Reach nfa [nfa.start] id := by
  obtain ⟨ids, computed, ordered, _, _, member⟩ :=
    closure_canonical resources nfa wf capacity room [nfa.start] (by simpa using wf.startValid)
  exact ⟨ids, computed, ordered, member⟩

theorem step_contract {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (subset : List Nat) (scalar : Scalar)
    (canonical : Canonical nfa.states.length subset) :
    ∃ seeds ids, step nfa capacity subset scalar = some ids ∧ Canonical nfa.states.length ids ∧
      (∀ id, id ∈ seeds ↔ direct nfa scalar subset id) ∧ ∀ id, id ∈ ids ↔ Reach nfa seeds id := by
  obtain ⟨seeds, collected, _, inside, seen⟩ := targets_contract wf capacity room scalar subset canonical.2
  obtain ⟨ids, closed, sorted, _, _, present⟩ :=
    closure_canonical resources nfa wf capacity room seeds inside
  exact ⟨seeds, ids, by simp [step, collected, closed], sorted, seen, present⟩

def represented (nfa : Nfa) (ids : List Nat) : Set (Fin nfa.states.length) := {q | q.val ∈ ids}

theorem stepSet_closure {σ α : Type} (graph : εNFA α σ) (subset : Set σ) (letter : α) :
    graph.stepSet subset letter = graph.εClosure {q | ∃ p ∈ subset, q ∈ graph.step p (some letter)} := by
  ext q
  rw [εNFA.mem_stepSet_iff, εNFA.mem_εClosure_iff_exists]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, member, reached⟩
    rw [εNFA.mem_εClosure_iff_exists] at reached
    obtain ⟨initial, first, tail⟩ := reached
    exact ⟨initial, ⟨p, member, first⟩, tail⟩
  · rintro ⟨initial, ⟨p, member, first⟩, tail⟩
    refine ⟨p, member, ?_⟩
    rw [εNFA.mem_εClosure_iff_exists]
    exact ⟨initial, first, tail⟩

theorem direct_spec {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (subset : List Nat) (scalar : Scalar) (target : Fin nfa.states.length) :
    direct nfa scalar subset target.val ↔
      ∃ origin ∈ represented nfa subset,
        target ∈ (interpret nfa wf).toMathlib.step origin (some scalar) := by
  constructor
  · rintro ⟨origin, member, row, read, transition, edge, label, equal⟩
    have inside := (List.getElem?_eq_some_iff.mp (show nfa.states[origin]? = some row from read)).1
    let start : Fin nfa.states.length := ⟨origin, inside⟩
    have same : row = nfa.states[start.val] :=
      Option.some.inj (read.symm.trans (read_state_admitted _ _ inside))
    refine ⟨start, member, ?_⟩
    change (interpret nfa wf).edge start (some scalar) target = true
    apply (interpret_edge_iff wf start target (some scalar)).mpr
    refine ⟨transition, same ▸ edge, equal, ?_⟩
    simpa only [Interval.contains_iff] using
      (RustIntervals.test_iff _ _ transition.label.property.1 transition.label.property.2).mp label
  · rintro ⟨origin, member, accepted⟩
    change (interpret nfa wf).edge origin (some scalar) target = true at accepted
    obtain ⟨transition, edge, equal, label⟩ := (interpret_edge_iff wf origin target (some scalar)).mp accepted
    refine ⟨origin.val, member, nfa.states[origin.val], read_state_admitted _ _ origin.isLt,
      transition, edge, ?_, equal⟩
    apply (RustIntervals.test_iff _ _ transition.label.property.1 transition.label.property.2).mpr
    simpa only [Interval.contains_iff] using label

theorem start_semantic {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) :
    ∃ start, startSubset nfa capacity = some start ∧ Canonical nfa.states.length start ∧
      represented nfa start = (interpret nfa wf).toMathlib.eval [] := by
  obtain ⟨ids, computed, canonical, members⟩ := startSubset_contract wf capacity room
  refine ⟨ids, computed, canonical, ?_⟩
  have startSet : represented nfa [nfa.start] = (interpret nfa wf).toMathlib.start := by
    ext id
    simpa [represented, FinENFA.toMathlib, interpret] using
      (show id.val = nfa.start ↔ id = (⟨nfa.start, wf.startValid⟩ : Fin nfa.states.length) from
        ⟨fun h => Fin.ext h, congrArg Fin.val⟩)
  ext id
  change id.val ∈ ids ↔ id ∈ _
  rw [members, RustNfaClosure.closure_semantics wf [nfa.start] id]
  change id ∈ (interpret nfa wf).toMathlib.εClosure (represented nfa [nfa.start]) ↔ _
  rw [startSet, εNFA.eval_nil]

theorem step_semantic {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (subset : List Nat) (scalar : Scalar)
    (canonical : Canonical nfa.states.length subset) :
    ∃ next, step nfa capacity subset scalar = some next ∧ Canonical nfa.states.length next ∧
      represented nfa next = (interpret nfa wf).toMathlib.stepSet (represented nfa subset) scalar := by
  obtain ⟨seeds, ids, computed, ordered, seedMember, closure⟩ := step_contract wf capacity room subset scalar canonical
  refine ⟨ids, computed, ordered, ?_⟩
  rw [stepSet_closure]
  have captured : represented nfa seeds =
      {q | ∃ p ∈ represented nfa subset, q ∈ (interpret nfa wf).toMathlib.step p (some scalar)} := by
    ext id
    change id.val ∈ seeds ↔ _
    exact (seedMember id.val).trans (direct_spec wf subset scalar id)
  rw [← captured]
  ext id
  change id.val ∈ ids ↔ _
  exact (closure id.val).trans (RustNfaClosure.closure_semantics wf seeds id)

def runFrom (nfa : Nfa) (capacity : Nat) : List Scalar → List Nat → Option (List Nat)
  | [], subset => some subset
  | letter :: more, subset => (step nfa capacity subset letter).bind (runFrom nfa capacity more)

def runWord (nfa : Nfa) (capacity : Nat) (word : List Scalar) : Option (List Nat) :=
  (startSubset nfa capacity).bind (runFrom nfa capacity word)

private theorem run_from_contract {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (word : List Scalar) (subset : List Nat)
    (canonical : Canonical nfa.states.length subset) :
    ∃ final, runFrom nfa capacity word subset = some final ∧ Canonical nfa.states.length final ∧
      represented nfa final =
        word.foldl (interpret nfa wf).toMathlib.stepSet (represented nfa subset) := by
  induction word generalizing subset with
  | nil => exact ⟨subset, rfl, canonical, rfl⟩
  | cons letter more ih =>
    obtain ⟨next, stepped, sorted, exactState⟩ := step_semantic wf capacity room subset letter canonical
    obtain ⟨final, ran, ordered, correct⟩ := ih next sorted
    refine ⟨final, by simp [runFrom, stepped, ran], ordered, ?_⟩
    rw [correct, exactState]
    rfl

theorem run_word_contract {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (word : List Scalar) :
    ∃ final, runWord nfa capacity word = some final ∧ Canonical nfa.states.length final ∧
      represented nfa final = (interpret nfa wf).toMathlib.eval word := by
  obtain ⟨start, computed, ordered, exactStart⟩ := start_semantic wf capacity room
  obtain ⟨final, ran, canonical, exactFinal⟩ := run_from_contract wf capacity room word start ordered
  refine ⟨final, by simp [runWord, computed, ran], canonical, ?_⟩
  rw [exactFinal, exactStart]
  rfl

def matchesFrom (nfa : Nfa) (capacity : Nat) : List Scalar → List Nat → Option Bool
  | [], subset => RustNfaSubset.accepting nfa subset
  | letter :: more, subset => do
    let found ← step nfa capacity subset letter
    if found.isEmpty then some false else matchesFrom nfa capacity more found

def «matches» (nfa : Nfa) (capacity : Nat) (word : List Scalar) : Option Bool :=
  (startSubset nfa capacity).bind (matchesFrom nfa capacity word)

theorem step_empty (nfa : Nfa) (capacity : Nat) (scalar : Scalar) :
    step nfa capacity [] scalar = some [] := by
  have drainEmpty (fuel : Nat) : RustNfaClosure.drain nfa capacity fuel
      (RustNfaClosure.initial nfa.states.length) = some (RustNfaClosure.initial nfa.states.length) := by
    cases fuel <;> rfl
  have noMarks (length base : Nat) :
      RustNfaSubset.enumerateFrom base (List.replicate length false) = [] := by
    induction length generalizing base with
    | zero => rfl
    | succ length ih => simpa [List.replicate_succ, RustNfaSubset.enumerateFrom] using ih (base + 1)
  have noTargets : targets nfa capacity scalar [] = some [] := rfl
  rw [step, noTargets, Option.bind_some]
  change ((RustNfaClosure.drain nfa capacity nfa.states.length
    (RustNfaClosure.initial nfa.states.length)).bind _).map RustNfaSubset.enumerateMarks = _
  rw [drainEmpty]
  exact congrArg some (noMarks nfa.states.length 0)

private theorem run_from_empty (nfa : Nfa) (capacity : Nat) (word : List Scalar) :
    runFrom nfa capacity word [] = some [] := by
  induction word with
  | nil => rfl
  | cons letter more ih => simpa [runFrom, step_empty] using ih

theorem early_exit_preserves_result (nfa : Nfa) (capacity : Nat) (word : List Scalar) (subset : List Nat) :
    matchesFrom nfa capacity word subset =
      (runFrom nfa capacity word subset).bind (RustNfaSubset.accepting nfa) := by
  induction word generalizing subset with
  | nil => rfl
  | cons letter more ih =>
    cases moved : step nfa capacity subset letter with
    | none => simp [matchesFrom, runFrom, moved]
    | some next =>
      cases next with
      | nil => simp [matchesFrom, runFrom, moved, run_from_empty, RustNfaSubset.accepting, RustNfaSubset.checkedSearch]
      | cons head rest => simpa [matchesFrom, runFrom, moved] using ih (head :: rest)

theorem matches_correct {resources : Resources} {nfa : Nfa} (wf : NfaWF resources nfa)
    (capacity : Nat) (room : nfa.states.length ≤ capacity) (word : List Scalar) :
    ∃ answer, «matches» nfa capacity word = some answer ∧
      (answer = true ↔ word ∈ (interpret nfa wf).toMathlib.accepts) := by
  obtain ⟨final, ran, canonical, related⟩ := run_word_contract wf capacity room word
  refine ⟨decide (nfa.accept ∈ final), ?_, ?_⟩
  · have normal : «matches» nfa capacity word =
        (runWord nfa capacity word).bind (RustNfaSubset.accepting nfa) := by
      simp [«matches», runWord, Option.bind_assoc, early_exit_preserves_result]
    rw [normal, ran]
    exact RustNfaSubset.isAccepting_correct nfa final canonical
  · rw [decide_eq_true_eq]
    let accept : Fin nfa.states.length := ⟨nfa.accept, wf.acceptValid⟩
    constructor
    · intro present
      exact ⟨accept, by simp [accept, interpret, FinENFA.toMathlib], related ▸ present⟩
    · rintro ⟨id, accepted, reachable⟩
      have same : id = accept := Fin.ext (by simpa [interpret, FinENFA.toMathlib] using accepted)
      subst id
      change accept ∈ represented nfa final
      rw [related]
      exact reachable

namespace Controls

def snow : Scalar := ⟨0x96EA, by decide⟩
def ascii : Scalar := ⟨0x61, by decide⟩
def label : RustAstAdapter.CheckedSet := ⟨[⟨0x96EA, 0x96EA⟩], by
  simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩
def snowEdge : Transition := ⟨label, 1⟩
def graph : Nfa :=
  ⟨[⟨[], [snowEdge, snowEdge]⟩, ⟨[2], [snowEdge]⟩, ⟨[], []⟩], 0, 2⟩

theorem duplicate_target : targets graph 3 snow [0] = some [1] := by decide +kernel
theorem closure_after_move : step graph 3 [0] snow = some [1, 2] := by decide +kernel
theorem non_ascii_self_loop : «matches» graph 3 [snow, snow] = some true := by decide +kernel
theorem no_match_stops : «matches» graph 3 [ascii, snow] = some false := by decide +kernel

end Controls

end RegexRel.RustNfaStep
