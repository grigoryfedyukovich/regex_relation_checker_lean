module

public import RegexRel.RelationEvidence.Local
public import RegexRel.RelationEvidence.Schema
public import RegexRel.SourceRelation.Checked.Workers

/-! A structured record of a finite search prefix. Every checkpoint exposes
the ordered frontier, each node and parent edge, all inserted keys (including
a pending refusal), and the observation used at that checkpoint. Nothing
in this format asserts a compactness bound. -/

@[expose] public section
namespace RegexRel.RelationEvidence

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchDriver (Report)
open RustSearchFound (RelationTag)
open SourceRelation.Checked (Worker)

abbrev KeyData := List (List Nat)

def keyData : (q : Query) → Key q → KeyData
  | .single _, key => [key]
  | .product .., (a,b) => [a,b]

inductive Phase where
  | pop
  | scan (parent : Nat) (remaining : List Scalar)
  | found (word : List Scalar) (direction : Option RelationTag)
  | exhausted
  | lateHead (head : Nat)
  | lateEdge (parent : Nat) (remaining : List Scalar)
  | refusal (parent : Nat) (remaining : List Scalar)
  deriving DecidableEq

structure Row where
  phase : Phase
  generated : Nat
  index : Nat
  elapsed : Option Nat
  queue : List Nat
  nodes : List (KeyData × Option (Nat × Scalar))
  visited : List KeyData
  deriving DecidableEq

variable {q : Query}

def snapshot (phase : Phase) (state : State q) (elapsed : Option Nat) : Row :=
  ⟨phase, state.generated, state.observations, elapsed, state.store.queue,
    state.store.nodes.map (fun n => (keyData q n.key, n.incoming)),
    state.store.visited.map (keyData q)⟩

def recordStep (i : Input q) : Cursor q → Row
  | .head _ s => snapshot .pop s (if s.store.queue.isEmpty then none else some (i.clock s.observations))
  | .edges _ parent letters s => snapshot (.scan parent letters) s
      (if letters.isEmpty then none else some (i.clock s.observations))

def terminal (i : Input q) (report : Report q) : Row :=
  let phase := match report.reason with
    | .found w => Phase.found w (RustNfaBackend.replayTag q i.profile w)
    | .exhausted => .exhausted
    | .timeoutHead id => .lateHead id
    | .timeoutExpansion id rest => .lateEdge id rest
    | .stateLimit id rest => .refusal id rest
  snapshot phase report.after none

/-- Consume exactly one supplied row before each step. The terminal row must be
the entire remaining input, so truncations and appended data both fail. -/
def verify (i : Input q) : List Row → Cursor q → Option (Report q)
  | [], _ => none
  | row :: rest, current =>
    if row = recordStep i current then
      match next i current with
      | none => none
      | some (.inl report) => if rest = [terminal i report] then some report else none
      | some (.inr later) => verify i rest later
    else none

def check (i : Input q) (rows : List Row) : Option (Report q) :=
  if 0 < i.cap then (first i).bind (verify i rows) else none

/-- Emission is independent of the input to verification. The decreasing
pair consists of remaining head budget and remaining iterator work. -/
def emitFrom (i : Input q) (current : Cursor q) : Option (List Row) :=
  match _advanced : next i current with
  | none => none
  | some (.inl report) => some [recordStep i current, terminal i report]
  | some (.inr later) => (emitFrom i later).map (recordStep i current :: ·)
termination_by current.rank
decreasing_by exact decreases i current later _advanced

def emit (i : Input q) : Option (List Row) :=
  if 0 < i.cap then (first i).bind (emitFrom i) else none

theorem verify_sound (i : Input q) (rows : List Row) (current : Cursor q) (report : Report q)
    (accepted : verify i rows current = some report) :
    meaning i current = some report ∧ emitFrom i current = some rows := by
  induction rows generalizing current with
  | nil => simp [verify] at accepted
  | cons row rest ih =>
    rw [verify] at accepted
    split at accepted
    · rename_i same
      subst row
      rw [← next_exact, emitFrom]
      cases step : next i current with
      | none => simp [step] at accepted
      | some action =>
        cases action with
        | inl result =>
          simp only [step] at accepted
          split at accepted
          · rename_i suffix
            cases accepted
            subst rest
            exact ⟨rfl, rfl⟩
          · cases accepted
        | inr later =>
          obtain ⟨valid, emitted⟩ := ih later (by simpa [step] using accepted)
          exact ⟨valid, by simp [emitted]⟩
    · cases accepted

theorem verify_complete (i : Input q) (current : Cursor q) (report : Report q)
    (done : meaning i current = some report) :
    ∃ rows, emitFrom i current = some rows ∧ verify i rows current = some report := by
  rw [← next_exact] at done
  rw [emitFrom]
  cases advanced : next i current with
  | none => simp [advanced] at done
  | some action =>
    cases action with
    | inl result =>
      have eq : result = report := Option.some.inj (by simpa [advanced, value] using done)
      subst result
      exact ⟨_, rfl, by simp [verify, advanced]⟩
    | inr later =>
      have continuation : meaning i later = some report := by simpa [advanced, value] using done
      obtain ⟨rows, emitted, valid⟩ := verify_complete i later report continuation
      exact ⟨recordStep i current :: rows, by simp [emitted], by simp [verify, advanced, valid]⟩
termination_by current.rank
decreasing_by exact decreases i current later advanced

theorem check_sound {i : Input q} {rows : List Row} {report : Report q}
    (accepted : check i rows = some report) :
    0 < i.cap ∧ RustSearchDriver.run i.profile i.cap i.deadline i.clock = some report ∧
      emit i = some rows := by
  unfold check at accepted
  split at accepted
  · rename_i pos
    obtain ⟨current, started, valid⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨outcome, emitted⟩ := verify_sound i rows current report valid
    rw [← SourceRelation.Search.run_exact _ _ _ _ pos, ← first_exact, started]
    exact ⟨pos, outcome, by simp [emit, pos, started, emitted]⟩
  · cases accepted

theorem emit_complete {i : Input q} {report : Report q}
    (pos : 0 < i.cap) (done : RustSearchDriver.run i.profile i.cap i.deadline i.clock = some report) :
    ∃ rows, emit i = some rows ∧ check i rows = some report := by
  rw [← SourceRelation.Search.run_exact _ _ _ _ pos, ← first_exact] at done
  obtain ⟨current, started, outcome⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨rows, emitted, valid⟩ := verify_complete i current report outcome
  exact ⟨rows, by simp [emit, pos, started, emitted], by simp [check, pos, started, valid]⟩

theorem accepted_iff {i : Input q} {rows : List Row} {report : Report q} :
    check i rows = some report ↔
    0 < i.cap ∧ RustSearchDriver.run i.profile i.cap i.deadline i.clock = some report ∧
      emit i = some rows := by
  refine ⟨check_sound, ?_⟩
  rintro ⟨positive, done, emitted⟩
  obtain ⟨actual, encoded, accepted⟩ := emit_complete positive done
  exact Option.some.inj (encoded.symm.trans emitted) ▸ accepted

theorem reject_changed_trace {i : Input q} {rows altered : List Row} {report : Report q}
    (accepted : check i rows = some report) (changed : altered ≠ rows) : check i altered = none := by
  cases h : check i altered with
  | none => rfl
  | some other =>
    exact False.elim (changed (Option.some.inj ((check_sound h).2.2.symm.trans (check_sound accepted).2.2)))

end RegexRel.RelationEvidence
