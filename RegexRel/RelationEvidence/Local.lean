module

public import RegexRel.SourceRelation.Checked.Loop
public import RegexRel.RustNfaBackend

/-! Local checker semantics. A row consumes one FIFO head, one scalar
representative, or the transition from an exhausted iterator to the FIFO.
A terminal state has no successor. The comparison function below is used
only in the simulation proof. -/

@[expose] public section
namespace RegexRel.RelationEvidence

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchDriver (Report)
open RustSearchExpand (ObservationSupply outgoing representatives poll)
open SourceRelation.Checked (headSpec Head seedSpec loop loop_simulation)

structure Input (q : Query) where
  profile : Profile q
  cap : Nat
  deadline : Nat
  clock : ObservationSupply

inductive Cursor (q : Query) where
  | head (fuel : Nat) (state : State q)
  | edges (fuel parent : Nat) (letters : List Scalar) (state : State q)

abbrev Step (q : Query) := Sum (Report q) (Cursor q)

variable {q : Query}

def Cursor.rank : Cursor q → Nat × Nat
  | .head fuel _ => (fuel, 0)
  | .edges fuel _ letters _ => (fuel, letters.length + 1)

def first (i : Input q) : Option (Cursor q) :=
  (seedSpec i.profile).map (Cursor.head (max 1 i.cap))

/-- The only repeated work in verification is driven by supplied rows.
The queue and node IDs are private checker state. An untrusted key or
parent reference cannot steer any lookup. -/
def next (i : Input q) : Cursor q → Option (Step q)
  | .head fuel before => do
    match ← headSpec i.deadline i.clock fuel before with
    | .halt report => return .inl report
    | .expand parent state =>
      match fuel with
      | 0 => none
      | gas + 1 =>
        let node ← nodeAt state.store parent
        let labels ← outgoing q node.key
        return .inr (.edges gas parent (representatives labels) state)
  | .edges fuel _ [] before => some (.inr (.head fuel before))
  | .edges fuel parent (letter :: later) before => do
    let observed := poll before
    if i.deadline ≤ i.clock before.observations then
      return .inl ⟨.timeoutExpansion parent (letter :: later), observed⟩
    else
      match ← SourceRelation.Search.attempt i.profile i.cap observed parent letter with
      | .duplicate after | .queued _ after => return .inr (.edges fuel parent later after)
      | .limit after => return .inl ⟨.stateLimit parent later, after⟩

theorem decreases (i : Input q) (current later : Cursor q)
    (advanced : next i current = some (.inr later)) :
    Prod.Lex (· < ·) (· < ·) later.rank current.rank := by
  cases current with
  | head fuel before =>
    simp only [next, Bind.bind, Option.bind_eq_some_iff] at advanced
    obtain ⟨action, _, advanced⟩ := advanced
    cases action with
    | halt => cases advanced
    | expand parent state =>
      cases fuel with
      | zero => cases advanced
      | succ gas =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq, Sum.inr.injEq, pure] at advanced
        obtain ⟨_, _, _, _, rfl⟩ := advanced
        exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  | edges fuel parent letters before =>
    cases letters with
    | nil =>
      cases advanced
      exact Prod.Lex.right _ (Nat.zero_lt_succ _)
    | cons letter tail =>
      simp only [next] at advanced
      split at advanced
      · cases advanced
      · obtain ⟨outcome, _, step⟩ := Option.bind_eq_some_iff.mp advanced
        cases outcome <;> cases step <;> exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- Denotation of a partially checked prefix. This uses the specification
for the remaining work and is absent from the executable checker. -/
def finishHeads (i : Input q) (fuel : Nat) (state : State q) : Option (Report q) :=
  loop (headSpec i.deadline i.clock)
    (fun id => SourceRelation.Search.expandAt i.profile i.cap id i.deadline i.clock) fuel state

def resume (i : Input q) (fuel parent : Nat) : RustSearchExpand.Result q → Option (Report q)
  | .complete after => finishHeads i fuel after
  | .timeout after suffix => some ⟨.timeoutExpansion parent suffix, after⟩
  | .limit after suffix => some ⟨.stateLimit parent suffix, after⟩

def meaning (i : Input q) : Cursor q → Option (Report q)
  | .head fuel state => finishHeads i fuel state
  | .edges fuel parent letters state =>
    (SourceRelation.Search.expand i.profile i.cap parent i.deadline i.clock letters state).bind
      (resume i fuel parent)

def value (i : Input q) : Step q → Option (Report q)
  | .inl report => some report
  | .inr later => meaning i later

theorem next_exact (i : Input q) (current : Cursor q) :
    (next i current).bind (value i) = meaning i current := by
  cases current with
  | head fuel before =>
    rw [next, meaning, finishHeads, loop]
    cases headSpec i.deadline i.clock fuel before with
    | none => rfl
    | some action =>
      cases action with
      | halt => rfl
      | expand parent state =>
        cases fuel with
        | zero => rfl
        | succ gas =>
          simp only [Bind.bind, Option.bind_some, SourceRelation.Search.expandAt]
          cases nodeAt state.store parent with
          | none => rfl
          | some node =>
            simp only [Option.bind_some]
            cases outgoing q node.key with
            | none => rfl
            | some labels =>
              simp only [Option.bind_some, pure, value, meaning]
              cases SourceRelation.Search.expand i.profile i.cap parent i.deadline i.clock (representatives labels) state with
              | none => rfl
              | some result => cases result <;> rfl
  | edges fuel parent letters before =>
    cases letters with
    | nil => rw [next, meaning, SourceRelation.Search.expand]; rfl
    | cons letter later =>
      rw [next, meaning, SourceRelation.Search.expand]
      split
      · rfl
      · dsimp only
        cases SourceRelation.Search.attempt i.profile i.cap (poll before) parent letter with
        | none => rfl
        | some outcome => cases outcome <;> rfl

theorem first_exact (i : Input q) :
    (first i).bind (meaning i) = SourceRelation.Search.run i.profile i.cap i.deadline i.clock := by
  rw [first, seedSpec, SourceRelation.Search.run]
  cases start q i.profile with
  | none => rfl
  | some key =>
    exact loop_simulation i.profile i.cap i.deadline i.clock _ _
      (fun _ _ => rfl) (fun _ _ => rfl) _ _

end RegexRel.RelationEvidence
