module

public import RegexRel.SourceRelation.Checked.Core

/-! FIFO loop for a decoded head and a decoded expansion. One unit of fuel
accounts for one successful pop. The head still runs at zero fuel, since
the empty queue must return exhausted without consulting the clock. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchExpand (ObservationSupply)
open RustSearchDriver (Report)

abbrev ReadHead (q : Query) := Nat → State q → Option (Head q)
abbrev ExpandHead (q : Query) := Nat → State q → Option (RustSearchExpand.Result q)

def loop {q : Query} (read : ReadHead q) (expand : ExpandHead q) :
    Nat → State q → Option (Report q)
  | fuel, before => do
    match ← read fuel before with
    | .halt report => pure report
    | .expand id state =>
      match fuel with
      | 0 => none
      | gas + 1 =>
        match ← expand id state with
        | .complete after => loop read expand gas after
        | .timeout after suffix => pure ⟨.timeoutExpansion id suffix, after⟩
        | .limit after suffix => pure ⟨.stateLimit id suffix, after⟩

/-- The induction hypothesis ranges over the entire store. In particular,
the parent ID and clock passed to the next iteration are not reset. -/
theorem loop_simulation {q : Query} (profile : Profile q) (cap deadline : Nat)
    (clock : ObservationSupply) (read : ReadHead q) (expand : ExpandHead q)
    (heads : ∀ fuel before, read fuel before = headSpec deadline clock fuel before)
    (edges : ∀ id state, expand id state = Search.expandAt profile cap id deadline clock state)
    (fuel : Nat) (before : State q) :
    loop read expand fuel before = Search.drive profile cap deadline clock fuel before := by
  induction fuel generalizing before with
  | zero =>
    rw [loop, heads, headSpec, Search.drive]
    cases queuePop before.store <;> rfl
  | succ gas ih =>
    rw [loop, heads, headSpec, Search.drive]
    cases pop : queuePop before.store with
    | none => rfl
    | some pair =>
      obtain ⟨id, store⟩ := pair
      let state := RustSearchExpand.poll {before with store := store}
      by_cases late : deadline ≤ clock before.observations
      · simp [late]
      · simp only [late, ↓reduceIte, Bind.bind]
        cases nodeAt state.store id with
        | none => rfl
        | some node =>
          simp only [Option.bind_some]
          cases queryBad q node.key with
          | none => rfl
          | some hit =>
            simp only [Option.bind_some]
            cases hit with
            | true => cases Search.sourceReconstruct state.store id <;> rfl
            | false =>
              change (expand id state >>= _) = (Search.expandAt profile cap id deadline clock state >>= _)
              rw [edges]
              cases Search.expandAt profile cap id deadline clock state with
              | none => rfl
              | some result =>
                cases result with
                | complete after => exact ih after
                | timeout | limit => rfl

theorem seeded_simulation {q : Query} (profile : Profile q) (cap deadline : Nat)
    (clock : ObservationSupply) (initial : Option (State q)) (read : ReadHead q)
    (expand : ExpandHead q) (seed : initial = seedSpec profile)
    (heads : ∀ fuel before, read fuel before = headSpec deadline clock fuel before)
    (edges : ∀ id state, expand id state = Search.expandAt profile cap id deadline clock state) :
    initial.bind (loop read expand (max 1 cap)) = Search.run profile cap deadline clock := by
  rw [seed, seedSpec, Search.run]
  cases start q profile with
  | none => rfl
  | some key => exact loop_simulation profile cap deadline clock read expand heads edges _ _

end RegexRel.SourceRelation.Checked
