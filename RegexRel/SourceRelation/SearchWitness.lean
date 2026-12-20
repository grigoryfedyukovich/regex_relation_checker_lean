module

public import RegexRel.RustSearchWitness

@[expose] public section
namespace RegexRel.SourceRelation.Search

open RustSearchMachine RustSearchStorage

/-- Rust appends each parent edge while walking from the target back to the
root, then reverses that vector. The guards are discharged on a stored chain
by the decreasing parent IDs. -/
def collectReversed {query : Query} (store : Store query) :
    Nat → Nat → List Scalar → Option (List Scalar)
  | 0, _, _ => none
  | fuel + 1, id, reversed => do
    let node ← nodeAt store id
    match node.incoming with
    | none => if id = 0 then some reversed.reverse else none
    | some (parent, letter) =>
      if parent < id then collectReversed store fuel parent (reversed ++ [letter]) else none

theorem collect_exact {query : Query} (store : Store query) (fuel id : Nat) (reversed : List Scalar) :
    collectReversed store fuel id reversed = RustSearchWitness.walk store fuel id reversed.reverse := by
  induction fuel generalizing id reversed with
  | zero => rfl
  | succ fuel ih =>
    rw [collectReversed, RustSearchWitness.walk]
    cases nodeAt store id with
    | none => rfl
    | some node =>
      cases incoming : node.incoming with
      | none => simp [incoming]
      | some edge =>
        obtain ⟨parent, letter⟩ := edge
        by_cases h : parent < id
        · simpa [h, incoming] using ih parent (reversed ++ [letter])
        · simp [h, incoming]

def sourceReconstruct {query : Query} (store : Store query) (id : Nat) : Option (List Scalar) :=
  collectReversed store store.nodes.length id []

theorem source_reconstruct_exact {query : Query} (store : Store query) (id : Nat) :
    sourceReconstruct store id = RustSearchWitness.reconstruct store id :=
  collect_exact store store.nodes.length id []

end RegexRel.SourceRelation.Search
