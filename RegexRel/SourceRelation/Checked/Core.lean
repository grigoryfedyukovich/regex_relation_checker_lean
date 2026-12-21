module

public import RegexRel.SourceRelation.SourceBridgeSearch

/-! One iteration boundary for both relation workers. The seed and head
specifications are used only on the comparison side of the simulation.
A refusal preserves the pending key in the visited list of the report.
The next observation index is always the state's observations field. -/

@[expose] public section

namespace RegexRel.SourceRelation.Checked

open RustSearchMachine RustSearchStorage RustSearchInit
open RustSearchExpand (ObservationSupply)
open RustSearchDriver (Report)

inductive Head (query : Query) where
  | halt (result : Report query)
  | expand (id : Nat) (state : State query)

def seedSpec {query : Query} (profile : Profile query) : Option (State query) := do
  let key ← start query profile
  pure ⟨rootStore key, 0, 0⟩

def headSpec {query : Query} (deadline : Nat) (clock : ObservationSupply)
    (fuel : Nat) (before : State query) : Option (Head query) :=
  match queuePop before.store with
  | none => some (.halt ⟨.exhausted, before⟩)
  | some (id, poppedStore) =>
    match fuel with
    | 0 => none
    | _ + 1 => do
      let state := RustSearchExpand.poll {before with store := poppedStore}
      if deadline ≤ clock before.observations then
        pure (.halt ⟨.timeoutHead id, state⟩)
      else
        let current ← nodeAt state.store id
        let matched ← queryBad query current.key
        if matched then
          let word ← Search.sourceReconstruct state.store id
          pure (.halt ⟨.found word, state⟩)
        else
          pure (.expand id state)

end RegexRel.SourceRelation.Checked
