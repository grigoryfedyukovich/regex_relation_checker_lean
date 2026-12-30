import RegexRel.OneReader.ClosedCallbackFrame
import RegexRel.OneReader.SizeRecCode
import RegexRel.OneReader.Leaves

namespace RegexRel.OneReader.ClosedCallbacks
open LinkedBodies (Capture)

inductive LeafChild where
  | cloneInterval | intervalKey | sizeJoints | sizePair | partition

def leafChildren : List (String × LeafChild) := [
  (intervalCloneName,.cloneInterval), (intervalKeyName,.intervalKey),
  (repeatClosureName,.sizeJoints), (overheadClosureName,.sizePair), (partitionClosureName,.partition)]

def leafChild (name : String) : Option LeafChild :=
  (leafChildren.find? (fun p => p.1 == name)).map Prod.snd

def LeafChild.capture : LeafChild → Capture
  | .cloneInterval => Leaves.Id.intervalClone.capture
  | .intervalKey => Leaves.Id.intervalEndpoints.capture
  | .sizeJoints => SizeRec.addJointsCapture
  | .sizePair => SizeRec.addPairCapture
  | .partition => Leaves.Id.containsPartition.capture

def LeafChild.initial (kind : LeafChild) (args : List Val) (s : Store) : Option Store :=
  match kind, args with
  | .cloneInterval, [r] => (readRef s r).map (Leaves.refFrame emptyStore 1)
  | .intervalKey, [_,r] => (readRef s r).map (Leaves.refFrame emptyStore 2)
  | .sizeJoints, [.node "{closure@src/nfa.rs:376:27: 376:35}" [r],.nat count] => do
    let .nat joints ← readRef s r | none
    let frame := (emptyStore.set 10 (.nat joints)).set 2 (.nat count)
    return frame.set 1 (.node "{closure@src/nfa.rs:376:27: 376:35}" [.ref 10 []])
  | .sizePair, [_,.nat count] => some (emptyStore.set 2 (.nat count))
  | .partition, [.nat lo,.nat hi,.nat scalar] => some (Leaves.partitionFrame emptyStore lo hi scalar)
  | _, _ => none

def sizeCallbackWorld : World := { inertWorld with call := fun name args s =>
  match name,args with
  | "core::num::<impl usize>::checked_add", [.nat a,.nat b] =>
    some (if a+b < 2^64 then someVal (.nat (a+b)) else noneVal,s)
  | _,_ => none }

def LeafChild.world : LeafChild → World
  | .sizeJoints | .sizePair => sizeCallbackWorld
  | _ => Leaves.world

def leafInput : Inputs := fun name args s => do
  let kind ← leafChild name
  let initial ← kind.initial args s
  return packFrame kind.capture initial s

def leafWorldSeed (name : String) : Option World := (leafChild name).map LeafChild.world

theorem leafInput_exact {name args s input}
    (selected : leafInput name args s = some input) :
    ∃ kind, leafChild name = some kind ∧ kind.initial args s = some input.initial ∧
      input.capture = kind.capture ∧ input.finish = fun out => some (out 0,s) := by
  simp only [leafInput, Bind.bind, Option.bind_eq_some_iff] at selected
  obtain ⟨kind, identified, initial, packet, selected⟩ := selected
  have same := (Option.some.inj selected).symm
  subst input
  exact ⟨kind,identified,packet,rfl,rfl⟩

end RegexRel.OneReader.ClosedCallbacks
