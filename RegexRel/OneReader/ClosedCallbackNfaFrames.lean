import RegexRel.OneReader.ClosedCallbackFrame
import RegexRel.OneReader.NfaClosureRun
import RegexRel.OneReader.NfaAccept
import RegexRel.OneReader.RelationOutgoing
import RegexRel.OneReader.RelationAlphabetCallbacks
import RegexRel.OneReader.RelationKeys

namespace RegexRel.OneReader.ClosedCallbacks
open LinkedBodies (Capture)

inductive NfaChild where
  | mark | order | outgoingState | outgoingLabel | anyLabel | collectChar
  | subsetHash | subsetEq | productHash | productEq

def nfaChildren : List (String × NfaChild) := [
  (markClosureName,.mark), (orderClosureName,.order), (outgoingStateName,.outgoingState),
  (outgoingLabelName,.outgoingLabel), (anyClosureName,.anyLabel), (collectClosureName,.collectChar),
  (subsetHashName,.subsetHash), (subsetEqName,.subsetEq), (productHashName,.productHash),
  (productEqName,.productEq)]

def nfaChild (name : String) : Option NfaChild :=
  (nfaChildren.find? (fun p => p.1 == name)).map Prod.snd

def NfaChild.capture : NfaChild → Capture
  | .mark => NfaClosure.callbackCapture
  | .order => NfaAccept.callbackCapture
  | .outgoingState => RelationOutgoing.innerCapture
  | .outgoingLabel => Leaves.Id.outgoingLabel.capture
  | .anyLabel => RelationAlphabetCapture.containsCapture
  | .collectChar => RelationAlphabetCapture.filterCapture
  | .subsetHash => RelationKeys.Id.singleHash.capture
  | .subsetEq => RelationKeys.Id.singleEq.capture
  | .productHash => RelationKeys.Id.productHash.capture
  | .productEq => RelationKeys.Id.productEq.capture

def readCharSet (s : Store) (r : Val) : Option (List Interval) := do
  let value ← readRef s r
  match value with
  | next@(.ref ..) => (readRef s next).bind RelationAlphabet.readCharSet
  | other => RelationAlphabet.readCharSet other

def NfaChild.initial (kind : NfaChild) (args : List Val) (s : Store) : Option Store :=
  match kind, args with
  | .mark, [.nat i,.bool b] => some (emptyStore.set 2 (.node "" [.nat i,.bool b]))
  | .order, [.nat a,.nat b] =>
    some ((emptyStore.set 2 (.ref 11 [])).set 11 (.node "slice" [.nat a,.nat b]))
  | .outgoingState, [graph@(.node "Nfa" [.node "slice" _,.nat _,.nat _]),.nat i] =>
    let closure := Val.node RelationOutgoing.closureName [.ref 20 []]
    some (((((emptyStore.set 20 graph).set 21 (.nat i)).set 22 closure).set 1 (.ref 22 [])).set 2 (.ref 21 []))
  | .outgoingLabel, [transition] =>
    some (Leaves.refFrame emptyStore 2 transition)
  | .anyLabel, [.node "{closure@src/charset.rs:316:38: 316:43}" [charRef],r] => do
    let .char c ← readRef s charRef | none
    let labels ← readCharSet s r
    return RelationAlphabet.innerFrame labels c
  | .collectChar, [.node "{closure@src/charset.rs:316:17: 316:21}" [r],.char c] => do
    let .ref root path := r | none
    let .node "slice" labels ← readRef s r | none
    let values ← (List.range labels.length).mapM (fun index => readCharSet s (.ref root (path ++ [index])))
    return RelationAlphabet.outerFrame values c
  | .subsetHash, [a] | .productHash, [a] => some (RelationKeys.frame a .released)
  | .subsetEq, [a,b] | .productEq, [a,b] => some (RelationKeys.frame a b)
  | _, _ => none

def NfaChild.finish (kind : NfaChild) (caller output : Store) : Option (Val × Store) :=
  match kind with
  | .subsetHash | .productHash => some (output 22,caller)
  | _ => some (output 0,caller)

def NfaChild.world (img : Array String) : NfaChild → World
  | .mark => NfaClosure.callbackWorld
  | .order => inertWorld
  | .outgoingState => RelationOutgoing.world
  | .outgoingLabel => Leaves.world
  | .anyLabel => RelationAlphabet.innerWorld img
  | .collectChar => RelationAlphabet.outerWorld img
  | .subsetHash | .subsetEq | .productHash | .productEq => RelationKeys.world

def nfaInput : Inputs := fun name args s => do
  let kind ← nfaChild name
  let initial ← kind.initial args s
  return ⟨kind.capture,initial,kind.finish s⟩

def nfaWorldSeed (img : Array String) (name : String) : Option World :=
  (nfaChild name).map (NfaChild.world img)

theorem nfaInput_exact {name args s input}
    (selected : nfaInput name args s = some input) :
    ∃ kind, nfaChild name = some kind ∧ kind.initial args s = some input.initial ∧
      input.capture = kind.capture ∧ input.finish = kind.finish s := by
  simp only [nfaInput, Bind.bind, Option.bind_eq_some_iff] at selected
  obtain ⟨kind, identified, initial, packet, selected⟩ := selected
  have same := (Option.some.inj selected).symm
  subst input
  exact ⟨kind,identified,packet,rfl,rfl⟩

end RegexRel.OneReader.ClosedCallbacks
