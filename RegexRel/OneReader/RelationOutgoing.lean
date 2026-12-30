import RegexRel.OneReader.BuilderEntryLeaf
import RegexRel.OneReader.ReportHelpers
import RegexRel.OneReader.Leaves
import RegexRel.OneReader.WorkerSpec
import RegexRel.RustNfaOutgoing

/-! Relation outgoing-label stream: the actual outer FlatMap and inner Map
bodies run first. Iterator enumeration then invokes the real nested closure
for each transition, maintaining ordinary value-level reference paths. -/
namespace RegexRel.OneReader.RelationOutgoing
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
open RustNfaArena
open BuilderLeaves (stateVal edgeVal)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def outerCapture : Capture := ⟨51764,51771,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets(_1: &Nfa, _2: &[usize]) -> FlatMap<std::slice::Iter<'_, usize>, std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}> {",
  [([], "_3 = core::slice::<impl [usize]>::iter(copy _2) -> [return: bb1, unwind unreachable];"),
   (["_4 = {closure@src/nfa.rs:99:32: 99:47} { self: copy _1 };"], "_0 = <std::slice::Iter<'_, usize> as Iterator>::flat_map::<std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>(move _3, move _4) -> [return: bb2, unwind unreachable];"),
   ([], "return;")]⟩

def innerCapture : Capture := ⟨51785,51797,
  "fn nfa::<impl at src/nfa.rs:29:1: 29:9>::outgoing_sets::{closure#0}(_1: &mut {closure@src/nfa.rs:99:32: 99:47}, _2: &usize) -> std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}> {",
  [(["_9 = no_retag copy ((*_1).0: &nfa::Nfa);", "_7 = &((*_9).0: std::vec::Vec<nfa::State>);", "_8 = copy (*_2);"], "_6 = <Vec<State> as std::ops::Index<usize>>::index(move _7, move _8) -> [return: bb1, unwind unreachable];"),
   (["_5 = &((*_6).1: std::vec::Vec<nfa::Transition>);"], "_4 = <Vec<Transition> as Deref>::deref(move _5) -> [return: bb2, unwind unreachable];"),
   ([], "_3 = core::slice::<impl [Transition]>::iter(copy _4) -> [return: bb3, unwind unreachable];"),
   ([], "_0 = <std::slice::Iter<'_, Transition> as Iterator>::map::<&CharSet, {closure@src/nfa.rs:103:22: 103:34}>(move _3, const ZeroSized: {closure@src/nfa.rs:103:22: 103:34}) -> [return: bb4, unwind unreachable];"),
   ([], "return;")]⟩

def arg (r : Nat) (p : List Step := []) : Arg := .at ⟨r,p⟩
def assign (r : Nat) (rhs : Rhs) : Loc × Rhs := (⟨r,[]⟩,rhs)
def call (r : Nat) (name : String) (args : List Arg) (n : Nat) : End :=
  .call ⟨r,[]⟩ name args n

def flatMapName :=
  "<std::slice::Iter<'_, usize> as Iterator>::flat_map::<std::iter::Map<std::slice::Iter<'_, Transition>, {closure@src/nfa.rs:103:22: 103:34}>, {closure@src/nfa.rs:99:32: 99:47}>"
def mapName := "<std::slice::Iter<'_, Transition> as Iterator>::map::<&CharSet, {closure@src/nfa.rs:103:22: 103:34}>"
def closureName := "{closure@src/nfa.rs:99:32: 99:47}"
def labelClosure := "ZeroSized: {closure@src/nfa.rs:103:22: 103:34}"

def outer : CheckedBody := ⟨outerCapture,
  [⟨[],call 3 "core::slice::<impl [usize]>::iter" [arg 2] 1⟩,
   ⟨[assign 4 (.make closureName [arg 1])],call 0 flatMapName [arg 3,arg 4] 2⟩,⟨[],.ret⟩]⟩
def inner : CheckedBody := ⟨innerCapture,
  [⟨[assign 9 (.use (arg 1 [.deref,.field 0])),assign 7 (.ref ⟨9,[.deref,.field 0]⟩),
      assign 8 (.use (arg 2 [.deref]))],call 6 "<Vec<State> as std::ops::Index<usize>>::index" [arg 7,arg 8] 1⟩,
   ⟨[assign 5 (.ref ⟨6,[.deref,.field 1]⟩)],call 4 "<Vec<Transition> as Deref>::deref" [arg 5] 2⟩,
   ⟨[],call 3 "core::slice::<impl [Transition]>::iter" [arg 4] 3⟩,
   ⟨[],call 0 mapName [arg 3,.named labelClosure] 4⟩,⟨[],.ret⟩]⟩
#guard decide (compile outer.capture.text = some outer.code)
#guard decide (compile inner.capture.text = some inner.code)

def gate (img : Array String) : Bool :=
  outer.check img && inner.check img && Leaves.Id.outgoingLabel.capture.check img

def world : World :=
  ⟨fun _ => 0, fun name => if name = labelClosure then some (.node "LabelClosure" []) else none,
   fun name args s => match name,args with
     | "core::slice::<impl [usize]>::iter",[.ref root p] =>
       some (.node "Iter" [.ref root p],s)
     | "core::slice::<impl [Transition]>::iter",[.ref root p] =>
       some (.node "Iter" [.ref root p],s)
     | "<Vec<State> as std::ops::Index<usize>>::index",[.ref root p,.nat id] => do
       let .node "slice" xs ← sub (s root) p | none
       let _ ← xs[id]?
       return (.ref root (p ++ [id]),s)
     | "<Vec<Transition> as Deref>::deref",[.ref root p] =>
       some (.ref root p,s)
     | _,[iter,closure] =>
       if name = flatMapName then some (.node "FlatMap" [iter,closure],s)
       else if name = mapName then some (.node "Map" [iter,closure],s) else none
     | _,_ => none⟩

def base (g : Nfa) (ids : List Nat) : Store
  | 1 => .ref 20 []
  | 2 => .ref 21 []
  | 20 => BuilderEntry.encodeNfa g
  | 21 => TimedWorker.vec ids
  | _ => .released

def outerPlan : Val :=
  .node "FlatMap" [.node "Iter" [.ref 21 []],.node closureName [.ref 20 []]]
def innerFrame (g : Nfa) (id : Nat) : Store :=
  (((base g []).set 1 (.ref 22 [])).set 22 (.node closureName [.ref 20 []])).set 21 (.nat id)
def innerPlan (id : Nat) : Val :=
  .node "Map" [.node "Iter" [.ref 20 [0,id,1]],.node "LabelClosure" []]

theorem outer_exact {img : Array String} (ok : outer.check img = true) (g : Nfa) (ids : List Nat) :
    outer.invoke img world (base g ids) = some outerPlan := by
  rw [outer.invoke_eq ok]
  rfl


end RegexRel.OneReader.RelationOutgoing
