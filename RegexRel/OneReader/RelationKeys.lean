import RegexRel.OneReader.ReportHelpers
import RegexRel.OneReader.WorkerSpec
import RegexRel.RustSearchStorage

/-! The derived key callbacks used by the product/single visited table.
The actual bodies decide which field is compared/cloned or supplied to the
library hash service, and in what order. No byte hash-table proof. -/
namespace RegexRel.OneReader.RelationKeys
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
open TimedWorker (vec getVec)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

inductive Id where
  | productClone | productHash | productEq
  | singleClone | singleHash | singleEq
  deriving Repr, DecidableEq

def Id.capture : Id → Capture
  | .productClone => ⟨5920,5928,
    "fn analysis::<impl at src/analysis.rs:61:10: 61:15>::clone(_1: &analysis::ProductKey) -> analysis::ProductKey {",
    [(["_3 = &((*_1).0: std::vec::Vec<usize>);"], "_2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"),
     (["_5 = &((*_1).1: std::vec::Vec<usize>);"], "_4 = <Vec<usize> as Clone>::clone(copy _5) -> [return: bb2, unwind unreachable];"),
     (["_0 = analysis::ProductKey { left: move _2, right: move _4 };"], "return;")]⟩
  | .productHash => ⟨5999,6007,
    "fn analysis::<impl at src/analysis.rs:61:28: 61:32>::hash(_1: &analysis::ProductKey, _2: &mut __H) -> () {",
    [(["_4 = &((*_1).0: std::vec::Vec<usize>);"], "_3 = <Vec<usize> as Hash>::hash::<__H>(copy _4, copy _2) -> [return: bb1, unwind unreachable];"),
     (["_5 = &((*_1).1: std::vec::Vec<usize>);"], "_0 = <Vec<usize> as Hash>::hash::<__H>(copy _5, copy _2) -> [return: bb2, unwind unreachable];"),
     ([], "return;")]⟩
  | .productEq => ⟨6022,6032,
    "fn analysis::<impl at src/analysis.rs:61:34: 61:43>::eq(_1: &analysis::ProductKey, _2: &analysis::ProductKey) -> bool {",
    [(["_4 = &((*_1).0: std::vec::Vec<usize>);", "_5 = &((*_2).0: std::vec::Vec<usize>);"], "_3 = <Vec<usize> as PartialEq>::eq(move _4, move _5) -> [return: bb1, unwind unreachable];"),
     ([], "switchInt(move _3) -> [0: bb3, otherwise: bb2];"),
     (["_6 = &((*_1).1: std::vec::Vec<usize>);", "_7 = &((*_2).1: std::vec::Vec<usize>);"], "_0 = <Vec<usize> as PartialEq>::eq(move _6, move _7) -> [return: bb4, unwind unreachable];"),
     (["_0 = const false;"], "goto -> bb4;"),
     ([], "return;")]⟩
  | .singleClone => ⟨6058,6064,
    "fn analysis::<impl at src/analysis.rs:67:10: 67:15>::clone(_1: &SubsetKey) -> SubsetKey {",
    [(["_3 = &((*_1).0: std::vec::Vec<usize>);"], "_2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];"),
     (["_0 = SubsetKey(move _2);"], "return;")]⟩
  | .singleHash => ⟨6112,6118,
    "fn analysis::<impl at src/analysis.rs:67:28: 67:32>::hash(_1: &SubsetKey, _2: &mut __H) -> () {",
    [(["_3 = &((*_1).0: std::vec::Vec<usize>);"], "_0 = <Vec<usize> as Hash>::hash::<__H>(copy _3, copy _2) -> [return: bb1, unwind unreachable];"),
     ([], "return;")]⟩
  | .singleEq => ⟨6128,6135,
    "fn analysis::<impl at src/analysis.rs:67:34: 67:43>::eq(_1: &SubsetKey, _2: &SubsetKey) -> bool {",
    [(["_3 = &((*_1).0: std::vec::Vec<usize>);", "_4 = &((*_2).0: std::vec::Vec<usize>);"], "_0 = <Vec<usize> as PartialEq>::eq(move _3, move _4) -> [return: bb1, unwind unreachable];"),
     ([], "return;")]⟩

def arg (i : Nat) : Arg := .at ⟨i,[]⟩
def fieldRef (dst owner index : Nat) : Loc × Rhs :=
  (⟨dst,[]⟩,.ref ⟨owner,[.deref,.field index]⟩)
def cloneField (index dst tmp next : Nat) : Code :=
  ⟨[fieldRef tmp 1 index],.call ⟨dst,[]⟩ "<Vec<usize> as Clone>::clone" [arg tmp] next⟩
def hashField (index dst tmp next : Nat) : Code :=
  ⟨[fieldRef tmp 1 index],.call ⟨dst,[]⟩ "<Vec<usize> as Hash>::hash::<__H>" [arg tmp,arg 2] next⟩
def compareField (index dst a b next : Nat) : Code :=
  ⟨[fieldRef a 1 index,fieldRef b 2 index],.call ⟨dst,[]⟩ "<Vec<usize> as PartialEq>::eq" [arg a,arg b] next⟩
def construct (name : String) (args : List Arg) : Code :=
  ⟨[(⟨0,[]⟩,.make name args)],.ret⟩
def Id.code : Id → List Code
  | .productClone => [cloneField 0 2 3 1,cloneField 1 4 5 2,construct "ProductKey" [arg 2,arg 4]]
  | .productHash => [hashField 0 3 4 1,hashField 1 0 5 2,⟨[],.ret⟩]
  | .productEq => [compareField 0 3 4 5 1,⟨[],.switch (arg 3) [(0,3)] (some 2)⟩,
      compareField 1 0 6 7 4,⟨[(⟨0,[]⟩,.use (.bool false))],.goto 4⟩,⟨[],.ret⟩]
  | .singleClone => [cloneField 0 2 3 1,construct "SubsetKey" [arg 2]]
  | .singleHash => [hashField 0 0 3 1,⟨[],.ret⟩]
  | .singleEq => [compareField 0 0 3 4 1,⟨[],.ret⟩]

def Id.body (x : Id) : CheckedBody := ⟨x.capture,x.code⟩
#guard decide ([Id.productClone,.productHash,.productEq,.singleClone,.singleHash,.singleEq].all
  (fun x => decide (compile x.capture.text = some x.code)))

def product (a b : List Nat) : Val := .node "ProductKey" [vec a,vec b]
def subset (a : List Nat) : Val := .node "SubsetKey" [vec a]
def frame (a b : Val) (journal : List Val := []) : Store
  | 1 => .ref 20 []
  | 2 => .ref 21 []
  | 20 => a
  | 21 => b
  | 22 => .node "HashInput" journal
  | _ => .released

def world : World :=
  ⟨fun _ => 0, fun _ => none, fun name args s => match name,args with
    | "<Vec<usize> as Clone>::clone",[.ref root p] => do
      let v ← sub (s root) p
      let xs ← getVec v
      return (vec xs,s)
    | "<Vec<usize> as PartialEq>::eq",[.ref r p,.ref r' p'] => do
      let a ← (sub (s r) p).bind getVec
      let b ← (sub (s r') p').bind getVec
      return (.bool (decide (a=b)),s)
    | "<Vec<usize> as Hash>::hash::<__H>",[.ref root p,.ref 21 []] => do
      let xs ← (sub (s root) p).bind getVec
      let .node "HashInput" old := s 22 | none
      return (.node "()" [],s.set 22 (.node "HashInput" (old ++ [vec xs])))
    | _,_ => none ⟩

def Id.invoke (x : Id) (img : Array String) (s : Store) : Option Val := x.body.invoke img world s
def Id.hashInputs (x : Id) (img : Array String) (s : Store) : Option Val := do
  guard (x.body.check img)
  let code ← compile x.capture.text
  let t ← run world code code.length 0 s
  return t 22


end RegexRel.OneReader.RelationKeys
