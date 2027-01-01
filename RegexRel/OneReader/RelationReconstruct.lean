import RegexRel.OneReader.ReportHelpers
import RegexRel.SourceRelation.SearchWitness

/-! Actual generic product/single witness reconstruction, including the
11-block loop and explicit vector and string library operations. -/
namespace RegexRel.OneReader.RelationReconstruct
open LinkedBodies (Capture)
open ReportHelpers (CheckedBody)
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def capture : Capture := ⟨14590,14616,
  "fn analysis::reconstruct(_1: &[analysis::SearchNode<K>], _2: usize) -> std::string::String {",
  [([], "_3 = Vec::<char>::new() -> [return: bb1, unwind unreachable];"),
   (["_4 = copy _2;", "_5 = PtrMetadata(copy _1);", "_6 = Lt(copy _4, copy _5);"], "assert(move _6, \"index out of bounds: the length is {} but the index is {}\", move _5, copy _4) -> [success: bb2, unwind unreachable];"),
   (["_7 = discriminant(((*_1)[_4].1: std::option::Option<(usize, char)>));"], "switchInt(move _7) -> [1: bb3, 0: bb5, otherwise: bb10];"),
   (["_8 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).0: usize);", "_9 = copy (((((*_1)[_4].1: std::option::Option<(usize, char)>) as Some).0: (usize, char)).1: char);", "_11 = &mut _3;"], "_10 = Vec::<char>::push(move _11, copy _9) -> [return: bb4, unwind unreachable];"),
   (["_2 = copy _8;"], "goto -> bb1;"),
   (["_14 = &mut _3;"], "_13 = <Vec<char> as DerefMut>::deref_mut(move _14) -> [return: bb6, unwind unreachable];"),
   ([], "_12 = core::slice::<impl [char]>::reverse(copy _13) -> [return: bb7, unwind unreachable];"),
   (["_16 = move _3;"], "_15 = <Vec<char> as IntoIterator>::into_iter(move _16) -> [return: bb8, unwind unreachable];"),
   ([], "_0 = <std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>(move _15) -> [return: bb9, unwind unreachable];"),
   ([], "return;"),
   ([], "unreachable;")]⟩
def atLocal (r : Nat) (p : List Step := []) : Arg := .at ⟨r,p⟩
def assign (r : Nat) (rhs : Rhs) : Loc × Rhs := (⟨r,[]⟩,rhs)
def refer (r : Nat) : Rhs := .ref ⟨r,[]⟩
def call (r : Nat) (name : String) (args : List Arg) (n : Nat) : End :=
  .call ⟨r,[]⟩ name args n

def code : List Code :=
  [⟨[],call 3 "Vec::<char>::new" [] 1⟩,
   ⟨[assign 4 (.use (atLocal 2)), assign 5 (.op "PtrMetadata" [atLocal 1]),
      assign 6 (.op "Lt" [atLocal 4,atLocal 5])],.check true (atLocal 6) 2⟩,
   ⟨[assign 7 (.disc ⟨1,[.deref,.index 4,.field 1]⟩)],.switch (atLocal 7) [(1,3),(0,5)] (some 10)⟩,
   ⟨[assign 8 (.use (atLocal 1 [.deref,.index 4,.field 1,.variant "Some",.field 0,.field 0])),
      assign 9 (.use (atLocal 1 [.deref,.index 4,.field 1,.variant "Some",.field 0,.field 1])),
      assign 11 (refer 3)],call 10 "Vec::<char>::push" [atLocal 11,atLocal 9] 4⟩,
   ⟨[assign 2 (.use (atLocal 8))],.goto 1⟩,
   ⟨[assign 14 (refer 3)],call 13 "<Vec<char> as DerefMut>::deref_mut" [atLocal 14] 6⟩,
   ⟨[],call 12 "core::slice::<impl [char]>::reverse" [atLocal 13] 7⟩,
   ⟨[assign 16 (.use (atLocal 3))],call 15 "<Vec<char> as IntoIterator>::into_iter" [atLocal 16] 8⟩,
   ⟨[],call 0 "<std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>" [atLocal 15] 9⟩,
   ⟨[],.ret⟩,⟨[],.stop⟩]

#guard decide (compile capture.text = some code)

def body : CheckedBody := ⟨capture,code⟩
def charVals (word : List Scalar) : List Val := word.map (fun c => .char (RustDebugChar.toChar c))
def vec (word : List Scalar) : Val := .node "Chars" (charVals word)
def nodeVal {q : Query} (encode : Key q → Val) (n : Node q) : Val :=
  .node "SearchNode" [encode n.key, match n.incoming with
    | none => .node "None" []
    | some (id,c) => .node "Some" [.node "tuple" [.nat id,.char (RustDebugChar.toChar c)]]]
def nodesVal {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q) : Val :=
  .node "slice" (st.nodes.map (nodeVal encode))
def getChars : List Val → Option (List Char)
  | [] => some []
  | .char c :: cs => (getChars cs).map (c :: ·)
  | _ => none

def world : World :=
  ⟨(fun | "Some" => 1 | _ => 0), fun _ => none,
   fun name args s => match name,args with
     | "Vec::<char>::new",[] => some (.node "Chars" [],s)
     | "Vec::<char>::push",[.ref 3 [],.char c] => do
       let .node "Chars" xs := s 3 | none
       pure (.node "()" [],s.set 3 (.node "Chars" (xs ++ [.char c])))
     | "<Vec<char> as DerefMut>::deref_mut",[.ref 3 []] => some (.ref 3 [],s)
     | "core::slice::<impl [char]>::reverse",[.ref 3 []] => do
       let .node "Chars" xs := s 3 | none
       pure (.node "()" [],s.set 3 (.node "Chars" xs.reverse))
     | "<Vec<char> as IntoIterator>::into_iter",[.node "Chars" xs] =>
       some (.node "IntoChars" xs,s)
     | "<std::vec::IntoIter<char> as Iterator>::collect::<std::string::String>",[.node "IntoChars" xs] => do
       pure (.str (String.ofList (← getChars xs)),s)
     | _,_ => none ⟩

def start {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q) (id : Nat) : Store
  | 1 => .ref 17 []
  | 2 => .nat id
  | 17 => nodesVal encode st
  | _ => .released

def invoke {q : Query} (img : Array String) (encode : Key q → Val)
    (st : RustSearchStorage.Store q) (id fuel : Nat) : Option Val :=
  if body.check img then (run world (compile capture.text |>.getD []) fuel 0 (start encode st id)).map (· 0)
  else none

theorem getChars_map (w : List Scalar) :
    getChars (charVals w) = some (w.map RustDebugChar.toChar) := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change (getChars (charVals cs)).map (RustDebugChar.toChar c :: ·) = _
    rw [ih]; rfl

def LoopFrame {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (id : Nat) (rev : List Scalar) (s : Store) : Prop :=
  s 1 = .ref 17 [] ∧ s 17 = nodesVal encode st ∧ s 2 = .nat id ∧ s 3 = vec rev

theorem get_node {q : Query} {st : RustSearchStorage.Store q}
    {id : Nat} {n : Node q} (h : nodeAt st id = some n) :
    id < st.nodes.length := by
  unfold nodeAt at h
  exact List.getElem?_eq_some_iff.mp h |>.1

def checkedIndex (s : Store) (id len : Nat) : Store :=
  ((s.set 4 (.nat id)).set 5 (.nat len)).set 6 (.bool true)

theorem index_step {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} {n : Node q}
    (frame : LoopFrame encode st id rev s) (found : nodeAt st id = some n) :
    advance world code[1] s = some (2,checkedIndex s id st.nodes.length) := by
  obtain ⟨h1,h17,h2,h3⟩ := frame
  have bound := get_node found
  simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,world,atLocal,assign,unaryValue,binaryValue,binary,compareUnsigned,truth,
    nodesVal,h1,h17,h2,h3,bound,checkedIndex]

def indexFrame {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (id : Nat) (rev : List Scalar) (s : Store) : Prop :=
  LoopFrame encode st id rev s ∧ s 4 = .nat id

theorem index_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : LoopFrame encode st id rev s) :
    indexFrame encode st id rev (checkedIndex s id st.nodes.length) := by
  rcases h with ⟨h1,h17,h2,h3⟩
  simp [indexFrame,LoopFrame,checkedIndex,Store.set,h1,h17,h2,h3]

def tagged (s : Store) (tag : Nat) : Store := s.set 7 (.nat tag)

theorem tag_step {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} {n : Node q}
    (h : indexFrame encode st id rev s) (found : nodeAt st id = some n) :
    advance world code[2] s =
      some (if n.incoming.isSome then 3 else 5, tagged s (if n.incoming.isSome then 1 else 0)) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  have bound := get_node found
  have get : st.nodes[id]? = some n := found
  have eq : st.nodes[id] = n := (List.getElem?_eq_some_iff.mp get).2
  have mapped : (st.nodes.map (nodeVal encode))[id]? = some (nodeVal encode n) := by simp [get]
  cases inc : n.incoming <;>
    simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      Store.set,world,atLocal,assign,truth,nodesVal,nodeVal,h1,h17,h2,h3,h4,bound,mapped,get,eq,inc,tagged]


end RegexRel.OneReader.RelationReconstruct
