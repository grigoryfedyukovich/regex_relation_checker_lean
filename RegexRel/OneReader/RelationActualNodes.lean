import RegexRel.OneReader.RelationSearchStorageFacts

/-! The actual search node has the original reader's empty-tag tuple
for a non-root parent. The older independent reconstruction proof used
a labeled tuple. This companion representation keeps the actual fields
and proves the raw parent-walk directly, without converting the
first-party result or asserting native tag equivalence. -/
namespace RegexRel.OneReader.RelationActualNodes
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open RelationReconstruct (world vec charVals get_node checkedIndex tagged pushed nextFrame
    atLocal assign refer call)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
def nodeVal {q : Query} (encode : Key q → Val) (n : Node q) : Val :=
  .node "SearchNode" [encode n.key, match n.incoming with
    | none => .node "None" []
    | some (id,c) => .node "Some" [.node "" [.nat id,.char (RustDebugChar.toChar c)]]]
def nodesVal {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q) : Val :=
  .node "slice" (st.nodes.map (nodeVal encode))
def LoopFrame {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (id : Nat) (rev : List Scalar) (s : Store) : Prop :=
  s 1 = .ref 17 [] ∧ s 17 = nodesVal encode st ∧ s 2 = .nat id ∧ s 3 = vec rev

theorem index_step {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} {n : Node q}
    (frame : LoopFrame encode st id rev s) (found : nodeAt st id = some n) :
    advance world RelationReconstruct.code[1] s = some (2,checkedIndex s id st.nodes.length) := by
  obtain ⟨h1,h17,h2,h3⟩ := frame
  have bound := get_node found
  simp [advance,RelationReconstruct.code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,RelationReconstruct.world,RelationReconstruct.atLocal,RelationReconstruct.assign,unaryValue,binaryValue,binary,compareUnsigned,truth,
    nodesVal,h1,h17,h2,h3,bound,checkedIndex]

def indexFrame {q : Query} (encode : Key q → Val) (st : RustSearchStorage.Store q)
    (id : Nat) (rev : List Scalar) (s : Store) : Prop :=
  LoopFrame encode st id rev s ∧ s 4 = .nat id

theorem index_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : LoopFrame encode st id rev s) :
    indexFrame encode st id rev (checkedIndex s id st.nodes.length) := by
  rcases h with ⟨h1,h17,h2,h3⟩
  simp [indexFrame,LoopFrame,checkedIndex,Store.set,h1,h17,h2,h3]

theorem tag_step {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} {n : Node q}
    (h : indexFrame encode st id rev s) (found : nodeAt st id = some n) :
    advance world RelationReconstruct.code[2] s =
      some (if n.incoming.isSome then 3 else 5, tagged s (if n.incoming.isSome then 1 else 0)) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  have bound := get_node found
  have get : st.nodes[id]? = some n := found
  have eq : st.nodes[id] = n := (List.getElem?_eq_some_iff.mp get).2
  have mapped : (st.nodes.map (nodeVal encode))[id]? = some (nodeVal encode n) := by simp [get]
  cases inc : n.incoming <;>
    simp [advance,RelationReconstruct.code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      Store.set,RelationReconstruct.world,RelationReconstruct.atLocal,RelationReconstruct.assign,truth,nodesVal,nodeVal,h1,h17,h2,h3,h4,bound,mapped,get,eq,inc,tagged]


theorem push_step {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} {n : Node q} {parent : Nat} {c : Scalar}
    (h : indexFrame encode st id rev s) (found : nodeAt st id = some n)
    (inc : n.incoming = some (parent,c)) :
    advance world RelationReconstruct.code[3] s = some (4, pushed s parent c rev) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  have bound := get_node found
  have get : st.nodes[id]? = some n := found
  have eq : st.nodes[id] = n := (List.getElem?_eq_some_iff.mp get).2
  simp [advance,RelationReconstruct.code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,RelationReconstruct.world,RelationReconstruct.atLocal,RelationReconstruct.assign,RelationReconstruct.refer,RelationReconstruct.call,truth,nodesVal,nodeVal,h1,h17,h2,h3,h4,
    bound,get,eq,inc,pushed,vec,charVals]

theorem parent_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : indexFrame encode st id rev s)
    (parent : Nat) (c : Scalar) :
    LoopFrame encode st parent (rev ++ [c]) (nextFrame (pushed s parent c rev) parent) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  simp [LoopFrame,pushed,nextFrame,Store.set,h1,h17,h2,h3]



theorem actual_push {q : Query} {s : Store} {r : Val}
    (encode : Key q → Val) (st : RustSearchStorage.Store q) (n : Node q)
    (read : RelationSearch.deref s r = some (nodesVal encode st)) :
    RelationSearch.pushSlice s r (nodeVal encode n) =
      RelationSearch.writeRef s r (nodesVal encode {st with nodes := st.nodes ++ [n]}) := by
  simp [RelationSearch.pushSlice,read,nodesVal]

theorem actual_index {q : Query} {s : Store} {root : Nat} {path : List Nat}
    (encode : Key q → Val) (st : RustSearchStorage.Store q) (id : Nat) (n : Node q)
    (read : RelationSearch.deref s (.ref root path) = some (nodesVal encode st))
    (found : st.nodes[id]? = some n) :
    RelationSearch.indexRef s (.ref root path) id = some (.ref root (path ++ [id])) := by
  simp [RelationSearch.indexRef,read,nodesVal,found]

end RegexRel.OneReader.RelationActualNodes
