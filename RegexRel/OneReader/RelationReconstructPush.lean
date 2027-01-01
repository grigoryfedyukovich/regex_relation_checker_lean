import RegexRel.OneReader.RelationReconstruct

namespace RegexRel.OneReader.RelationReconstruct
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
def pushed (s : Store) (parent : Nat) (c : Scalar) (rev : List Scalar) : Store :=
  ((((s.set 8 (.nat parent)).set 9 (.char (RustDebugChar.toChar c))).set 11 (.ref 3 [])).set
    3 (vec (rev ++ [c]))).set 10 (.node "()" [])

theorem push_step {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} {n : Node q} {parent : Nat} {c : Scalar}
    (h : indexFrame encode st id rev s) (found : nodeAt st id = some n)
    (inc : n.incoming = some (parent,c)) :
    advance world code[3] s = some (4, pushed s parent c rev) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  have bound := get_node found
  have get : st.nodes[id]? = some n := found
  have eq : st.nodes[id] = n := (List.getElem?_eq_some_iff.mp get).2
  simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,world,atLocal,assign,refer,call,truth,nodesVal,nodeVal,h1,h17,h2,h3,h4,
    bound,get,eq,inc,pushed,vec,charVals]

def nextFrame (s : Store) (parent : Nat) : Store := s.set 2 (.nat parent)

theorem parent_step {s : Store} {parent : Nat} (h : s 8 = .nat parent) :
    advance world code[4] s = some (1,nextFrame s parent) := by
  simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,world,atLocal,assign,h,nextFrame]

theorem parent_ready {q : Query} {encode : Key q → Val} {st : RustSearchStorage.Store q}
    {id : Nat} {rev : List Scalar} {s : Store} (h : indexFrame encode st id rev s)
    (parent : Nat) (c : Scalar) :
    LoopFrame encode st parent (rev ++ [c]) (nextFrame (pushed s parent c rev) parent) := by
  rcases h with ⟨⟨h1,h17,h2,h3⟩,h4⟩
  simp [LoopFrame,pushed,nextFrame,Store.set,h1,h17,h2,h3]


end RegexRel.OneReader.RelationReconstruct
