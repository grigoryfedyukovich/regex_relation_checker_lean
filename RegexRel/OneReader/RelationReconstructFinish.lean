import RegexRel.OneReader.RelationReconstructPush

namespace RegexRel.OneReader.RelationReconstruct
open RustSearchMachine (Query Key)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Search (collectReversed sourceReconstruct)
set_option maxRecDepth 16000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
def text (w : List Scalar) : Val :=
  .str (String.ofList (w.map RustDebugChar.toChar))

def finish5 (s : Store) : Store := (s.set 14 (.ref 3 [])).set 13 (.ref 3 [])
def finish6 (s : Store) (rev : List Scalar) : Store :=
  (s.set 3 (vec rev.reverse)).set 12 (.node "()" [])
def finish7 (s : Store) (rev : List Scalar) : Store :=
  (s.set 16 (vec rev.reverse)).set 15 (.node "IntoChars" (charVals rev.reverse))
def finish8 (s : Store) (rev : List Scalar) : Store := s.set 0 (text rev.reverse)

theorem revChars (rev : List Scalar) : (charVals rev).reverse = charVals rev.reverse := by
  simp [charVals,List.map_reverse]

theorem finish5_step (s : Store) : advance world code[5] s = some (6,finish5 s) := rfl

theorem finish6_step {s : Store} {rev : List Scalar} (ref : s 13 = .ref 3 [])
    (v : s 3 = vec rev) : advance world code[6] s = some (7,finish6 s rev) := by
  simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,world,atLocal,assign,refer,call,ref,v,finish6,vec,revChars]

theorem finish7_step {s : Store} {rev : List Scalar} (v : s 3 = vec rev.reverse) :
    advance world code[7] s = some (8,finish7 s rev) := by
  simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,world,atLocal,assign,refer,call,v,finish7,vec]

theorem finish8_step {s : Store} {rev : List Scalar} (v : s 15 = .node "IntoChars" (charVals rev.reverse)) :
    advance world code[8] s = some (9,finish8 s rev) := by
  simp [advance,code,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
    Store.set,world,atLocal,assign,refer,call,v,finish8,text,getChars_map]

theorem finish_returns {s : Store} {rev : List Scalar} (h : s 3 = vec rev) :
    Returns world code 5 s (fun t => t 0 = text rev.reverse) := by
  refine Returns.back (c := code[5]) rfl (by decide) (finish5_step s) ?_
  have ref : finish5 s 13 = .ref 3 [] := by simp [finish5,Store.set]
  have v : finish5 s 3 = vec rev := by simp [finish5,Store.set,h]
  refine Returns.back (c := code[6]) rfl (by decide) (finish6_step ref v) ?_
  have v' : finish6 (finish5 s) rev 3 = vec rev.reverse := by simp [finish6,Store.set]
  refine Returns.back (c := code[7]) rfl (by decide) (finish7_step v') ?_
  have v'' : finish7 (finish6 (finish5 s) rev) rev 15 = .node "IntoChars" (charVals rev.reverse) := by
    simp [finish7,Store.set]
  refine Returns.back (c := code[8]) rfl (by decide) (finish8_step v'') ?_
  exact Returns.done (c := code[9]) rfl rfl rfl (by simp [finish8,Store.set])

end RegexRel.OneReader.RelationReconstruct
