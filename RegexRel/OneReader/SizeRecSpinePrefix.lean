import RegexRel.OneReader.SizeRecSpineLeaf
import RegexRel.OneReader.SizeRecArithmetic
namespace RegexRel.OneReader.SizeRec
open RustAstAdapter (Expr)
open SourceMatch.Size
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

local macro "stepBare" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (run_next rfl (by decide) (by
        simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
          Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
          binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
          constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
          $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_))
@[simp] theorem max_call (fuel a b : Nat) (s : Store) :
    (world fuel).call "<usize as Ord>::max" [.nat a,.nat b] s = some (.nat (max a b),s) := by cases fuel <;> rfl
@[simp] theorem sub_call (fuel a b : Nat) (s : Store) :
    (world fuel).call "core::num::<impl usize>::saturating_sub" [.nat a,.nat b] s = some (.nat (a-b),s) := by cases fuel <;> rfl

def repeatVal (root : Nat) (path : List Nat) (child : Val) : Val :=
  .node "Expr" [.node "Repeat" [.node "Box" [.boxPointer "ast::Expr" 8 root (path++[1])],
    .nat 1,optionWord (some 1)],child]

def classState (s : Store) (root cap depth : Nat) (path : List Nat) : Store :=
  let a := frame s [.ref root path,.nat cap,.nat depth]
  let b := ((a.set 4 (.bool false)).set 7 (.ref root (path++[0]))).set 8 (.nat 5)
  (((b.set 26 (.ref root (path++[0,0]))).set 27 (.ref root (path++[0,1]))).set 28 (.ref root (path++[0,2]))).set 32 (.nat 1)

def copiesState (s : Store) (root cap depth : Nat) (path : List Nat) : Store :=
  let t := classState s root cap depth path
  let t := (((t.set 33 (.ref root (path++[0,2,0]))).set 35 (.nat 1)).set 36 (.nat 1)).set 34 (.nat 1)
  let t := ((t.set 38 (.nat 1)).set 39 (.nat 1)).set 37 (.nat 0)
  let t := t.set 31 (.node "" [.nat 1,.nat 0])
  ((t.set 29 (.nat 1)).set 30 (.nat 0)).set 43 (.bool false)

theorem repeat_head (s : Store) (root cap depth fuel : Nat) (path : List Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (s root) path = some (repeatVal root path child))
    (timely : depth ≤ 388) :
    run (world fuel) countCode 49 0 (frame s [.ref root path,.nat cap,.nat depth]) =
      run (world fuel) countCode 46 23 (classState s root cap depth path) := by
  have h : ¬388 < depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  simp only [frame3]
  stepBare [h,slots,read,repeatVal,sub_append,optionWord]
  stepBare [h,slots,read,repeatVal,sub_append,optionWord]
  stepBare [h,slots,read,repeatVal,sub_append,optionWord]
  rfl

theorem repeat_copies (s : Store) (root cap depth fuel : Nat) (path : List Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (s root) path = some (repeatVal root path child)) :
    run (world fuel) countCode 46 23 (classState s root cap depth path) =
      run (world fuel) countCode 42 29 (copiesState s root cap depth path) := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  stepBare [slots,read,repeatVal,sub_append,optionWord,classState,frame3]
  stepBare [slots,read,repeatVal,sub_append,optionWord,classState,frame3]
  stepBare [slots,read,repeatVal,sub_append,optionWord,classState,frame3]
  stepBare [slots,read,repeatVal,sub_append,optionWord,classState,frame3]
  rfl

end RegexRel.OneReader.SizeRec
