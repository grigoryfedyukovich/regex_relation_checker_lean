import RegexRel.OneReader.SizeCountVectorTail
import RegexRel.OneReader.SizeSliceModel

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

local macro "vecStep" origin:ident atPc:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (congrArg (Option.map (fun result => (result 0,$origin)))
    (run_next $atPc (by decide) (by
      simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
        Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
        binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
        constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
        $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl))) ?_))

@[simp] theorem vec_isEmpty_call (s : Store) (root fuel : Nat) (path : List Nat) (values : List Val)
    (held : sub (s root) path = some (.node "slice" values)) :
    (world fuel).call "Vec::<Expr>::is_empty" [.ref root path] s =
      some (.bool values.isEmpty,s) := by
  cases fuel <;> simp [world,lib,readRef,held]

@[simp] theorem vec_deref_call (s : Store) (root fuel : Nat) (path : List Nat) (values : List Val)
    (held : sub (s root) path = some (.node "slice" values)) :
    (world fuel).call "<Vec<Expr> as Deref>::deref" [.ref root path] s =
      some (.ref root path,s) := by
  cases fuel <;> simp [world,lib,readRef,held]

/-- Each sum callback is a real call in the supplied world, with exact
slice path and its actual initial count, rather than an outer-result premise. -/
def VectorCall (s : Store) (root fuel cap depth own : Nat) (path : List Nat)
    (res : Except Refusal Nat) : Prop :=
  ∀ t : Store, t root = s root →
    (world fuel).call "sum_states" [.nat own,.ref root (path++[0,0]),.nat cap,.nat depth] t =
      some (outcome res,t)

theorem count_alt_exact (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (values : List Val) (res : Except Refusal Nat)
    (outside : 100 ≤ root) (timely : depth ≤ 388)
    (read : sub (s root) path = some (.node "Expr" [.node "Alt" [.node "slice" values]]))
    (called : VectorCall s root fuel cap depth 2 path res) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (res >>= finish cap),s) := by
  have h : ¬388 < depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  unfold VectorCall at called
  simp only [invoke,frame3]
  vecStep s countAt0 [h]
  vecStep s countAt2 [slots,read,sub_append]
  vecStep s countAt5 [slots,read,sub_append]
  vecStep s countAt16 [slots,read,sub_append]
  vecStep s countAt17 [slots,called,sub_append]
  apply count_after_alt <;> simp [Store.set,outcome]

theorem count_concat_nonempty_exact (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (v : Val) (vs : List Val) (res : Except Refusal Nat)
    (outside : 100 ≤ root) (timely : depth ≤ 388)
    (read : sub (s root) path = some (.node "Expr" [.node "Concat" [.node "slice" (v::vs)]]))
    (called : VectorCall s root fuel cap depth 0 path res) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (res >>= finish cap),s) := by
  have h : ¬388 < depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  unfold VectorCall at called
  simp only [invoke,frame3]
  vecStep s countAt0 [h]
  vecStep s countAt2 [slots,read,sub_append]
  vecStep s countAt6 [slots,read,sub_append]
  vecStep s countAt7 [slots,read,sub_append]
  vecStep s countAt9 [slots,read,sub_append]
  vecStep s countAt10 [slots,called,sub_append]
  apply count_after_concat <;> simp [Store.set,outcome]

theorem count_concat_empty_exact (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (outside : 100 ≤ root) (timely : depth ≤ 388)
    (read : sub (s root) path = some (.node "Expr" [.node "Concat" [.node "slice" []]]))
    (called : VectorCall s root fuel cap depth 2 path (.ok 2)) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (finish cap 2),s) := by
  have h : ¬388 < depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  unfold VectorCall at called
  simp only [invoke,frame3]
  vecStep s countAt0 [h]
  vecStep s countAt2 [slots,read,sub_append]
  vecStep s countAt6 [slots,read,sub_append]
  vecStep s countAt7 [slots,read,sub_append]
  vecStep s countAt8 [slots,read,sub_append]
  vecStep s countAt16 [slots,read,sub_append]
  vecStep s countAt17 [slots,called,sub_append]
  simpa [Except.bind,bind] using count_after_alt _ s cap fuel 36 (.ok 2)
    (by simp [Store.set]) (by simp [Store.set,outcome])

end RegexRel.OneReader.SizeRec
