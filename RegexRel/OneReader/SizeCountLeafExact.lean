import RegexRel.OneReader.SizeRecSpineLeaf
import RegexRel.OneReader.SizeRecEntry

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- The common final cap check and returned Result, for any count. -/
theorem count_finish (s origin : Store) (cap n fuel extra : Nat)
    (budget : s 2 = .nat cap) (counted : s 6 = .nat n) :
    (run (world fuel) countCode (extra+3) 43 s).map (fun t => (t 0,origin)) =
      some (outcome (finish cap n),origin) := by
  by_cases room : n ≤ cap
  · have gt : ¬cap < n := by omega
    rw [show extra+3=(extra+2)+1 by omega,run.eq_2,countAt43]
    simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
      binaryValue,binary,room,gt,budget,counted]
    rw [show extra+2=(extra+1)+1 by omega,run.eq_2,countAt45]
    simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,ok,counted]
    rw [run.eq_2,countAt46]
    simp [assignAll,Store.set,outcome,finish,room,ok,counted]
  · have gt : cap < n := by omega
    rw [show extra+3=(extra+2)+1 by omega,run.eq_2,countAt43]
    simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
      binaryValue,binary,room,gt,budget,counted]
    rw [show extra+2=(extra+1)+1 by omega,run.eq_2,countAt44]
    simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,err,counted]
    rw [run.eq_2,countAt46]
    simp [assignAll,Store.set,outcome,finish,room,err,counted]

/-- All five non-vector and non-repeat constructors enter the same exact
count-code arm; this includes refusal under caps zero and one. -/
theorem count_leaf_tag (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (kind : String) (outside : 100 ≤ root)
    (read : sub (s root) path = some (.node "Expr" [.node kind []]))
    (timely : depth ≤ 388)
    (notConcat : tagNumber kind ≠ 3) (notAlt : tagNumber kind ≠ 4)
    (notRepeat : tagNumber kind ≠ 5) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (finish cap 2),s) := by
  have h : ¬388 < depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  let a := frame s [.ref root path,.nat cap,.nat depth]
  let b := a.set 4 (.bool false)
  let c := (b.set 7 (.ref root (path++[0]))).set 8 (.nat (tagNumber kind))
  let d := c.set 6 (.nat 2)
  have h0 : advance (world fuel) countCode[0] a = some (2,b) := by
    simp [a,b,frame3,advance,countCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,
      sub,put,Store.set,End.next,truth,binaryValue,binary,world_const,constant,depthLimit,maxAstDepth,h]
  have nc : (3 == tagNumber kind) = false := by exact beq_eq_false_iff_ne.mpr (Ne.symm notConcat)
  have na : (4 == tagNumber kind) = false := by exact beq_eq_false_iff_ne.mpr (Ne.symm notAlt)
  have nr : (5 == tagNumber kind) = false := by exact beq_eq_false_iff_ne.mpr (Ne.symm notRepeat)
  have h2 : advance (world fuel) countCode[2] b = some (3,c) := by
    simp [a,b,c,frame3,advance,countCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,
      sub,put,Store.set,End.next,truth,world_tag,slots,sub_append,read,notConcat,notAlt,notRepeat, List.find?_cons, Ne.symm notConcat, Ne.symm notAlt, Ne.symm notRepeat,nc,na,nr]
  have h3 : advance (world fuel) countCode[3] c = some (43,d) := by
    simp [c,d,advance,countCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next]
  unfold invoke
  change (run (world fuel) countCode 49 0 a).map (fun t => (t 0,s)) = _
  rw [run_next countAt0 (by decide) h0,run_next countAt2 (by decide) h2,run_next countAt3 (by decide) h3]
  exact count_finish d s cap 2 fuel 43 (by simp [d,c,b,a,frame3,Store.set]) (by simp [d,Store.set])

end RegexRel.OneReader.SizeRec
