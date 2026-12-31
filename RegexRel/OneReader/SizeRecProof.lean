import RegexRel.OneReader.SizeRecSteps

namespace RegexRel.OneReader.SizeRec

open RustAstAdapter (Expr)
open SourceMatch.Size

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

@[simp] theorem world_const (fuel : Nat) : (world fuel).const = constant := by cases fuel <;> rfl
@[simp] theorem world_tag (fuel : Nat) : (world fuel).tagNumber = tagNumber := by cases fuel <;> rfl

@[simp] theorem frame2 (s : Store) (a b : Val) : frame s [a,b] = (s.set 1 a).set 2 b := rfl
@[simp] theorem frame3 (s : Store) (a b c : Val) : frame s [a,b,c] = ((s.set 1 a).set 2 b).set 3 c := rfl
@[simp] theorem frame4 (s : Store) (a b c d : Val) : frame s [a,b,c,d] = (((s.set 1 a).set 2 b).set 3 c).set 4 d := rfl

@[simp] theorem count_call (n root cap depth : Nat) (path : List Nat) (s : Store) :
    (world (n+1)).call "count_states" [.ref root path,.nat cap,.nat depth] s =
      invoke (world n) countCode 49 [.ref root path,.nat cap,.nat depth] s := rfl

local macro "stepSize" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (rw [run.eq_2]; simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
      binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
      constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,$h,*]))

theorem declared_wrapper (n root cap : Nat) (path : List Nat) (s : Store) :
    invoke (world (n+1)) requiredCode 2 [.ref root path,.nat cap] s =
      ((invoke (world n) countCode 49 [.ref root path,.nat cap,.nat 1]
        ((s.set 1 (.ref root path)).set 2 (.nat cap))).map fun r => (r.1,s)) := by
  simp only [invoke,frame2]
  stepSize [count_call]
  rw [show invoke (world n) countCode 49 [.ref root path,.nat cap,.nat 1]
        ((s.set 1 (.ref root path)).set 2 (.nat cap)) =
      (run (world n) countCode 49 0
        (((((s.set 1 (.ref root path)).set 2 (.nat cap)).set 1 (.ref root path)).set 2 (.nat cap)).set 3
          (.nat 1))).map (fun t => (t 0,((s.set 1 (.ref root path)).set 2 (.nat cap)))) from rfl]
  cases h : run (world n) countCode 49 0
        (((((s.set 1 (.ref root path)).set 2 (.nat cap)).set 1 (.ref root path)).set 2 (.nat cap)).set 3
          (.nat 1)) <;>
    simp [run.eq_2, assignAll, Store.set]


theorem sub_append (v : Val) (p q : List Nat) :
    sub v (p ++ q) = (sub v p).bind (fun t => sub t q) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    cases v <;> simp [sub,ih]
    case node tag fields =>
      cases h : fields[a]? <;> simp [h,ih]

@[simp] theorem sub_snoc (v : Val) (p : List Nat) (n : Nat) :
    sub v (p ++ [n]) = (sub v p).bind (fun t => sub t [n]) := sub_append v p [n]

theorem count_excess_depth (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (tooDeep : 388 < depth) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (err .depthLimit,s) := by
  simp only [invoke,frame3]
  stepSize [tooDeep]
  stepSize [tooDeep]
  stepSize [tooDeep]

end RegexRel.OneReader.SizeRec
