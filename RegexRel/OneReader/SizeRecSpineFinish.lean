import RegexRel.OneReader.SizeRecSpinePrefix
namespace RegexRel.OneReader.SizeRec
open RustAstAdapter (Expr)
open SourceMatch.Size
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

local macro "step" ss:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (congrArg (Option.map (fun result => (result 0,$ss)))
      (run_next rfl (by decide) (by
        simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
          Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
          binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
          constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
          $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl))) ?_))
@[simp] theorem mul_call (fuel a b : Nat) (s : Store) :
    (world fuel).call "core::num::<impl usize>::checked_mul" [.nat a,.nat b] s = some (checkedWord (a*b),s) := by cases fuel <;> rfl
@[simp] theorem branch_call (fuel : Nat) (v : Val) (s : Store) :
    (world fuel).call "<Result<usize, NfaBuildError> as Try>::branch" [v] s = withStore s (branch v) := by cases fuel <;> rfl
@[simp] theorem residual_call (fuel : Nat) (v : Val) (s : Store) :
    (world fuel).call "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual" [v] s = withStore s (residual v) := by cases fuel <;> rfl
@[simp] theorem errOr_call (fuel : Nat) (v e : Val) (s : Store) :
    (world fuel).call "std::option::Option::<usize>::ok_or::<NfaBuildError>" [v,e] s = withStore s (errOr v e) := by cases fuel <;> rfl
@[simp] theorem thenJoints_call (fuel n j root : Nat) (tag : String) (s : Store)
    (r1 : root ≠ 1) (r2 : root ≠ 2) (r4 : root ≠ 4) (read : s root = .nat j) :
    (world (fuel+1)).call "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>"
      [.node "Some" [.nat n],.node tag [.ref root []]] s = some (checkedWord (n+j),s) :=
  joints_exact s fuel n j root tag r1 r2 r4 read
@[simp] theorem thenPair_call (fuel n : Nat) (closure : Val) (s : Store) :
    (world (fuel+1)).call "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>"
      [.node "Some" [.nat n],closure] s = some (checkedWord (n+2),s) :=
  pair_exact s fuel n closure

theorem finish_repeat (s origin : Store) (cap fuel n : Nat)
    (counted : s 42 = .nat n) (copies : s 29 = .nat 1) (joints : s 30 = .nat 0)
    (budget : s 2 = .nat cap) (width : cap < word) (funded : n+2 ≤ cap) :
    (run (world (fuel+1)) countCode 35 35 s).map (fun t => (t 0,origin)) =
      some (ok (n+2),origin) := by
  have q : ¬cap < n+2 := by omega
  have nw : n < 2^64 := by unfold word at width; omega
  have nw2 : n+2 < 2^64 := by unfold word at width; omega
  have nword : n < 18446744073709551616 := by omega
  have nword2 : n+2 < 18446744073709551616 := by omega
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  step origin [counted,copies,joints,budget,nw,nw2,nword,nword2,checkedWord,optionWord,withStore,errOr,branch,q]
  rw [run.eq_2,countAt46]
  simp [assignAll,Store.set,ok]

end RegexRel.OneReader.SizeRec
