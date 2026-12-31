import RegexRel.OneReader.SizeCountLeafExact
import RegexRel.OneReader.SizeRecSpineFinish

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

@[simp] theorem thenJoints_checked (fuel n j root : Nat) (tag : String) (s : Store)
    (r1 : root ≠ 1) (r2 : root ≠ 2) (r4 : root ≠ 4) (read : s root = .nat j) :
    (world (fuel+1)).call "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>"
      [checkedWord n,.node tag [.ref root []]] s = some (checkedWord (n+j),s) := by
  by_cases h : n < word
  · simp only [checkedWord,h,ite_true,optionWord] at *
    simpa only [checkedWord,optionWord] using thenJoints_call fuel n j root tag s r1 r2 r4 read
  · have h' : ¬ n+j < word := by omega
    simp [checkedWord,h,h',optionWord,world,lib]

@[simp] theorem thenPair_checked (fuel n : Nat) (closure : Val) (s : Store) :
    (world (fuel+1)).call "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>"
      [checkedWord n,closure] s = some (checkedWord (n+2),s) := by
  by_cases h : n < word
  · simp only [checkedWord,h,ite_true,optionWord] at *
    simpa only [checkedWord,optionWord] using thenPair_call fuel n closure s
  · have h' : ¬ n+2 < word := by omega
    simp [checkedWord,h,h',optionWord,world,lib]

local macro "countStep" origin:ident atPc:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (congrArg (Option.map (fun result => (result 0,$origin)))
    (run_next $atPc (by decide) (by
      simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
        Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
        binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
        constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
        $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl))) ?_))

/-- General checked arithmetic tail, including each of the actual overflow
short-circuits. It never calls a closure after a failed preceding operation. -/
theorem count_repeat_finish (s origin : Store) (cap fuel n c j extra : Nat)
    (counted : s 42 = .nat n) (copyHeld : s 29 = .nat c) (jointHeld : s 30 = .nat j)
    (budget : s 2 = .nat cap) (width : cap < word) :
    (run (world (fuel+1)) countCode (extra+10) 35 s).map (fun t => (t 0,origin)) =
      some (outcome (finish cap (n*c+j+2)),origin) := by
  countStep origin countAt35 [counted,copyHeld]
  countStep origin countAt36 [jointHeld,thenJoints_checked]
  countStep origin countAt37 [thenPair_checked]
  by_cases fit : n*c+j+2 < word
  · change n*c+j+2 < 18446744073709551616 at fit
    countStep origin countAt38 [checkedWord,optionWord,fit,errOr,withStore]
    countStep origin countAt39 [branch,withStore]
    countStep origin countAt40 [fit]
    countStep origin countAt41 [fit]
    apply count_finish <;> simp [Store.set,budget,ok,outcome,fit]
  · change ¬ n*c+j+2 < 18446744073709551616 at fit
    countStep origin countAt38 [checkedWord,optionWord,fit,errOr,withStore]
    countStep origin countAt39 [branch,withStore]
    countStep origin countAt40 [fit]
    countStep origin countAt42 [residual,withStore,fit]
    rw [run.eq_2,countAt46]
    have room : ¬ n*c+j+2 ≤ cap := by unfold word at width; omega
    simp [assignAll,Store.set,outcome,finish,room,err,fit]

end RegexRel.OneReader.SizeRec
