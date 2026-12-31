import RegexRel.OneReader.SizeCountRepeatFinish
import RegexRel.OneReader.SizeCountRepeatPointer
namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

local macro "step" origin:ident atPc:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (congrArg (Option.map (fun result => (result 0,$origin)))
    (run_next $atPc (by decide) (by
      simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
        Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
        binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
        constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
        $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl))) ?_))

theorem repeat_child_any (t origin : Store) (root cap depth fuel c j extra : Nat) (path : List Nat)
    (res : Except Refusal Nat) (outside : 100 ≤ root)
    (ptr : t 46 = .ref root (path++[1]))
    (nextDepth : t 48 = .node "" [.nat (depth+1),.bool false])
    (budget : t 2 = .nat cap) (copiesHeld : t 29 = .nat c) (jointsHeld : t 30 = .nat j)
    (width : cap < word)
    (recur : ∀ u : Store, u root = t root →
      invoke (world fuel) countCode 49 [.ref root (path++[1]),.nat cap,.nat (depth+1)] u =
      some (outcome res,u)) :
    (run (world (fuel+1)) countCode (extra+14) 30 t).map (fun r => (r 0,origin)) =
      some (outcome (res >>= fun n => finish cap (n*c+j+2)),origin) := by
  have slots (i : Nat) (hi : i ≤ 80) : root ≠ i := by omega
  cases res with
  | ok n =>
    simp only [outcome] at recur
    step origin countAt30 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
    step origin countAt31 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
    step origin countAt32 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
    step origin countAt33 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
    apply count_repeat_finish <;> simp [Store.set,budget,copiesHeld,jointsHeld,width,Except.bind,bind,outcome]
  | error why =>
    cases why <;>
      (simp only [outcome] at recur
       step origin countAt30 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
       step origin countAt31 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
       step origin countAt32 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch]
       step origin countAt34 [ptr,nextDepth,budget,copiesHeld,jointsHeld,slots,recur,withStore,branch,residual]
       rw [run.eq_2,countAt46]
       simp [assignAll,Store.set,outcome,Except.bind,bind,err])

theorem repeat_zero_any (t origin : Store) (cap fuel j extra : Nat)
    (copiesHeld : t 29 = .nat 0) (jointsHeld : t 30 = .nat j)
    (budget : t 2 = .nat cap) (width : cap < word) :
    (run (world (fuel+1)) countCode (extra+11) 28 t).map (fun r => (r 0,origin)) =
      some (outcome (finish cap (j+2)),origin) := by
  step origin countAt28 []
  simpa using count_repeat_finish (t.set 42 (.nat 0)) origin cap fuel 0 0 j extra
    (by simp [Store.set]) (by simp [Store.set,copiesHeld]) (by simp [Store.set,jointsHeld])
    (by simp [Store.set,budget]) width

end RegexRel.OneReader.SizeRec
