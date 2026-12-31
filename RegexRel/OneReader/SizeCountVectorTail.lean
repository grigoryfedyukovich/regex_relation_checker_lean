import RegexRel.OneReader.SizeCountLeafExact
import RegexRel.OneReader.SizeRecSpineFinish

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

local macro "vecStep" origin:ident atPc:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (congrArg (Option.map (fun result => (result 0,$origin)))
    (run_next $atPc (by decide) (by
      simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
        Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
        binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
        constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
        $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl))) ?_))

theorem count_after_alt (s origin : Store) (cap fuel extra : Nat) (res : Except Refusal Nat)
    (budget : s 2 = .nat cap) (held : s 20 = outcome res) :
    (run (world fuel) countCode (extra+6) 18 s).map (fun t => (t 0,origin)) =
      some (outcome (res >>= finish cap),origin) := by
  cases res with
  | ok n =>
    change s 20 = ok n at held
    vecStep origin countAt18 [held,branch,withStore]
    vecStep origin countAt19 [held]
    vecStep origin countAt20 [held]
    apply count_finish <;> simp [Store.set,budget,outcome,Except.bind,bind]
  | error e =>
    cases e <;>
      (simp only [outcome] at held
       vecStep origin countAt18 [held,branch,withStore]
       vecStep origin countAt19 [held]
       vecStep origin countAt21 [held,residual,withStore]
       rw [run.eq_2,countAt46]
       simp [assignAll,Store.set,outcome,Except.bind,bind,err])

theorem count_after_concat (s origin : Store) (cap fuel extra : Nat) (res : Except Refusal Nat)
    (budget : s 2 = .nat cap) (held : s 13 = outcome res) :
    (run (world fuel) countCode (extra+6) 11 s).map (fun t => (t 0,origin)) =
      some (outcome (res >>= finish cap),origin) := by
  cases res with
  | ok n =>
    change s 13 = ok n at held
    vecStep origin countAt11 [held,branch,withStore]
    vecStep origin countAt12 [held]
    vecStep origin countAt14 [held]
    apply count_finish <;> simp [Store.set,budget,outcome,Except.bind,bind]
  | error e =>
    cases e <;>
      (simp only [outcome] at held
       vecStep origin countAt11 [held,branch,withStore]
       vecStep origin countAt12 [held]
       vecStep origin countAt15 [held,residual,withStore]
       rw [run.eq_2,countAt46]
       simp [assignAll,Store.set,outcome,Except.bind,bind,err])
end RegexRel.OneReader.SizeRec
