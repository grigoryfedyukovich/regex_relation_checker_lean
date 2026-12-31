import RegexRel.OneReader.SizeRecProof
namespace RegexRel.OneReader.SizeRec
open RustAstAdapter (Expr)
open SourceMatch.Size
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem run_next {w g n pc s next t} {c : Code} (at_ : g[pc]? = some c) (live : c.last ≠ .ret)
    (moved : advance w c s = some (next,t)) :
    run w g (n+1) pc s = run w g n next t := by
  simp only [advance,Option.bind_eq_some_iff] at moved
  obtain ⟨m,body,moved⟩ := moved
  simp [run.eq_2,at_,live,body,moved]

local macro "step" ss:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (congrArg (Option.map (fun result => (result 0,$ss)))
      (run_next rfl (by decide) (by
        simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
          Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
          binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
          constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
          $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl))) ?_))
theorem leaf (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (outside : 100 ≤ root) (read : sub (s root) path = some (.node "Expr" [.node "Empty" []]))
    (timely : depth ≤ 388) (funded : 2 ≤ cap) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (ok 2,s) := by
  have h : ¬388 < depth := by omega
  have q : ¬cap < 2 := by omega
  have r0 : root ≠ 0 := by omega
  have r1 : root ≠ 1 := by omega
  have r2 : root ≠ 2 := by omega
  have r3 : root ≠ 3 := by omega
  have r4 : root ≠ 4 := by omega
  have r7 : root ≠ 7 := by omega
  simp only [invoke,frame3]
  step s [h]
  step s [r1,r2,r3,r4,r7,read,sub_snoc]
  step s [h]
  step s [q]
  step s [q]
  rw [run.eq_2,countAt46]
  simp [assignAll,Store.set,ok]
end RegexRel.OneReader.SizeRec
