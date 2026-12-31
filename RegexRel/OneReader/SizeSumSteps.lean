import RegexRel.OneReader.SizeSumWorld

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem sum_done {call : Dispatch} {values : List Val} {i total cap depth : Nat} {s : Store}
    (inv : sumInv s values i total cap depth) (done : values.length ≤ i) :
    Returns (sumWorld call) sumCode 2 s (fun t => t 0 = ok total) := by
  obtain ⟨own,it,tot,_,_⟩ := inv
  change s 100 = .node "slice" values at own
  let a := (s.set 9 (.ref 7 [])).set 8 (.node "None" [])
  let b := a.set 10 (.nat 0)
  let c := (b.set 30 (.nat total)).set 0 (ok total)
  have notLt : ¬ i < values.length := by omega
  have h2 : advance (sumWorld call) sumCode[2] s = some (3,a) := by
    simp [a,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,lib,readRef,sumIter,sumOwner,Store.set,it,own,notLt]
  have h3 : advance (sumWorld call) sumCode[3] a = some (6,b) := by
    simp [a,b,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,tagNumber,truth,Store.set]
  have h6 : advance (sumWorld call) sumCode[6] b = some (18,c) := by
    simp [a,b,c,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      Store.set,tot,ok]
  exact Returns.back rfl (by decide) h2 (Returns.back rfl (by decide) h3
    (Returns.back rfl (by decide) h6 (Returns.done rfl rfl rfl (by simp [c,Store.set]))))

theorem sum_prefix {call : Dispatch} {cost : ChildCost} {values : List Val}
    {i total cap depth : Nat} {s : Store} {v : Val}
    (inv : sumInv s values i total cap depth) (item : values[i]? = some v)
    (depthFit : depth+1 < word) (calls : SumCalls call cost values cap depth)
    {P : Store → Prop}
    (rest : ∀ t, sumInv t values (i+1) total cap depth → t 15 = .nat total →
      t 17 = outcome (cost v) → Returns (sumWorld call) sumCode 8 t P) :
    Returns (sumWorld call) sumCode 2 s P := by
  obtain ⟨own,it,tot,capHeld,dep⟩ := inv
  change s 100 = .node "slice" values at own
  let a := ((s.set 9 (.ref 7 [])).set 7 (sumIter (i+1))).set 8
    (.node "Some" [.ref sumOwner [i]])
  let b := a.set 10 (.nat 1)
  let c := ((b.set 11 (.ref sumOwner [i])).set 15 (.nat total)).set 19
    (.node "" [.nat (depth+1),.bool false])
  let d := c.set 18 (.nat (depth+1))
  let t := d.set 17 (outcome (cost v))
  have inRange : i < values.length := by
    apply List.getElem?_eq_some_iff.mp item |>.1
  have h2 : advance (sumWorld call) sumCode[2] s = some (3,a) := by
    simp [a,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,lib,readRef,sumIter,sumOwner,Store.set,it,own,inRange]
  have h3 : advance (sumWorld call) sumCode[3] a = some (5,b) := by
    simp [a,b,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,tagNumber,truth,Store.set]
  have depFit : depth < 18446744073709551616 := by unfold word at depthFit; omega
  have plusFit : depth + 1 < 18446744073709551616 := depthFit
  have small : depth < 18446744073709551615 := by omega
  have h5 : advance (sumWorld call) sumCode[5] b = some (7,c) := by
    simp [a,b,c,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      Store.set,tot,dep,wordBinary,truth,depFit,Nat.mod_eq_of_lt plusFit,Nat.not_le_of_gt plusFit,small,Nat.not_le_of_gt small]
  have ownerD : d sumOwner = .node "slice" values := by simp [d,c,b,a,sumOwner,Store.set,own]
  have child := calls d i v ownerD item
  have h7 : advance (sumWorld call) sumCode[7] c = some (8,t) := by
    simp [a,b,c,d,t,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      sumWorld,lib,Store.set,capHeld,child]
  have inv' : sumInv t values (i+1) total cap depth := by
    simp [t,d,c,b,a,sumInv,sumOwner,Store.set,own,it,tot,capHeld,dep]
  have total' : t 15 = .nat total := by simp [t,d,c,b,a,Store.set]
  have out : t 17 = outcome (cost v) := by simp [t,Store.set]
  exact Returns.back rfl (by decide) h2 (Returns.back rfl (by decide) h3
    (Returns.back rfl (by decide) h5 (Returns.back rfl (by decide) h7 (rest t inv' total' out))))

end RegexRel.OneReader.SizeRec
