import RegexRel.OneReader.SizeSliceCore

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)
open EscapeLiteral (Within)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem slice_done {call : Dispatch} {values : List Val} {i total cap depth : Nat} {s : Store} {root : Nat} {path : List Nat}
    (outside : 100 ≤ root) (inv : sliceInv s root path values i total cap depth) (done : values.length ≤ i) :
    Within (sumWorld call) sumCode 4 2 s (fun t => t 0 = ok total) := by
  obtain ⟨own,it,tot,_,_⟩ := inv
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  let a := (s.set 9 (.ref 7 [])).set 8 (.node "None" [])
  let b := a.set 10 (.nat 0)
  let c := (b.set 30 (.nat total)).set 0 (ok total)
  have notLt : ¬ i < values.length := by omega
  have h2 : advance (sumWorld call) sumCode[2] s = some (3,a) := by
    simp [a,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,lib,readRef,sliceIter,Store.set,slots,it,own,notLt]
  have h3 : advance (sumWorld call) sumCode[3] a = some (6,b) := by
    simp [a,b,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,tagNumber,truth,Store.set]
  have h6 : advance (sumWorld call) sumCode[6] b = some (18,c) := by
    simp [a,b,c,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      Store.set,tot,ok]
  exact Within.back rfl (by decide) h2 (Within.back rfl (by decide) h3
    (Within.back rfl (by decide) h6 (Within.done rfl rfl rfl (by simp [c,Store.set]))))

theorem slice_prefix {call : Dispatch} {cost : SliceCost} {values : List Val}
    {i total cap depth : Nat} {s : Store} {v : Val} {root fuel : Nat} {path : List Nat}
    (outside : 100 ≤ root) (inv : sliceInv s root path values i total cap depth) (item : values[i]? = some v)
    (depthFit : depth+1 < word) (calls : SliceCalls call cost root path values cap depth)
    {P : Store → Prop}
    (rest : ∀ t, sliceInv t root path values (i+1) total cap depth → t 15 = .nat total →
      t 17 = outcome (cost i) → Within (sumWorld call) sumCode fuel 8 t P) :
    Within (sumWorld call) sumCode (fuel+4) 2 s P := by
  obtain ⟨own,it,tot,capHeld,dep⟩ := inv
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  let a := ((s.set 9 (.ref 7 [])).set 7 (sliceIter root path (i+1))).set 8
    (.node "Some" [.ref root (path++[i])])
  let b := a.set 10 (.nat 1)
  let c := ((b.set 11 (.ref root (path++[i]))).set 15 (.nat total)).set 19
    (.node "" [.nat (depth+1),.bool false])
  let d := c.set 18 (.nat (depth+1))
  let t := d.set 17 (outcome (cost i))
  have inRange : i < values.length := by
    apply List.getElem?_eq_some_iff.mp item |>.1
  have h2 : advance (sumWorld call) sumCode[2] s = some (3,a) := by
    simp [a,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,lib,readRef,sliceIter,Store.set,slots,it,own,inRange]
  have h3 : advance (sumWorld call) sumCode[3] a = some (5,b) := by
    simp [a,b,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,tagNumber,truth,Store.set]
  have depFit : depth < 18446744073709551616 := by unfold word at depthFit; omega
  have plusFit : depth + 1 < 18446744073709551616 := depthFit
  have small : depth < 18446744073709551615 := by omega
  have h5 : advance (sumWorld call) sumCode[5] b = some (7,c) := by
    simp [a,b,c,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      Store.set,tot,dep,wordBinary,truth,depFit,Nat.mod_eq_of_lt plusFit,Nat.not_le_of_gt plusFit,small,Nat.not_le_of_gt small]
  have ownerD : sub (d root) path = some (.node "slice" values) := by simp [d,c,b,a,Store.set,slots,own]
  have child := calls d i v ownerD item
  have h7 : advance (sumWorld call) sumCode[7] c = some (8,t) := by
    simp [a,b,c,d,t,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,End.next,
      sumWorld,lib,Store.set,capHeld,child]
  have inv' : sliceInv t root path values (i+1) total cap depth := by
    simp [t,d,c,b,a,sliceInv,Store.set,slots,own,it,tot,capHeld,dep]
  have total' : t 15 = .nat total := by simp [t,d,c,b,a,Store.set]
  have out : t 17 = outcome (cost i) := by simp [t,Store.set]
  exact Within.back rfl (by decide) h2 (Within.back rfl (by decide) h3
    (Within.back rfl (by decide) h5 (Within.back rfl (by decide) h7 (rest t inv' total' out))))

end RegexRel.OneReader.SizeRec
