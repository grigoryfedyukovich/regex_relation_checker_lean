import RegexRel.OneReader.SizeSumSteps

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size (Refusal)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem sum_branch_error {call : Dispatch} {s : Store} {e : Refusal}
    (held : s 17 = err e) :
    Returns (sumWorld call) sumCode 8 s (fun t => t 0 = err e) := by
  let a := s.set 16 (.node "Break" [err e])
  let b := a.set 20 (.nat 1)
  let c := (b.set 21 (err e)).set 0 (err e)
  have h8 : advance (sumWorld call) sumCode[8] s = some (9,a) := by
    cases e <;> simp [a,advance,sumCode,assignAll,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,lib,branch,withStore,Store.set,held,err]
  have h9 : advance (sumWorld call) sumCode[9] a = some (11,b) := by
    simp [a,b,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,tagNumber,truth,Store.set]
  have h11 : advance (sumWorld call) sumCode[11] b = some (18,c) := by
    cases e <;> simp [a,b,c,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,sumWorld,lib,residual,withStore,Store.set,err]
  exact Returns.back rfl (by decide) h8 (Returns.back rfl (by decide) h9
    (Returns.back rfl (by decide) h11 (Returns.done rfl rfl rfl (by simp [c,Store.set]))))

def addResult (total n : Nat) : Val :=
  if total+n < word then ok (total+n) else err .stateLimit

theorem sum_branch_value {call : Dispatch} {s : Store} {values : List Val}
    {i total cap depth n : Nat} {P : Store → Prop}
    (inv : sumInv s values i total cap depth) (held : s 17 = ok n) (saved : s 15 = .nat total)
    (capFit : cap < word)
    (cont : ∀ t, sumInv t values i (total+n) cap depth → total+n ≤ cap →
      Returns (sumWorld call) sumCode 2 t P)
    (denied : cap < total+n → ∀ t, t 0 = err .stateLimit → P t) :
    Returns (sumWorld call) sumCode 8 s P := by
  obtain ⟨own,it,tot,capHeld,dep⟩ := inv
  change s 100 = .node "slice" values at own
  let a := s.set 16 (.node "Continue" [.nat n])
  let b := a.set 20 (.nat 0)
  let c := (b.set 22 (.nat n)).set 14 (checkedWord (total+n))
  let d := (c.set 23 (.node "StateLimit" [])).set 13 (addResult total n)
  have h8 : advance (sumWorld call) sumCode[8] s = some (9,a) := by
    simp [a,advance,sumCode,assignAll,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,lib,branch,withStore,Store.set,held,ok]
  have h9 : advance (sumWorld call) sumCode[9] a = some (10,b) := by
    simp [a,b,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
      sumWorld,tagNumber,truth,Store.set]
  have h10 : advance (sumWorld call) sumCode[10] b = some (12,c) := by
    simp [a,b,c,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,sumWorld,lib,Store.set,saved]
  have h12 : advance (sumWorld call) sumCode[12] c = some (13,d) := by
    by_cases fit : total+n < word <;>
    simp [a,b,c,d,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
      End.next,sumWorld,lib,Store.set,checkedWord,optionWord,errOr,withStore,addResult,fit,ok,err]
  refine Returns.back rfl (by decide) h8 (Returns.back rfl (by decide) h9
    (Returns.back rfl (by decide) h10 (Returns.back rfl (by decide) h12 ?_)))
  by_cases fit : total+n < word
  · let e := d.set 12 (.node "Continue" [.nat (total+n)])
    let f := e.set 24 (.nat 0)
    let g := ((((f.set 26 (.nat (total+n))).set 5 (.nat (total+n))).set 28 (.nat (total+n))).set 27
      (.bool (decide (cap < total+n))))
    have h13 : advance (sumWorld call) sumCode[13] d = some (14,e) := by
      simp [d,e,advance,sumCode,assignAll,Arg.eval,load,store,locate,sub,put,End.next,
        sumWorld,lib,branch,withStore,Store.set,addResult,fit,ok]
    have h14 : advance (sumWorld call) sumCode[14] e = some (15,f) := by
      simp [d,e,f,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
        sumWorld,tagNumber,truth,Store.set]
    refine Returns.back rfl (by decide) h13 (Returns.back rfl (by decide) h14 ?_)
    by_cases within : total+n ≤ cap
    · have h15 : advance (sumWorld call) sumCode[15] f = some (2,g) := by
        simp [a,b,c,d,e,f,g,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,
          sub,put,End.next,binaryValue,binary,truth,Store.set,capHeld,Nat.not_lt.mpr within]
      have keep : sumInv g values i (total+n) cap depth := by
        simp [a,b,c,d,e,f,g,sumInv,sumOwner,Store.set,own,it,capHeld,dep]
      exact Returns.back rfl (by decide) h15 (cont g keep within)
    · have gt : cap < total+n := by omega
      have h15 : advance (sumWorld call) sumCode[15] f = some (17,g) := by
        simp [a,b,c,d,e,f,g,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,
          sub,put,End.next,binaryValue,binary,truth,Store.set,capHeld,gt]
      let h := (g.set 29 (.node "StateLimit" [])).set 0 (err .stateLimit)
      have h17 : advance (sumWorld call) sumCode[17] g = some (18,h) := by
        simp [h,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,Store.set,err]
      exact Returns.back rfl (by decide) h15 (Returns.back rfl (by decide) h17
        (Returns.done rfl rfl rfl (denied gt h (by simp [h,Store.set]))))
  · let e := d.set 12 (.node "Break" [err .stateLimit])
    let f := e.set 24 (.nat 1)
    let g := (f.set 25 (err .stateLimit)).set 0 (err .stateLimit)
    have h13 : advance (sumWorld call) sumCode[13] d = some (14,e) := by
      simp [d,e,advance,sumCode,assignAll,Arg.eval,load,store,locate,sub,put,End.next,
        sumWorld,lib,branch,withStore,Store.set,addResult,fit,err]
    have h14 : advance (sumWorld call) sumCode[14] e = some (16,f) := by
      simp [d,e,f,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,End.next,
        sumWorld,tagNumber,truth,Store.set]
    have h16 : advance (sumWorld call) sumCode[16] f = some (18,g) := by
      simp [d,e,f,g,advance,sumCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
        End.next,sumWorld,lib,residual,withStore,Store.set,err]
    exact Returns.back rfl (by decide) h13 (Returns.back rfl (by decide) h14
      (Returns.back rfl (by decide) h16 (Returns.done rfl rfl rfl (denied (by omega) g (by simp [g,Store.set])))))

end RegexRel.OneReader.SizeRec
