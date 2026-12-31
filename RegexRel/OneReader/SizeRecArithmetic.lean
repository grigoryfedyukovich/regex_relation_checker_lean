import RegexRel.OneReader.SizeRecProof

namespace RegexRel.OneReader.SizeRec

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

@[simp] theorem checked_add_world (fuel a b : Nat) (s : Store) :
    (world fuel).call "core::num::<impl usize>::checked_add" [.nat a,.nat b] s =
      some (checkedWord (a+b),s) := by cases fuel <;> rfl

theorem pair_exact (s : Store) (fuel n : Nat) (closure : Val) :
    invoke (world fuel) addPairCode 2 [closure,.nat n] s = some (checkedWord (n+2),s) := by
  simp only [invoke,frame2]
  rw [run.eq_2,addPairAt0]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,run.eq_2]

theorem joints_exact (s : Store) (fuel n j root : Nat) (tag : String)
    (r1 : root ≠ 1) (r2 : root ≠ 2) (r4 : root ≠ 4) (read : s root = .nat j) :
    invoke (world fuel) addJointsCode 2 [.node tag [.ref root []],.nat n] s =
      some (checkedWord (n+j),s) := by
  simp only [invoke,frame2]
  rw [run.eq_2,addJointsAt0]
  simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,
    run.eq_2,r1,r2,r4,read]

end RegexRel.OneReader.SizeRec
