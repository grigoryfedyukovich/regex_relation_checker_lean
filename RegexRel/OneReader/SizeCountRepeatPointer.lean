import RegexRel.OneReader.SizeRecSpinePointer
namespace RegexRel.OneReader.SizeRec
open RustAstAdapter (Expr)
open SourceMatch.Size
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def repeatValue (root : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) (child : Val) : Val :=
  .node "Expr" [.node "Repeat" [.node "Box" [.boxPointer "ast::Expr" 8 root (path++[1])], .nat lo,optionWord hi],child]

local macro "stepBare" b:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (run_next $b (by decide) (by
        simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
          Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
          binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
          constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
          $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_))

theorem cast_any_step (t : Store) (root fuel : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) (child : Val) (extra : Nat)
    (outside : 100 ≤ root) (read : sub (t root) path = some (repeatValue root path lo hi child))
    (boxRef : t 26 = .ref root (path++[0,0])) :
    run (world fuel) countCode (extra+3) 29 t =
      run (world fuel) countCode (extra+2) 47 (pointerCast t root path) := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  apply run_next countAt29 (by decide)
  simp only [advance]
  rw [assign_head (v := .node "Box" [.boxPointer "ast::Expr" 8 root (path++[1])])
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,boxRef,sub_append,read,repeatValue]) _]
  rw [assign_head (v := .rawPointer 8 8 root (path++[1]))
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,Store.set,Cast.eval,box_align,
      world_const,constant,slots,sub_append,read,repeatValue] <;> rfl) _]
  rw [assign_head (v := .erasedPointer 8)
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,Store.set,Cast.eval]) _]
  rw [assign_head (v := .nat 8)
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,Store.set,Cast.eval]) _]
  rw [assign_head (v := .nat 7)
    (by simp [Rhs.eval,Arg.eval,box_align,box_mask] <;> rfl) _]
  rw [assign_head (v := .nat 0)
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,Store.set,binaryValue,box_and] <;> rfl) _]
  rw [assign_head (v := .bool true)
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,Store.set,binaryValue,binary]) _]
  simp [assignAll,End.next,Arg.eval,load,locate,walk,sub,Store.set,truth,pointerCast]

theorem checks_any_step (t : Store) (root fuel : Nat) (path : List Nat) (extra : Nat)
    (raw : t 70 = .rawPointer 8 8 root (path++[1])) :
    run (world fuel) countCode (extra+2) 47 t =
      run (world fuel) countCode (extra+1) 48 (pointerChecks t) := by
  stepBare countAt47 [raw]
  rfl

theorem deref_any_step (t : Store) (root depth fuel : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) (child : Val) (extra : Nat)
    (outside : 100 ≤ root) (read : sub (t root) path = some (repeatValue root path lo hi child))
    (raw : t 70 = .rawPointer 8 8 root (path++[1]))
    (hd : t 3 = .nat depth) (timely : depth ≤ 388) :
    run (world fuel) countCode (extra+1) 48 t =
      run (world fuel) countCode extra 30 (pointerDeref t root depth path) := by
  have dw : depth < 18446744073709551616 := by omega
  have dw1 : depth+1 < 18446744073709551616 := by omega
  have nov : ¬18446744073709551615 ≤ depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  stepBare countAt48 [slots,read,repeatValue,sub_append,optionWord,raw,hd,layoutAlignment,dw,dw1,nov,Nat.mod_eq_of_lt dw1]
  rfl

theorem repeat_any_pointer (t : Store) (root depth fuel : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) (child : Val) (extra : Nat)
    (outside : 100 ≤ root) (read : sub (t root) path = some (repeatValue root path lo hi child))
    (boxRef : t 26 = .ref root (path++[0,0])) (hd : t 3 = .nat depth)
    (timely : depth ≤ 388) :
    run (world fuel) countCode (extra+3) 29 t =
      run (world fuel) countCode extra 30 (pointerTail t root depth path) := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  rw [cast_any_step t root fuel path lo hi child extra outside read boxRef]
  rw [checks_any_step _ root fuel path extra (by simp [pointerCast,Store.set])]
  rw [deref_any_step _ root depth fuel path lo hi child extra outside
    (by simpa [pointerCast,pointerChecks,Store.set,slots] using read)
    (by simp [pointerChecks,pointerCast,Store.set])
    (by simp [pointerChecks,pointerCast,Store.set,hd]) timely]
  all_goals rfl
end RegexRel.OneReader.SizeRec
