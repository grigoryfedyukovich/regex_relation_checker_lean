import RegexRel.OneReader.SizeRecSpinePrefix
import RegexRel.OneReader.ValueEquality
namespace RegexRel.OneReader.SizeRec
open RustAstAdapter (Expr)
open SourceMatch.Size
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

local macro "stepBare" b:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (run_next $b (by decide) (by
        simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
          Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
          binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
          constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
          $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_))

def pointerCast (t : Store) (root : Nat) (path : List Nat) : Store :=
  let t := t.set 69 (.node "Box" [.boxPointer "ast::Expr" 8 root (path++[1])])
  (((((t.set 70 (.rawPointer 8 8 root (path++[1]))).set 71 (.erasedPointer 8)).set 72 (.nat 8)).set 73 (.nat 7)).set 74 (.nat 0)).set 75 (.bool true)

def pointerChecks (t : Store) : Store :=
  ((((t.set 76 (.erasedPointer 8)).set 77 (.nat 8)).set 78 (.bool false)).set 79 (.bool false)).set 80 (.bool true)

def pointerDeref (t : Store) (root depth : Nat) (path : List Nat) : Store :=
  (t.set 46 (.ref root (path++[1]))).set 48 (.node "" [.nat (depth+1),.bool false])

def pointerTail (t : Store) (root depth : Nat) (path : List Nat) : Store :=
  pointerDeref (pointerChecks (pointerCast t root path)) root depth path

private theorem mapped_exact' {v : Option Val} {r : Val}
    (h : v.map (fun t => ValueEquality.same t r) = some true) : v = some r := by
  cases v with
  | none => cases h
  | some v => have same := Option.some.inj h
              simpa using (ValueEquality.same_iff v r).mp same

@[simp] theorem box_align (fuel : Nat) :
    layoutAlignment (world fuel) "ast::Expr" = some 8 := by
  simp only [layoutAlignment,world_const]
  decide +kernel

@[simp] theorem box_mask : wordBinary "Sub" 64 8 1 = some (.nat 7) :=
  mapped_exact' (by decide +kernel)

@[simp] theorem box_and : binary "BitAnd" 8 7 = some (.nat 0) :=
  mapped_exact' (by decide +kernel)

theorem assign_head {w : World} {s : Store} {i : Nat} {rhs : Rhs} {v : Val}
    (h : rhs.eval w s = some v) (rest : List (Loc × Rhs)) :
    assignAll w s ((⟨i,[]⟩,rhs)::rest) = assignAll w (s.set i v) rest := by
  simp [assignAll,h,store,locate,put,List.foldlM_cons]

theorem cast_step (t : Store) (root fuel : Nat) (path : List Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (t root) path = some (repeatVal root path child))
    (boxRef : t 26 = .ref root (path++[0,0])) :
    run (world fuel) countCode 42 29 t =
      run (world fuel) countCode 41 47 (pointerCast t root path) := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  apply run_next countAt29 (by decide)
  simp only [advance]
  rw [assign_head (v := .node "Box" [.boxPointer "ast::Expr" 8 root (path++[1])])
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,boxRef,sub_append,read,repeatVal]) _]
  rw [assign_head (v := .rawPointer 8 8 root (path++[1]))
    (by simp [Rhs.eval,Arg.eval,load,locate,walk,sub,Store.set,Cast.eval,box_align,
      world_const,constant,slots,sub_append,read,repeatVal] <;> rfl) _]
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

theorem checks_step (t : Store) (root fuel : Nat) (path : List Nat)
    (raw : t 70 = .rawPointer 8 8 root (path++[1])) :
    run (world fuel) countCode 41 47 t =
      run (world fuel) countCode 40 48 (pointerChecks t) := by
  stepBare countAt47 [raw]
  rfl

theorem deref_step (t : Store) (root depth fuel : Nat) (path : List Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (t root) path = some (repeatVal root path child))
    (raw : t 70 = .rawPointer 8 8 root (path++[1]))
    (hd : t 3 = .nat depth) (timely : depth ≤ 388) :
    run (world fuel) countCode 40 48 t =
      run (world fuel) countCode 39 30 (pointerDeref t root depth path) := by
  have dw : depth < 18446744073709551616 := by omega
  have dw1 : depth+1 < 18446744073709551616 := by omega
  have nov : ¬18446744073709551615 ≤ depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  stepBare countAt48 [slots,read,repeatVal,sub_append,optionWord,raw,hd,layoutAlignment,dw,dw1,nov,Nat.mod_eq_of_lt dw1]
  rfl

theorem repeat_pointer (t : Store) (root depth fuel : Nat) (path : List Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (t root) path = some (repeatVal root path child))
    (boxRef : t 26 = .ref root (path++[0,0])) (hd : t 3 = .nat depth)
    (timely : depth ≤ 388) :
    run (world fuel) countCode 42 29 t =
      run (world fuel) countCode 39 30 (pointerTail t root depth path) := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  rw [cast_step t root fuel path child outside read boxRef]
  rw [checks_step _ root fuel path (by simp [pointerCast,Store.set])]
  rw [deref_step _ root depth fuel path child outside
    (by simpa [pointerCast,pointerChecks,Store.set,slots] using read)
    (by simp [pointerChecks,pointerCast,Store.set])
    (by simp [pointerChecks,pointerCast,Store.set,hd]) timely]
  all_goals rfl
end RegexRel.OneReader.SizeRec
