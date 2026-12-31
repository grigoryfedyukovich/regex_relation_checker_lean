import RegexRel.OneReader.SizeCountRepeatPointer
namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

local macro "stepBare" b:ident "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Eq.trans (run_next $b (by decide) (by
        simp [advance,assignAll,List.foldlM_cons,List.foldlM_nil,Option.bind_some,
          Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,End.next,truth,
          binaryValue,compareUnsigned,compareInt,binary,unaryValue,wordBinary,Cast.eval,
          constant,tagNumber,depthLimit,maxAstDepth,word,ok,err,world_tag,world_const,
          $h,*] <;> first | exact ⟨rfl,rfl⟩ | rfl)) ?_))

def classAny (s : Store) (root cap depth : Nat) (path : List Nat) (hi : Option Nat) : Store :=
  let a := frame s [.ref root path,.nat cap,.nat depth]
  let b := ((a.set 4 (.bool false)).set 7 (.ref root (path++[0]))).set 8 (.nat 5)
  (((b.set 26 (.ref root (path++[0,0]))).set 27 (.ref root (path++[0,1]))).set 28 (.ref root (path++[0,2]))).set 32
    (.nat (if hi.isSome then 1 else 0))

def repeatExtra (hi : Option Nat) : Nat := if hi.isSome then 42 else 43

def copiesAny (s : Store) (root cap depth : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) : Store :=
  let t := classAny s root cap depth path hi
  let t := match hi with
    | none => (t.set 41 (.nat lo)).set 40 (.nat (max lo 1))
    | some h =>
      let t := (((t.set 33 (.ref root (path++[0,2,0]))).set 35 (.nat lo)).set 36 (.nat h)).set 34 (.nat (max lo h))
      ((t.set 38 (.nat h)).set 39 (.nat lo)).set 37 (.nat (h-lo))
  let t := t.set 31 (.node "" [.nat (copies lo hi),.nat (joints lo hi)])
  ((t.set 29 (.nat (copies lo hi))).set 30 (.nat (joints lo hi))).set 43 (.bool (copies lo hi == 0))

theorem repeat_any_class (s : Store) (root cap depth fuel : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (s root) path = some (repeatValue root path lo hi child))
    (timely : depth ≤ 388) :
    run (world fuel) countCode 49 0 (frame s [.ref root path,.nat cap,.nat depth]) =
      run (world fuel) countCode 46 (if hi.isSome then 23 else 22) (classAny s root cap depth path hi) := by
  have h : ¬388 < depth := by omega
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  cases hi with
  | none =>
    simp only [frame3,Option.isSome_none,Bool.false_eq_true,ite_false]
    stepBare countAt0 [h,slots,read,repeatValue,sub_append,optionWord]
    stepBare countAt2 [h,slots,read,repeatValue,sub_append,optionWord]
    stepBare countAt4 [h,slots,read,repeatValue,sub_append,optionWord]
    rfl
  | some n =>
    simp only [frame3,Option.isSome_some,ite_true]
    stepBare countAt0 [h,slots,read,repeatValue,sub_append,optionWord]
    stepBare countAt2 [h,slots,read,repeatValue,sub_append,optionWord]
    stepBare countAt4 [h,slots,read,repeatValue,sub_append,optionWord]
    rfl

theorem repeat_any_copies (s : Store) (root cap depth fuel : Nat) (path : List Nat) (lo : Nat) (hi : Option Nat) (child : Val)
    (outside : 100 ≤ root) (read : sub (s root) path = some (repeatValue root path lo hi child)) :
    run (world fuel) countCode 46 (if hi.isSome then 23 else 22) (classAny s root cap depth path hi) =
      run (world fuel) countCode (repeatExtra hi) (if copies lo hi = 0 then 28 else 29) (copiesAny s root cap depth path lo hi) := by
  have slots (j : Nat) (hj : j ≤ 80) : root ≠ j := by omega
  cases hi with
  | none =>
    have positive : ¬ max lo 1 = 0 := by omega
    have posb : (max lo 1 == 0) = false := beq_eq_false_iff_ne.mpr positive
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,repeatExtra,copies,positive]
    stepBare countAt22 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3]
    stepBare countAt26 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3]
    stepBare countAt27 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3,positive,posb,copies,joints]
    simp [copiesAny,copies,joints,classAny,posb]
  | some h =>
    simp only [Option.isSome_some,ite_true,repeatExtra,copies]
    stepBare countAt23 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3]
    stepBare countAt24 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3]
    stepBare countAt25 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3]
    by_cases zero : max lo h = 0
    · stepBare countAt27 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3,zero,copies,joints]
      simp [copiesAny,copies,joints,classAny,zero]
    · have zb : (max lo h == 0) = false := beq_eq_false_iff_ne.mpr zero
      stepBare countAt27 [slots,read,repeatValue,sub_append,optionWord,classAny,frame3,zero,zb,copies,joints]
      simp [copiesAny,copies,joints,classAny,zero,zb]

end RegexRel.OneReader.SizeRec
