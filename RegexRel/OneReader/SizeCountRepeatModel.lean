import RegexRel.OneReader.SizeCountRepeatPrefix
import RegexRel.OneReader.SizeCountRepeatChild
import RegexRel.OneReader.SizeCountTree
namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr Span)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem count_repeat_model : RepeatLayer := by
  intro s root cap depth recFuel path body lo hi span outside capFit timely read children
  have read' : sub (s root) path = some (repeatValue root path lo hi (encode root (path++[1]) body)) := by
    simpa [encode,repeatValue] using read
  let t := copiesAny s root cap depth path lo hi
  have slots (i : Nat) (hi : i ≤ 80) : root ≠ i := by omega
  have same : t root = s root := by cases hi <;> simp [t,copiesAny,classAny,frame3,Store.set,slots]
  have boxRef : t 26 = .ref root (path++[0,0]) := by cases hi <;> simp [t,copiesAny,classAny,frame3,Store.set]
  have depthHeld : t 3 = .nat depth := by cases hi <;> simp [t,copiesAny,classAny,frame3,Store.set]
  have capHeld : t 2 = .nat cap := by cases hi <;> simp [t,copiesAny,classAny,frame3,Store.set]
  have cHeld : t 29 = .nat (copies lo hi) := by cases hi <;> simp [t,copiesAny,classAny,frame3,Store.set]
  have jHeld : t 30 = .nat (joints lo hi) := by cases hi <;> simp [t,copiesAny,classAny,frame3,Store.set]
  have timely' : depth ≤ maxAstDepth := by simpa [maxAstDepth] using timely
  unfold invoke
  rw [repeat_any_class s root cap depth (recFuel+2) path lo hi _ outside read' timely,
    repeat_any_copies s root cap depth (recFuel+2) path lo hi _ outside read']
  change (run (world (recFuel+2)) countCode (repeatExtra hi)
    (if copies lo hi = 0 then 28 else 29) t).map _ = _
  rw [countStates.eq_def,if_pos timely']
  change (run (world (recFuel+2)) countCode (repeatExtra hi)
    (if copies lo hi = 0 then 28 else 29) t).map _ =
      some (outcome (if copies lo hi = 0 then finish cap (joints lo hi+2)
        else (countStates cap (depth+1) body >>= fun n => finish cap (n * copies lo hi+joints lo hi+2))),s)
  by_cases zero : copies lo hi = 0
  · rw [if_pos zero,if_pos zero]
    have bud : repeatExtra hi = (repeatExtra hi - 11)+11 := by cases hi <;> simp [repeatExtra]
    rw [bud]
    apply repeat_zero_any <;> simp [cHeld,zero,jHeld,capHeld,capFit]
  · rw [if_neg zero,if_neg zero]
    have bud : repeatExtra hi = (repeatExtra hi - 3)+3 := by cases hi <;> simp [repeatExtra]
    rw [bud,repeat_any_pointer t root depth (recFuel+2) path lo hi _ (repeatExtra hi-3) outside
      (by simpa [same] using read') boxRef depthHeld timely]
    let u := pointerTail t root depth path
    change (run (world (recFuel+2)) countCode (repeatExtra hi-3) 30 u).map _ = _
    have held : u root = s root := by simp [u,pointerTail,pointerDeref,pointerChecks,pointerCast,Store.set,slots,same]
    have bud2 : repeatExtra hi-3 = (repeatExtra hi-17)+14 := by cases hi <;> simp [repeatExtra]
    rw [bud2]
    apply repeat_child_any u s root cap depth (recFuel+1) (copies lo hi) (joints lo hi) _ path
      (countStates cap (depth+1) body) outside
    · simp [u,pointerTail,pointerDeref,Store.set]
    · simp [u,pointerTail,pointerDeref,Store.set]
    · simp [u,pointerTail,pointerDeref,pointerChecks,pointerCast,Store.set,capHeld]
    · simp [u,pointerTail,pointerDeref,pointerChecks,pointerCast,Store.set,cHeld]
    · simp [u,pointerTail,pointerDeref,pointerChecks,pointerCast,Store.set,jHeld]
    · exact capFit
    · intro v sameV
      exact children v (sameV.trans held)

/-- General arbitrary AST result and caller restoration, without unresolved
first-party result hypotheses. Fuel is a structural conservative bound. -/
theorem count_tree (e : Expr) (s : Store) (root cap depth fuel : Nat) (path : List Nat)
    (outside : 100 ≤ root) (capFit : cap < word) (enough : 2*sizeOf e+1 ≤ fuel)
    (read : sub (s root) path = some (encode root path e)) :
    invoke (world fuel) countCode 49 [.ref root path,.nat cap,.nat depth] s =
      some (outcome (countStates cap depth e),s) :=
  count_tree_with_repeat count_repeat_model e s root cap depth fuel path outside capFit enough read

theorem required_tree_checked (img : Array String) (e : Expr) (cap fuel : Nat)
    (admitted : check img = true) (width : cap < word) (enough : 2*sizeOf e+1 ≤ fuel) :
    execute img e cap (fuel+1) = some (outcome (required e cap)) := by
  rw [required_checked _ _ _ _ admitted width,count]
  have read : sub (initial e 100) [] = some (encode 100 [] e) := by simp [initial,Store.set,sub]
  rw [count_tree e (initial e) 100 cap 1 fuel [] (by decide) width enough read]
  have minCap : min cap RegexRel.MatchRelG3CliEndpoint.wordMax = cap := by
    unfold word at width
    simp [RegexRel.MatchRelG3CliEndpoint.wordMax]; omega
  simp [required,minCap]

end RegexRel.OneReader.SizeRec
