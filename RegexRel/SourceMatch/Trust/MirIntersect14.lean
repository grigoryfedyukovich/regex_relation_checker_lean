module

public import RegexRel.SourceMatch.Trust.MirUnion14
public import RegexRel.RustCharsetIntersection

/-! Typed two-index intersection. The actual max(start) and min(end)
words feed Interval::new only on its ordered branch. The output vector
is extended via the actual returned interval. The smaller end advances
the corresponding index, with right advancement on equality. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirIntersect14

open MirNormalization14 (WordInterval Vector project upper)
open MirInterval14 (U32)
open MirVectorLoans14
open MirUnion14 (index_of_suffix inside_of_suffix advance_suffix)

def lower (a b : U32) : U32 := if a.val ≤ b.val then a else b

theorem lower_value (a b : U32) : (lower a b).val = min a.val b.val := by
  unfold lower
  by_cases le : a.val ≤ b.val
  · simp [le,min_eq_left le]
  · simp [le,min_eq_right (Nat.le_of_not_ge le)]

def common (a b : WordInterval) : WordInterval := ⟨upper a.lo b.lo,lower a.hi b.hi⟩

theorem common_project (a b : WordInterval) :
    project (common a b) = RustCharsetIntersection.common (project a) (project b) := by
  simp [project,common,RustCharsetIntersection.common,MirNormalization14.upper_value,lower_value]

def allowed (a b : WordInterval) : Prop := (common a b).lo.val ≤ (common a b).hi.val
instance (a b : WordInterval) : Decidable (allowed a b) := inferInstanceAs (Decidable (_ ≤ _))

/-- bb11 receives both actual max/min fields of the common interval.
The child return, not a caller-supplied interval, is appended. -/
def appendCommon (out : Vector) (a b : WordInterval) : Option Vector := do
  let i := common a b
  if i.lo.val ≤ i.hi.val then
    let .interval lo hi ← MirInterval14.result (MirInterval14.entry i.lo i.hi) | none
    append out ⟨lo,hi⟩
  else some out

def nextAcc (a b : WordInterval) (acc : List WordInterval) : List WordInterval :=
  if allowed a b then common a b :: acc else acc

theorem append_exact_common (out : Vector) (a b : WordInterval) (acc : List WordInterval)
    (free : out.loans = []) (contents : out.contents = some acc) :
    ∃ next, appendCommon out a b = some next ∧ next.contents = some (nextAcc a b acc) ∧
      next.loans = [] ∧ next.owner = out.owner := by
  by_cases h : allowed a b
  · refine ⟨appended out acc (common a b),?_,?_,free,rfl⟩
    · unfold appendCommon
      change (if (common a b).lo.val ≤ (common a b).hi.val then _ else some out) = _
      have ordered : (common a b).lo.val ≤ (common a b).hi.val := h
      rw [if_pos ordered,MirInterval14.return_exact,if_pos ordered]
      change append out ⟨(common a b).lo,(common a b).hi⟩ = some (appended out acc (common a b))
      exact append_exact out acc (common a b) free contents
    · simp [nextAcc,h,appended]
  · refine ⟨out,?_,?_,free,rfl⟩
    · simp [appendCommon,show ¬ (common a b).lo.val ≤ (common a b).hi.val from h]
    · simp [nextAcc,h,contents]

theorem emitted_append (a b : WordInterval) (acc : List WordInterval) (later : List Interval) :
    (nextAcc a b acc).reverse.map project ++ later =
      acc.reverse.map project ++ RustCharsetIntersection.emit (project a) (project b) later := by
  have test : allowed a b ↔
      (RustCharsetIntersection.common (project a) (project b)).lo ≤
      (RustCharsetIntersection.common (project a) (project b)).hi := by
    rw [← common_project]
    rfl
  by_cases h : allowed a b
  · simp [nextAcc,h,RustCharsetIntersection.emit,test.mp h,common_project,List.append_assoc]
  · simp [nextAcc,h,RustCharsetIntersection.emit,show ¬ _ from fun q => h (test.mpr q)]

structure Receipt where
  output : Vector
  value : List WordInterval

def loop (xs ys : List WordInterval) : Nat → Nat → Nat → Vector → Option Receipt
  | 0,_,_,_ => none
  | fuel+1,i,j,out => do
    if i < xs.length ∧ j < ys.length then
      let a ← xs[i]?
      let b ← ys[j]?
      let next ← appendCommon out a b
      if a.hi.val < b.hi.val then
        if i+1 < 2^64 then loop xs ys fuel (i+1) j next else none
      else
        if j+1 < 2^64 then loop xs ys fuel i (j+1) next else none
    else
      let (dead,rev) ← moveOut out
      return ⟨dead,rev.reverse⟩

theorem loop_exact (xs ys : List WordInterval) (left right : List WordInterval)
    (i j : Nat) (out : Vector) (acc : List WordInterval)
    (hl : xs.drop i = left) (hr : ys.drop j = right)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64)
    (free : out.loans = []) (contents : out.contents = some acc) :
    ∃ receipt, loop xs ys (left.length+right.length+1) i j out = some receipt ∧
      receipt.output.contents = none ∧ receipt.output.owner = out.owner ∧
      receipt.value.map project = acc.reverse.map project ++
        RustCharsetIntersection.intersect (left.map project) (right.map project) := by
  cases hL : left with
  | nil =>
    rw [hL] at hl
    have h := List.drop_eq_nil_iff.mp hl
    refine ⟨⟨moved out,acc.reverse⟩,?_,rfl,rfl,?_⟩
    · simp [loop,Nat.not_lt_of_ge h,move_exact out acc free contents]
    · simp [RustCharsetIntersection.intersect]
  | cons a as =>
    rw [hL] at hl
    cases hR : right with
    | nil =>
      rw [hR] at hr
      have h := List.drop_eq_nil_iff.mp hr
      refine ⟨⟨moved out,acc.reverse⟩,?_,rfl,rfl,?_⟩
      · simp [loop,Nat.not_lt_of_ge h,move_exact out acc free contents]
      · simp [RustCharsetIntersection.intersect]
    | cons b bs =>
      rw [hR] at hr
      have il := inside_of_suffix xs i a as hl
      have jr := inside_of_suffix ys j b bs hr
      have ha : xs[i] = a := Option.some.inj ((List.getElem?_eq_getElem il).symm.trans (index_of_suffix xs i a as hl))
      have hb : ys[j] = b := Option.some.inj ((List.getElem?_eq_getElem jr).symm.trans (index_of_suffix ys j b bs hr))
      have ilFit : i+1 < 18446744073709551616 := by omega
      have jrFit : j+1 < 18446744073709551616 := by omega
      obtain ⟨next,pushed,ncontent,nfree,nowner⟩ := append_exact_common out a b acc free contents
      by_cases goesLeft : a.hi.val < b.hi.val
      · obtain ⟨receipt,ran,dead,owner,value⟩ := loop_exact xs ys as (b::bs) (i+1) j next (nextAcc a b acc)
          (advance_suffix xs i a as hl) hr widthL widthR nfree ncontent
        refine ⟨receipt,?_,dead,owner.trans nowner,?_⟩
        · rw [show (a::as).length+(b::bs).length+1 = (as.length+(b::bs).length+1)+1 from by simp; omega,loop]
          simp only [if_pos (And.intro il jr),List.getElem?_eq_getElem il,List.getElem?_eq_getElem jr,ha,hb,Option.bind_some, bind, Option.bind,pushed,if_pos goesLeft,if_pos (show i+1 < 2^64 by exact ilFit)]
          exact ran
        · rw [value,emitted_append]
          simp [RustCharsetIntersection.intersect,project,goesLeft]
      · obtain ⟨receipt,ran,dead,owner,value⟩ := loop_exact xs ys (a::as) bs i (j+1) next (nextAcc a b acc)
          hl (advance_suffix ys j b bs hr) widthL widthR nfree ncontent
        refine ⟨receipt,?_,dead,owner.trans nowner,?_⟩
        · rw [show (a::as).length+(b::bs).length+1 = ((a::as).length+bs.length+1)+1 from by simp; omega,loop]
          simp only [if_pos (And.intro il jr),List.getElem?_eq_getElem il,List.getElem?_eq_getElem jr,ha,hb,Option.bind_some, bind, Option.bind,pushed,if_neg goesLeft,if_pos (show j+1 < 2^64 by exact jrFit)]
          exact ran
        · rw [value,emitted_append]
          simp [RustCharsetIntersection.intersect,project,goesLeft]
termination_by left.length+right.length
decreasing_by all_goals simp_wf; all_goals simp_all only [List.length_cons,List.length_nil] <;> omega

def body (left right : Vector) (l r : MirBorrow14.Ref) : Option Receipt := do
  let xs ← MirBorrow14.read left l
  let ys ← MirBorrow14.read right r
  if xs.length < 2^64 ∧ ys.length < 2^64 then
    loop xs ys (xs.length+ys.length+1) 0 0 (MirBorrow14.fresh (max left.owner right.owner+1) [])
  else none

theorem body_exact (left right : Vector) (l r : MirBorrow14.Ref) (xs ys : List WordInterval)
    (hl : MirBorrow14.read left l = some xs) (hr : MirBorrow14.read right r = some ys)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64) :
    ∃ receipt, body left right l r = some receipt ∧ receipt.output.contents = none ∧
      receipt.value.map project = RustCharsetIntersection.intersect (xs.map project) (ys.map project) := by
  let out := MirBorrow14.fresh (max left.owner right.owner+1) ([] : List WordInterval)
  obtain ⟨receipt,ran,dead,_,output⟩ := loop_exact xs ys xs ys 0 0 out [] rfl rfl widthL widthR rfl rfl
  refine ⟨receipt,?_,dead,by simpa using output⟩
  unfold body
  rw [hl]
  change (MirBorrow14.read right r).bind _ = _
  rw [hr]
  change (if xs.length < 2^64 ∧ ys.length < 2^64 then loop xs ys (xs.length+ys.length+1) 0 0 out else none) = _
  rw [if_pos ⟨widthL,widthR⟩,ran]

theorem membership (left right : Vector) (l r : MirBorrow14.Ref) (xs ys : List WordInterval)
    (hl : MirBorrow14.read left l = some xs) (hr : MirBorrow14.read right r = some ys)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64)
    (ordL : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) (ordR : ∀ i ∈ ys, i.lo.val ≤ i.hi.val)
    (normL : RustIntervals.Normalized (xs.map project)) (normR : RustIntervals.Normalized (ys.map project)) :
    ∃ receipt, body left right l r = some receipt ∧
      RustIntervals.Normalized (receipt.value.map project) ∧
      ∀ ch, RustIntervals.test (receipt.value.map project) ch = true ↔
        RustIntervals.test (xs.map project) ch = true ∧ RustIntervals.test (ys.map project) ch = true := by
  obtain ⟨receipt,ran,_,projected⟩ := body_exact left right l r xs ys hl hr widthL widthR
  refine ⟨receipt,ran,?_⟩
  rw [projected]
  obtain ⟨_,norm,_,member⟩ := RustCharsetIntersection.intersect_contract RustCharsetPrimitives.u32Max
    (xs.map project) (ys.map project) (MirNormalizeLookup14.bounded xs ordL)
    (MirNormalizeLookup14.bounded ys ordR) normL normR
  exact ⟨norm,member⟩

end RegexRel.SourceMatch.Trust.MirIntersect14
