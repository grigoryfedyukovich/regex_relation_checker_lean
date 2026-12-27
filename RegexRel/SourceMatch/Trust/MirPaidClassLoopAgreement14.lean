module

public import RegexRel.SourceMatch.Trust.MirPaidClassPublish14

/-! Reference alignment for one actual paid intersection loop. The
reference is the ordinary mathematical interval intersection on the
remaining suffixes. The request count is derived from the number of
published reference intervals; the typed loop uses actual output slots.
Neither the reference nor its cuts are used by the implementation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassLoopAgreement14
open MirNormalization14 (WordInterval Vector project)
open MirUnion14 (index_of_suffix inside_of_suffix advance_suffix)
open MirPaid14 (Meter Exec lift)
open MirPaidAgreement14 (Agrees Spec)
open MirPaidClassPublish14 (request emit intersection)
open ClassPublicationTimeline (pushSlots)
open ParserClassTimeline (Cut)

def pushes (cursor raw domain : Nat) : Nat → Nat → List Cut
  | _,0 => []
  | start,n+1 => request cursor (.push start) (raw+domain+pushSlots start) ::
      pushes cursor raw domain (start+1) n

theorem pushes_append (cursor raw domain start left right : Nat) :
    pushes cursor raw domain start (left+right) =
      pushes cursor raw domain start left ++ pushes cursor raw domain (start+left) right := by
  induction left generalizing start with
  | zero => simp [pushes]
  | succ left ih =>
    rw [show left+1+right = (left+right)+1 by omega,pushes,pushes,ih]
    simp [Nat.add_assoc,Nat.add_comm 1 left]

structure Exit (out : Vector) (acc : List WordInterval) (values : List Interval) where
  cell : Vector
  rev : List WordInterval
  contents : cell.contents = some rev
  free : cell.loans = []
  owner : cell.owner = out.owner
  exactValue : rev.reverse.map project = acc.reverse.map project ++ values

theorem Exit.count {out : Vector} {acc : List WordInterval} {values : List Interval} (r : Exit out acc values) :
    r.rev.length = acc.length+values.length := by
  have eq := congrArg List.length r.exactValue
  simpa using eq

@[simp] theorem Exit.cast_cell {out : Vector} {acc : List WordInterval} {a b : List Interval}
    (eq : a = b) (r : Exit out acc a) : (eq ▸ r : Exit out acc b).cell = r.cell := by
  cases eq
  rfl

def commonAction (m : Meter) (cursor raw domain : Nat) (out : Vector) (a b : WordInterval) :
    Exec Vector :=
  let common := MirIntersect14.common a b
  if common.lo.val ≤ common.hi.val then emit m cursor raw domain out common.lo common.hi
  else MirPaid14.pure out

def commonValues (a b : WordInterval) : List Interval :=
  RustCharsetIntersection.emit (project a) (project b) []

theorem common_exact (m : Meter) (cursor raw domain : Nat) (out : Vector) (a b : WordInterval)
    (acc : List WordInterval) (free : out.loans = []) (items : out.contents = some acc) :
    ∃ r : Exit out acc (commonValues a b),
      Agrees m (commonAction m cursor raw domain out a b)
        ⟨pushes cursor raw domain acc.length (commonValues a b).length,some r.cell⟩ := by
  let common := MirIntersect14.common a b
  have test : common.lo.val ≤ common.hi.val ↔
      (RustCharsetIntersection.common (project a) (project b)).lo ≤
      (RustCharsetIntersection.common (project a) (project b)).hi := by
    rw [← MirIntersect14.common_project]
    rfl
  by_cases ordered : common.lo.val ≤ common.hi.val
  · have values : commonValues a b = [project common] := by
      simp [commonValues,RustCharsetIntersection.emit,test.mp ordered,common,MirIntersect14.common_project]
    refine ⟨⟨MirVectorLoans14.appended out acc common,common::acc,rfl,free,rfl,?_⟩,?_⟩
    · simp [values]
    · rw [commonAction,if_pos ordered]
      simp only [values,List.length_cons,List.length_nil,pushes]
      exact MirPaidClassPublish14.push_agrees m cursor raw domain out common.lo common.hi acc free items ordered
  · have values : commonValues a b = [] := by
      simp [commonValues,RustCharsetIntersection.emit,show ¬ _ from fun h => ordered (test.mpr h)]
    refine ⟨⟨out,acc,items,free,rfl,by simp [values]⟩,?_⟩
    rw [commonAction, if_neg ordered]
    change Agrees m (MirPaid14.pure out) ⟨pushes cursor raw domain acc.length (commonValues a b).length,some out⟩
    rw [values]
    exact MirPaidAgreement14.pure_agrees m out

def combine {out : Vector} {acc : List WordInterval} {pre later : List Interval}
    (r : Exit out acc pre) (next : Exit r.cell r.rev later) : Exit out acc (pre++later) :=
  ⟨next.cell,next.rev,next.contents,next.free,next.owner.trans r.owner,by
    rw [next.exactValue,r.exactValue,List.append_assoc]⟩

theorem sequence (m : Meter) (cursor raw domain : Nat) {out : Vector} {acc : List WordInterval}
    {pre later : List Interval} (r : Exit out acc pre) (next : Exit r.cell r.rev later)
    (x : Exec Vector) (k : Vector → Exec Vector)
    (first : Agrees m x ⟨pushes cursor raw domain acc.length pre.length,some r.cell⟩)
    (rest : Agrees m (k r.cell) ⟨pushes cursor raw domain r.rev.length later.length,some next.cell⟩) :
    Agrees m (MirPaid14.bind x k)
      ⟨pushes cursor raw domain acc.length (pre++later).length,some next.cell⟩ := by
  have ran := MirPaidAgreement14.bind_agrees m _ _ k
    (fun _ => ⟨pushes cursor raw domain r.rev.length later.length,some next.cell⟩) first
    (fun v eq => by cases eq; exact rest)
  change Agrees m _ ⟨pushes cursor raw domain acc.length pre.length ++
    pushes cursor raw domain r.rev.length later.length,some next.cell⟩ at ran
  rw [r.count,← pushes_append] at ran
  simpa only [List.length_append] using ran

theorem intersection_exact (m : Meter) (cursor raw domain : Nat)
    (xs ys left right : List WordInterval) (i j : Nat) (out : Vector) (acc : List WordInterval)
    (hl : xs.drop i = left) (hr : ys.drop j = right)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64)
    (free : out.loans = []) (items : out.contents = some acc) :
    let values := RustCharsetIntersection.intersect (left.map project) (right.map project)
    ∃ r : Exit out acc values,
      Agrees m (intersection m cursor raw domain xs ys (left.length+right.length+1) i j out)
        ⟨pushes cursor raw domain acc.length values.length,some r.cell⟩ := by
  cases hL : left with
  | nil =>
    rw [hL] at hl
    have h := List.drop_eq_nil_iff.mp hl
    refine ⟨⟨out,acc,items,free,rfl,by simp [RustCharsetIntersection.intersect]⟩,?_⟩
    simp [intersection,Nat.not_lt_of_ge h,RustCharsetIntersection.intersect,pushes]
    exact MirPaidAgreement14.pure_agrees m out
  | cons a as =>
    rw [hL] at hl
    cases hR : right with
    | nil =>
      rw [hR] at hr
      have h := List.drop_eq_nil_iff.mp hr
      refine ⟨⟨out,acc,items,free,rfl,by simp [RustCharsetIntersection.intersect]⟩,?_⟩
      simp [intersection,Nat.not_lt_of_ge h,RustCharsetIntersection.intersect,pushes]
      exact MirPaidAgreement14.pure_agrees m out
    | cons b bs =>
      rw [hR] at hr
      have il := inside_of_suffix xs i a as hl
      have jr := inside_of_suffix ys j b bs hr
      have ha := index_of_suffix xs i a as hl
      have hb := index_of_suffix ys j b bs hr
      have ilFit : i+1 < 2^64 := by omega
      have jrFit : j+1 < 2^64 := by omega
      obtain ⟨first,ranFirst⟩ := common_exact m cursor raw domain out a b acc free items
      by_cases goLeft : a.hi.val < b.hi.val
      · obtain ⟨next,ranNext⟩ := intersection_exact m cursor raw domain xs ys as (b::bs)
          (i+1) j first.cell first.rev (advance_suffix xs i a as hl) hr widthL widthR first.free first.contents
        have valueEq : RustCharsetIntersection.intersect ((a::as).map project) ((b::bs).map project) =
          commonValues a b ++ RustCharsetIntersection.intersect (as.map project) ((b::bs).map project) := by
          have go : (project a).hi < (project b).hi := goLeft
          simp only [List.map_cons,RustCharsetIntersection.intersect,if_pos go,commonValues,RustCharsetIntersection.emit]
          split <;> rfl
        refine ⟨valueEq.symm ▸ combine first next,?_⟩
        rw [show (a::as).length+(b::bs).length+1 = (as.length+(b::bs).length+1)+1 by simp; omega,intersection]
        simp only [if_pos (And.intro il jr)]
        change Agrees m (MirPaid14.bind (lift xs[i]?) _) _
        rw [ha,MirPaid14.lift_some]
        change Agrees m (MirPaid14.bind (lift ys[j]?) _) _
        rw [hb,MirPaid14.lift_some]
        have bindSplit (k : Vector → Exec Vector) :
            (if (MirIntersect14.common a b).lo.val ≤ (MirIntersect14.common a b).hi.val then
              MirPaid14.bind (emit m cursor raw domain out (MirIntersect14.common a b).lo (MirIntersect14.common a b).hi) k
            else MirPaid14.bind (MirPaid14.pure out) k) =
            MirPaid14.bind (commonAction m cursor raw domain out a b) k := by
          by_cases h : (MirIntersect14.common a b).lo.val ≤ (MirIntersect14.common a b).hi.val
          · rw [if_pos h,commonAction,if_pos h]
          · rw [if_neg h,commonAction,if_neg h]
        simp only [if_pos goLeft,if_pos ilFit]
        let k := fun v => intersection m cursor raw domain xs ys (as.length+(b::bs).length+1) (i+1) j v
        change Agrees m (if (MirIntersect14.common a b).lo.val ≤ (MirIntersect14.common a b).hi.val then
          MirPaid14.bind (emit m cursor raw domain out (MirIntersect14.common a b).lo (MirIntersect14.common a b).hi) k
          else MirPaid14.bind (MirPaid14.pure out) k) _
        rw [bindSplit k]
        simp only [Exit.cast_cell,combine,valueEq]
        exact sequence m cursor raw domain first next _ _ ranFirst ranNext
      · obtain ⟨next,ranNext⟩ := intersection_exact m cursor raw domain xs ys (a::as) bs
          i (j+1) first.cell first.rev hl (advance_suffix ys j b bs hr) widthL widthR first.free first.contents
        have valueEq : RustCharsetIntersection.intersect ((a::as).map project) ((b::bs).map project) =
          commonValues a b ++ RustCharsetIntersection.intersect ((a::as).map project) (bs.map project) := by
          have go : ¬ (project a).hi < (project b).hi := goLeft
          simp only [List.map_cons,RustCharsetIntersection.intersect,if_neg go,commonValues,RustCharsetIntersection.emit]
          split <;> rfl
        refine ⟨valueEq.symm ▸ combine first next,?_⟩
        rw [show (a::as).length+(b::bs).length+1 = ((a::as).length+bs.length+1)+1 by simp; omega,intersection]
        simp only [if_pos (And.intro il jr)]
        change Agrees m (MirPaid14.bind (lift xs[i]?) _) _
        rw [ha,MirPaid14.lift_some]
        change Agrees m (MirPaid14.bind (lift ys[j]?) _) _
        rw [hb,MirPaid14.lift_some]
        have bindSplit (k : Vector → Exec Vector) :
            (if (MirIntersect14.common a b).lo.val ≤ (MirIntersect14.common a b).hi.val then
              MirPaid14.bind (emit m cursor raw domain out (MirIntersect14.common a b).lo (MirIntersect14.common a b).hi) k
            else MirPaid14.bind (MirPaid14.pure out) k) =
            MirPaid14.bind (commonAction m cursor raw domain out a b) k := by
          by_cases h : (MirIntersect14.common a b).lo.val ≤ (MirIntersect14.common a b).hi.val
          · rw [if_pos h,commonAction,if_pos h]
          · rw [if_neg h,commonAction,if_neg h]
        simp only [if_neg goLeft,if_pos jrFit]
        let k := fun v => intersection m cursor raw domain xs ys ((a::as).length+bs.length+1) i (j+1) v
        change Agrees m (if (MirIntersect14.common a b).lo.val ≤ (MirIntersect14.common a b).hi.val then
          MirPaid14.bind (emit m cursor raw domain out (MirIntersect14.common a b).lo (MirIntersect14.common a b).hi) k
          else MirPaid14.bind (MirPaid14.pure out) k) _
        rw [bindSplit k]
        simp only [Exit.cast_cell,combine,valueEq]
        exact sequence m cursor raw domain first next _ _ ranFirst ranNext
termination_by left.length+right.length
decreasing_by all_goals simp_wf; all_goals simp_all only [List.length_cons,List.length_nil] <;> omega


theorem pushes_range (cursor raw domain start count : Nat) :
    pushes cursor raw domain start count = (List.range' start count).map
      (fun i => request cursor (.push i) (raw+domain+pushSlots i)) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => rw [pushes,List.range'_succ,List.map_cons,ih]

theorem intersection_initial (m : Meter) (cursor raw domain owner : Nat) (xs ys : List WordInterval)
    (widthL : xs.length < 2^64) (widthR : ys.length < 2^64) :
    let out := MirBorrow14.fresh owner ([] : List WordInterval)
    let reference := RustCharsetIntersection.intersect (xs.map project) (ys.map project)
    ∃ r : Exit out [] reference,
      Agrees m (intersection m cursor raw domain xs ys (xs.length+ys.length+1) 0 0 out)
        ⟨(List.range reference.length).map (fun i => request cursor (.push i)
          (raw+domain+pushSlots i)),some r.cell⟩ := by
  obtain ⟨r,ran⟩ := intersection_exact m cursor raw domain xs ys xs ys 0 0
    (MirBorrow14.fresh owner []) [] rfl rfl widthL widthR rfl rfl
  refine ⟨r,?_⟩
  rw [List.range_eq_range']
  simpa only [List.length_nil,pushes_range] using ran

end RegexRel.SourceMatch.Trust.MirPaidClassLoopAgreement14
