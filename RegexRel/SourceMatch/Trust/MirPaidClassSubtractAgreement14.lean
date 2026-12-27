module

public import RegexRel.SourceMatch.Trust.MirPaidClassLoopAgreement14

/-! Online subtraction: reference-aligned pushes at the live removal and
source iterator loops. No future intervals are computed by the runner. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassSubtractAgreement14
open MirNormalization14 (WordInterval Vector project)
open MirInterval14 (U32)
open MirPaid14 (Meter Exec lift)
open MirPaidAgreement14 (Agrees)
open MirPaidClassLoopAgreement14 (Exit pushes combine sequence)
open MirPaidClassPublish14 (remaining before scan subtraction emit)
open MirVectorLoans14 (appended pulled next_exact)
abbrev maximum := RustCharsetPrimitives.u32Max

theorem remaining_exact (m : Meter) (cursor raw domain : Nat) (out : Vector) (cur ending : U32)
    (acc : List WordInterval) (free : out.loans = []) (items : out.contents = some acc) :
    let values := RustCharsetSubtract.remainder cur.val ending.val
    ∃ r : Exit out acc values,
      Agrees m (remaining m cursor raw domain out cur ending)
        ⟨pushes cursor raw domain acc.length values.length,some r.cell⟩ := by
  by_cases h : cur.val ≤ ending.val
  · refine ⟨⟨appended out acc ⟨cur,ending⟩,⟨cur,ending⟩::acc,rfl,free,rfl,?_⟩,?_⟩
    · simp [RustCharsetSubtract.remainder,h,project]
    · simp only [remaining,if_pos h,RustCharsetSubtract.remainder,List.length_cons,List.length_nil,pushes]
      exact MirPaidClassPublish14.push_agrees m cursor raw domain out cur ending acc free items h
  · refine ⟨⟨out,acc,items,free,rfl,by simp [RustCharsetSubtract.remainder,h]⟩,?_⟩
    rw [remaining,if_neg h]
    change Agrees m (MirPaid14.pure out) ⟨pushes cursor raw domain acc.length (RustCharsetSubtract.remainder cur.val ending.val).length,some out⟩
    rw [RustCharsetSubtract.remainder,if_neg h]
    exact MirPaidAgreement14.pure_agrees m out

theorem before_exact (m : Meter) (cursor raw domain : Nat) (out : Vector) (cur : U32) (removed : WordInterval)
    (acc : List WordInterval) (free : out.loans = []) (items : out.contents = some acc) :
    let values := MirSubtract14.beforeValues cur removed
    ∃ r : Exit out acc values,
      Agrees m (before m cursor raw domain out cur removed)
        ⟨pushes cursor raw domain acc.length values.length,some r.cell⟩ := by
  by_cases h : cur.val < removed.lo.val
  · have pos : 0 < removed.lo.val := by omega
    have ordered : cur.val ≤ (MirSubtract14.predecessor removed.lo).val := by change cur.val ≤ removed.lo.val-1; omega
    refine ⟨⟨appended out acc ⟨cur,MirSubtract14.predecessor removed.lo⟩,
      ⟨cur,MirSubtract14.predecessor removed.lo⟩::acc,rfl,free,rfl,?_⟩,?_⟩
    · simp [MirSubtract14.beforeValues,h,project,MirSubtract14.predecessor]
    · simp only [before,if_pos h,if_pos pos,MirSubtract14.beforeValues,List.length_cons,List.length_nil,pushes]
      exact MirPaidClassPublish14.push_agrees m cursor raw domain out cur (MirSubtract14.predecessor removed.lo) acc free items ordered
  · refine ⟨⟨out,acc,items,free,rfl,by simp [MirSubtract14.beforeValues,h]⟩,?_⟩
    rw [before,if_neg h]
    change Agrees m (MirPaid14.pure out) ⟨pushes cursor raw domain acc.length (MirSubtract14.beforeValues cur removed).length,some out⟩
    rw [MirSubtract14.beforeValues,if_neg h]
    exact MirPaidAgreement14.pure_agrees m out

theorem scan_exact (m : Meter) (cursor raw domain : Nat) (it out : Vector)
    (xs acc : List WordInterval) (cur ending : U32)
    (itFree : it.loans = []) (itContents : it.contents = some xs)
    (outFree : out.loans = []) (outContents : out.contents = some acc) :
    let values := RustCharsetSubtract.scan maximum ending.val cur.val (xs.map project)
    ∃ r : Exit out acc values,
      Agrees m (scan m cursor raw domain (xs.length+1) it out cur ending)
        ⟨pushes cursor raw domain acc.length values.length,some r.cell⟩ := by
  induction xs generalizing it out acc cur with
  | nil =>
    obtain ⟨r,ran⟩ := remaining_exact m cursor raw domain out cur ending acc outFree outContents
    refine ⟨r,?_⟩
    rw [show ([] : List WordInterval).length+1 = 1 by rfl,scan]
    change Agrees m (MirPaid14.bind (lift (MirVectorLoans14.nextItem it)) _) _
    rw [next_exact it [] itFree itContents,MirPaid14.lift_some]
    exact ran
  | cons removed rest ih =>
    let tail := pulled it (removed::rest)
    let next := MirSubtract14.nextCursor cur removed
    have nextVal := MirSubtract14.next_value cur removed
    by_cases missed : removed.hi.val < cur.val ∨ ending.val < removed.lo.val
    · obtain ⟨r,ran⟩ := ih tail out acc cur itFree rfl outFree outContents
      have valueEq : RustCharsetSubtract.scan maximum ending.val cur.val ((removed::rest).map project) =
          RustCharsetSubtract.scan maximum ending.val cur.val (rest.map project) := by
        simp only [List.map_cons,RustCharsetSubtract.scan]
        exact if_pos missed
      refine ⟨valueEq.symm ▸ r,?_⟩
      rw [show (removed::rest).length+1 = (rest.length+1)+1 by simp,scan]
      change Agrees m (MirPaid14.bind (lift (MirVectorLoans14.nextItem it)) _) _
      rw [next_exact it (removed::rest) itFree itContents,MirPaid14.lift_some]
      simp only [List.head?_cons,if_pos missed,Exit.cast_cell,valueEq]
      exact ran
    · obtain ⟨pre,pushed⟩ := before_exact m cursor raw domain out cur removed acc outFree outContents
      by_cases crossed : ending.val < next.val
      · have valueEq : RustCharsetSubtract.scan maximum ending.val cur.val ((removed::rest).map project) =
          MirSubtract14.beforeValues cur removed := by
          have stop : ending.val < max cur.val (RustCharsetNormalize.saturatingSuccessor maximum removed.hi.val) := by rwa [← nextVal]
          have miss : ¬ ((project removed).hi < cur.val ∨ ending.val < (project removed).lo) := missed
          simp only [List.map_cons,RustCharsetSubtract.scan,project,if_neg missed,if_pos stop,MirSubtract14.beforeValues]
        refine ⟨valueEq.symm ▸ pre,?_⟩
        rw [show (removed::rest).length+1 = (rest.length+1)+1 by simp,scan]
        change Agrees m (MirPaid14.bind (lift (MirVectorLoans14.nextItem it)) _) _
        rw [next_exact it (removed::rest) itFree itContents,MirPaid14.lift_some]
        simp only [List.head?_cons,if_neg missed,if_pos (show ending.val < (MirSubtract14.nextCursor cur removed).val from crossed),Exit.cast_cell,valueEq]
        have h := MirPaidAgreement14.bind_agrees m _ ⟨pushes cursor raw domain acc.length (MirSubtract14.beforeValues cur removed).length,some pre.cell⟩
          MirPaid14.pure (fun v => ⟨[],some v⟩) pushed (fun v _ => MirPaidAgreement14.pure_agrees m v)
        change Agrees m (MirPaid14.bind (before m cursor raw domain out cur removed) (fun v => MirPaid14.pure v)) _
        simpa only [MirPaidAgreement14.Spec.bind,List.append_nil] using h
      · obtain ⟨later,ran⟩ := ih tail pre.cell pre.rev next itFree rfl pre.free pre.contents
        have valueEq : RustCharsetSubtract.scan maximum ending.val cur.val ((removed::rest).map project) =
            MirSubtract14.beforeValues cur removed ++ RustCharsetSubtract.scan maximum ending.val next.val (rest.map project) := by
          have stop : ¬ ending.val < max cur.val (RustCharsetNormalize.saturatingSuccessor maximum removed.hi.val) := by rwa [← nextVal]
          have miss : ¬ ((project removed).hi < cur.val ∨ ending.val < (project removed).lo) := missed
          simp only [List.map_cons,RustCharsetSubtract.scan,project,if_neg missed,if_neg stop,MirSubtract14.beforeValues,next,nextVal]
          split <;> rfl
        refine ⟨valueEq.symm ▸ combine pre later,?_⟩
        rw [show (removed::rest).length+1 = (rest.length+1)+1 by simp,scan]
        change Agrees m (MirPaid14.bind (lift (MirVectorLoans14.nextItem it)) _) _
        rw [next_exact it (removed::rest) itFree itContents,MirPaid14.lift_some]
        simp only [List.head?_cons,if_neg missed,if_neg (show ¬ ending.val < (MirSubtract14.nextCursor cur removed).val from crossed),Exit.cast_cell,valueEq,combine]
        exact sequence m cursor raw domain pre later _ _ pushed ran

theorem subtraction_exact (m : Meter) (cursor raw domain : Nat) (removed source acc : List WordInterval)
    (it out : Vector) (itFree : it.loans = []) (itContents : it.contents = some source)
    (outFree : out.loans = []) (outContents : out.contents = some acc) :
    let values := RustCharsetSubtract.subtract maximum (source.map project) (removed.map project)
    ∃ r : Exit out acc values,
      Agrees m (subtraction m cursor raw domain removed (source.length+1) it out)
        ⟨pushes cursor raw domain acc.length values.length,some r.cell⟩ := by
  induction source generalizing it out acc with
  | nil =>
    refine ⟨⟨out,acc,outContents,outFree,rfl,by simp [RustCharsetSubtract.subtract]⟩,?_⟩
    rw [show ([] : List WordInterval).length+1 = 1 by rfl,subtraction]
    change Agrees m (MirPaid14.bind (lift (MirVectorLoans14.nextItem it)) _) _
    rw [next_exact it [] itFree itContents,MirPaid14.lift_some]
    exact MirPaidAgreement14.pure_agrees m out
  | cons source rest ih =>
    let tail := pulled it (source::rest)
    let inner := MirBorrow14.fresh (max tail.owner out.owner+1) removed
    obtain ⟨pre,pushed⟩ := scan_exact m cursor raw domain inner out removed acc source.lo source.hi rfl rfl outFree outContents
    obtain ⟨later,ran⟩ := ih pre.rev tail pre.cell itFree rfl pre.free pre.contents
    have valueEq : RustCharsetSubtract.subtract maximum ((source::rest).map project) (removed.map project) =
      RustCharsetSubtract.scan maximum source.hi.val source.lo.val (removed.map project) ++
        RustCharsetSubtract.subtract maximum (rest.map project) (removed.map project) := rfl
    refine ⟨valueEq.symm ▸ combine pre later,?_⟩
    rw [show (source::rest).length+1 = (rest.length+1)+1 by simp,subtraction]
    change Agrees m (MirPaid14.bind (lift (MirVectorLoans14.nextItem it)) _) _
    rw [next_exact it (source::rest) itFree itContents,MirPaid14.lift_some]
    simp only [List.head?_cons,Exit.cast_cell,valueEq,combine]
    exact sequence m cursor raw domain pre later _ _ pushed ran

end RegexRel.SourceMatch.Trust.MirPaidClassSubtractAgreement14
