module

public import RegexRel.SourceMatch.Trust.MirPaidClassSubtractAgreement14
public import RegexRel.SourceMatch.Trust.MirPaidClassPositiveAgreement14

/-! Negative closing-bracket publication, from the actual typed accumulator
through the online domain, subtraction and all three retirement requests. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassNegativeAgreement14
open MirNormalization14 (WordInterval Vector project)
open MirPaid14 (Meter Exec lift)
open MirPaidAgreement14 (Agrees Spec bind_agrees)
open MirPaidClassUnion14 (State)
open MirPaidClassPublish14 (Published request domainTrace endTrace publishResult subtraction)
open MirBorrow14 (fresh push handle)
open ClassPublicationTimeline (domainSlots pushSlots)
open ParserClassTimeline (Cut)

open MirPaidClassPositiveAgreement14 (publicationTrace publication_trace)

theorem negative_run (m : Meter) (code : ClassCompilation.Program) (cursor owner : Nat)
    (mode : Alphabet) (s : State)
    (complement : ClassLivePublication.action code true = some .complement) :
    let rows := RustCharsetSubtract.subtract RustCharsetPrimitives.u32Max (RustCharsetPrimitives.alphabetIntervals mode) s.view.rows
    ∃ result : Published,
      result.value.map project = rows ∧
      result.domainDead.contents = none ∧ result.resultDead.contents = none ∧
      result.accumulatorDead.contents = none ∧
      Agrees m (MirPaidClassPublish14.run m code cursor owner mode true s)
        ⟨publicationTrace cursor mode s rows,some result⟩ := by
  let words := MirAlphabet14.scalarIntervals mode
  let rows := RustCharsetSubtract.subtract RustCharsetPrimitives.u32Max (words.map project) (s.words.map project)
  have reference : rows = RustCharsetSubtract.subtract RustCharsetPrimitives.u32Max (RustCharsetPrimitives.alphabetIntervals mode) s.view.rows := by
    simp [rows,words,MirPaidClassUnion14.State.view,MirAlphabet14.scalar_projection]
  let domOwner := owner+1+3
  let dom := fresh domOwner words
  let acc := fresh owner s.words
  let k := fun out => publishResult m cursor s.capacity (push acc .shared) (push dom .shared)
    (handle acc .shared) (handle dom .shared) out
  obtain ⟨r,ran⟩ := MirPaidClassSubtractAgreement14.subtraction_exact m cursor s.capacity (domainSlots mode)
    s.words words [] (fresh (owner+5) words) (fresh (owner+6) []) rfl rfl rfl rfl
  let result : Published := ⟨{dom with next := 1,epoch := 1,contents := none},
    MirVectorLoans14.moved r.cell,{acc with next := 1,epoch := 1,contents := none},r.rev.reverse⟩
  have exactRows : result.value.map project = rows := by
    have eq := r.exactValue
    simpa [result,rows] using eq
  have count : r.rev.length = rows.length := by
    have eq := r.count
    simpa [rows] using eq
  let pushTrace := (List.range rows.length).map (fun j => request cursor (.push j) (s.capacity+domainSlots mode+pushSlots j))
  let endCuts := endTrace cursor s.capacity rows.length
  have finish : Agrees m (k r.cell) ⟨endCuts,some result⟩ := by
    have h := MirPaidClassPublish14.finish_agrees m cursor s.capacity domOwner owner words s.words r.rev r.cell r.free r.contents
    rw [count] at h
    exact h
  have runSub : Agrees m (subtraction m cursor s.capacity (domainSlots mode) s.words
      (words.length+1) (fresh (owner+5) words) (fresh (owner+6) [])) ⟨pushTrace,some r.cell⟩ := by
    simpa only [pushTrace,List.range_eq_range',List.length_nil,MirPaidClassLoopAgreement14.pushes_range,rows] using ran
  have next : Agrees m (MirPaid14.bind (subtraction m cursor s.capacity (domainSlots mode) s.words
      (words.length+1) (fresh (owner+5) words) (fresh (owner+6) [])) k)
      ⟨pushTrace++endCuts,some result⟩ := by
    exact bind_agrees m _ ⟨pushTrace,some r.cell⟩ k (fun _ => ⟨endCuts,some result⟩)
      runSub (fun v eq => by cases eq; exact finish)
  refine ⟨result,exactRows.trans reference,rfl,rfl,rfl,?_⟩
  rw [← reference,publication_trace,List.append_assoc]
  change Agrees m (MirPaidClassPublish14.run m code cursor owner mode true s)
    ⟨domainTrace cursor s.capacity mode ++ (pushTrace++endCuts),some result⟩
  unfold MirPaidClassPublish14.run
  change Agrees m (MirPaid14.bind (lift (MirBorrow14.borrow acc .shared)) _) _
  rw [show MirBorrow14.borrow acc .shared = some (handle acc .shared,push acc .shared) from rfl,
    MirPaid14.lift_some]
  change Agrees m (MirPaid14.bind (MirPaidClassPublish14.domain m cursor (owner+1) s.capacity mode) _)
    ((⟨domainTrace cursor s.capacity mode,some dom⟩ : Spec Vector).bind (fun _ => ⟨pushTrace++endCuts,some result⟩))
  refine bind_agrees m _ _ _ _ (MirPaidClassPublish14.domain_agrees m cursor (owner+1) s.capacity mode) ?_
  intro d eq
  cases eq
  change Agrees m (MirPaid14.bind (lift (MirBorrow14.borrow dom .shared)) _) _
  rw [show MirBorrow14.borrow dom .shared = some (handle dom .shared,push dom .shared) from rfl,MirPaid14.lift_some]
  change Agrees m (MirPaid14.bind (lift (MirBorrow14.read (push acc .shared) (handle acc .shared))) _) _
  rw [MirBorrow14.read_new]
  change Agrees m (MirPaid14.bind (lift (some s.words)) _) _
  rw [MirPaid14.lift_some]
  change Agrees m (MirPaid14.bind (lift (MirBorrow14.read (push dom .shared) (handle dom .shared))) _) _
  rw [MirBorrow14.read_new]
  change Agrees m (MirPaid14.bind (lift (some words)) _) _
  rw [MirPaid14.lift_some]
  change Agrees m (MirPaid14.bind (lift (ClassLivePublication.action code true)) _) _
  rw [complement,MirPaid14.lift_some]
  exact next

end RegexRel.SourceMatch.Trust.MirPaidClassNegativeAgreement14
