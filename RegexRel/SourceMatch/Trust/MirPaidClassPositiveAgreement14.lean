module

public import RegexRel.SourceMatch.Trust.MirPaidClassLoopAgreement14

/-! Positive closing-bracket publication, from the actual typed accumulator
through the online domain, intersection and all three retirement requests. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirPaidClassPositiveAgreement14
open MirNormalization14 (WordInterval Vector project)
open MirPaid14 (Meter Exec lift)
open MirPaidAgreement14 (Agrees Spec bind_agrees)
open MirPaidClassUnion14 (State)
open MirPaidClassPublish14 (Published request domainTrace endTrace publishResult intersection)
open MirBorrow14 (fresh push handle)
open ClassPublicationTimeline (domainSlots pushSlots)
open ParserClassTimeline (Cut)

def publicationTrace (cursor : Nat) (mode : Alphabet) (s : State) (rows : List Interval) : List Cut :=
  (ClassPublicationTimeline.cuts mode s.view rows).map (.close cursor)

theorem publication_trace (cursor : Nat) (mode : Alphabet) (s : State) (rows : List Interval) :
  publicationTrace cursor mode s rows = domainTrace cursor s.capacity mode ++
    ((List.range rows.length).map fun j => request cursor (.push j) (s.capacity+domainSlots mode+pushSlots j)) ++
    endTrace cursor s.capacity rows.length := by
  simp [publicationTrace,ClassPublicationTimeline.cuts,MirPaidClassUnion14.State.view,domainTrace,endTrace,
    request,List.map_append,List.map_map,Nat.two_mul,Nat.add_assoc]

theorem positive_run (m : Meter) (code : ClassCompilation.Program) (cursor owner : Nat)
    (mode : Alphabet) (s : State) (width : s.words.length < 2^64)
    (clip : ClassLivePublication.action code false = some .clip) :
    let rows := RustCharsetIntersection.intersect s.view.rows (RustCharsetPrimitives.alphabetIntervals mode)
    ∃ result : Published,
      result.value.map project = rows ∧
      result.domainDead.contents = none ∧ result.resultDead.contents = none ∧
      result.accumulatorDead.contents = none ∧
      Agrees m (MirPaidClassPublish14.run m code cursor owner mode false s)
        ⟨publicationTrace cursor mode s rows,some result⟩ := by
  let words := MirAlphabet14.scalarIntervals mode
  let rows := RustCharsetIntersection.intersect (s.words.map project) (words.map project)
  have reference : rows = RustCharsetIntersection.intersect s.view.rows (RustCharsetPrimitives.alphabetIntervals mode) := by
    simp [rows,words,MirPaidClassUnion14.State.view,MirAlphabet14.scalar_projection]
  let domOwner := owner+1+3
  let dom := fresh domOwner words
  let acc := fresh owner s.words
  let k := fun out => publishResult m cursor s.capacity (push acc .shared) (push dom .shared)
    (handle acc .shared) (handle dom .shared) out
  obtain ⟨r,ran⟩ := MirPaidClassLoopAgreement14.intersection_initial m cursor s.capacity (domainSlots mode)
    (owner+6) s.words words width (MirAlphabet14.scalar_width mode)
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
  have next : Agrees m (MirPaid14.bind (intersection m cursor s.capacity (domainSlots mode) s.words words
      (s.words.length+words.length+1) 0 0 (fresh (owner+6) [])) k)
      ⟨pushTrace++endCuts,some result⟩ := by
    exact bind_agrees m _ ⟨pushTrace,some r.cell⟩ k (fun _ => ⟨endCuts,some result⟩)
      ran (fun v eq => by cases eq; exact finish)
  refine ⟨result,exactRows.trans reference,rfl,rfl,rfl,?_⟩
  rw [← reference,publication_trace,List.append_assoc]
  change Agrees m (MirPaidClassPublish14.run m code cursor owner mode false s)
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
  change Agrees m (MirPaid14.bind (lift (ClassLivePublication.action code false)) _) _
  rw [clip,MirPaid14.lift_some]
  exact next

end RegexRel.SourceMatch.Trust.MirPaidClassPositiveAgreement14
