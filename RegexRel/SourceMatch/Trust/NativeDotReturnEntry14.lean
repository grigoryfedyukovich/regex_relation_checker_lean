module

public import RegexRel.SourceMatch.Trust.NativeDotReturn14
public import RegexRel.SourceMatch.Trust.NativeDotPlan14

/-! Recover the return cut's singleton loans and frame slots from the
actual dot argument preparation and checked result allocation. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeDotReturnEntry14

open NativeLoan14 (Pointer Place locateLoan)
open NativeDomainOwners14 (borrowLocalFrom localFrame)
open NativeFrame14 (setCell Cell)
open NativeDotGrowth14 (Prepared)
open NativeDotReturn14 (Sources)

def Single (m : NativeNormalize14.Memory) (ptr : Pointer) : Prop :=
  ∃ a, locateLoan m ptr.place.address ptr = some a ∧ a.stack = [ptr.loan]

theorem Single.frame {m t ptr} (one : Single m ptr)
    (same : t.atAddress ptr.place.address = m.atAddress ptr.place.address) : Single t ptr := by
  simpa only [Single,locateLoan,NativeLoan14.locate,same] using one

private theorem borrowed {s f src dst after frame ptr}
    (ran : borrowLocalFrom s f src dst = some (after,frame,ptr)) :
    Single after.owners ptr ∧ NativeLoan14.PreservesElsewhere s.owners after.owners ptr.place.address := by
  unfold borrowLocalFrom at ran
  obtain ⟨p,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨r,m⟩,loan,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  unfold NativeLoan14.borrow at loan
  obtain ⟨a,_,loan⟩ := Option.bind_eq_some_iff.mp loan
  split at loan
  · rename_i guard
    simp only [Bool.and_eq_true, List.isEmpty_iff] at guard
    have empty : a.stack = [] := guard.1
    cases loan
    refine ⟨⟨NativeLoan14.push a .shared,?_,by simp [NativeLoan14.push,NativeLoan14.issue,empty]⟩,?_⟩
    · simp [locateLoan,NativeLoan14.locate,NativeLoan14.store,NativeLoan14.place,
        NativeLoan14.issue,NativeLoan14.push]
    · intro j away
      exact NativeLoan14.store_elsewhere _ _ _ _ (by simpa [NativeLoan14.issue,NativeLoan14.place] using away)
  · contradiction

private theorem args_shape {s layout single mode before args l r}
    (entered : NativeDotState14.arguments s layout single mode = some (before,args,l,r))
    (apart : l.place.address ≠ r.place.address) :
    Single before.owners l ∧ Single before.owners r ∧
    args = setCell (setCell (setCell
      (NativeEarlyDot14.start l.place) 9 (.initialized (.owned r.place)))
      7 (.initialized (.shared l))) 8 (.initialized (.shared r)) := by
  unfold NativeDotState14.arguments at entered
  obtain ⟨⟨made,d⟩,m,entered⟩ := Option.bind_eq_some_iff.mp entered
  dsimp only at entered
  rw [NativeEarlyDot14.prepare_eq single (NativeDomainOwners14.make_spec m).1] at entered
  obtain ⟨⟨both,frame,lp,p⟩,pre,entered⟩ := Option.bind_eq_some_iff.mp entered
  dsimp only at entered
  obtain ⟨⟨st,g,rp⟩,last,eq⟩ := Option.bind_eq_some_iff.mp entered
  cases eq
  obtain ⟨right,other⟩ := borrowed last
  obtain ⟨ownedRight,argsEq,_,_⟩ := NativeDomainOwners14.borrowLocalFrom_spec last
  unfold NativeEarlyDot14.deferred at pre
  obtain ⟨⟨temp,nl⟩,_,pre⟩ := Option.bind_eq_some_iff.mp pre
  dsimp only at pre
  obtain ⟨f,own,pre⟩ := Option.bind_eq_some_iff.mp pre
  obtain ⟨⟨lf,lg,lr⟩,issue,eq⟩ := Option.bind_eq_some_iff.mp pre
  cases eq
  obtain ⟨left,_⟩ := borrowed issue
  obtain ⟨ownedLeft,frameEq,_,_⟩ := NativeDomainOwners14.borrowLocalFrom_spec issue
  have fEq := NativeDomainOwners14.ownLocal_frame own
  dsimp only at ownedRight argsEq ⊢
  have dEq : d = lr.place := by
    simpa [fEq,NativeDomainOwners14.ownedAt,NativeEarlyDot14.start,setCell,Cell.value]
      using ownedLeft
  have pEq : p = rp.place := by
    simpa [frameEq,fEq,NativeDomainOwners14.ownedAt,setCell,Cell.value] using ownedRight
  refine ⟨left.frame (other _ apart),right, ?_⟩
  rw [argsEq,frameEq,fEq,dEq,pEq]

private theorem move_frame {s layout single mode before args l r p kept header plan}
    (entered : NativeDotState14.arguments s layout single mode = some (before,args,l,r))
    (ran : NativeDotGrowth14.enter s layout single mode kept header plan = some p)
    (shape : args = setCell (setCell (setCell (NativeEarlyDot14.start l.place)
      9 (.initialized (.owned r.place))) 7 (.initialized (.shared l))) 8 (.initialized (.shared r))) :
    p.frame = setCell args 7 .moved := by
  unfold NativeDotGrowth14.enter at ran
  rw [entered] at ran
  change NativeDotGrowth14.prepare before args kept header plan = some p at ran
  have collected : NativeFrame14.collect 10 localFrame NativeSetCall14.copyable args [.move 7,.copy 8] =
      some ([.shared l,.shared r],setCell args 7 .moved) := by rw [shape]; rfl
  unfold NativeDotGrowth14.prepare at ran
  simp only [collected,Option.bind_some,Bind.bind] at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    rfl
  · contradiction

private theorem resolved_header {m ptr a} (hit : NativeTransfer14.receiver m ptr = some a) :
    a.place.header = ptr.place.address := by
  unfold NativeTransfer14.receiver at hit
  split at hit
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hit
    cases h
    rfl
  · contradiction

theorem sources {s layout single mode before args l r p kept index}
    (entered : NativeDotState14.arguments s layout single mode = some (before,args,l,r))
    (ran : NativeDotGrowth14.enter s layout single mode kept (NativeSuffix14.header index)
      (NativeGrowSuffix14.plan (NativeSuffix14.data index) (NativeDotPlan14.upper mode) 0) = some p)
    (plan : NativeDotPlan14.Admitted before kept mode index p)
    (leftEq : p.leftLoan = l) (rightEq : p.rightLoan = r) :
    Sources p := by
  have hh := plan.ready.separated.1.2.1
  have lAddr := resolved_header plan.ready.leftResolved
  have rAddr := resolved_header plan.ready.rightResolved
  rw [lAddr,rAddr,leftEq,rightEq] at hh
  have apart : l.place.address ≠ r.place.address := by
    unfold NativeBinary14.disjoint at hh
    omega
  obtain ⟨left,right,shape⟩ := args_shape entered apart
  have frame := move_frame entered ran shape
  obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec plan.allocated
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨q,m⟩,allocation,tail⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp tail
  cases same
  obtain ⟨empty,_,_,_,other⟩ := NativeLoan14.allocate_spec allocation
  have bridge {ptr : Pointer} (one : Single before.owners ptr) : Single p.memory ptr := by
    obtain ⟨a,loc,stack⟩ := one
    obtain ⟨found,_,_⟩ := NativeLoan14.locateLoan_sound loc
    exact Single.frame ⟨a,loc,stack⟩ (other _ (by
      intro h
      rw [h,empty] at found
      contradiction))
  refine ⟨⟨_,NativeHeapGuard14.allocate_locate allocation,rfl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [leftEq]; exact bridge left
  · rw [rightEq]; exact bridge right
  · simp [frame,shape,setCell,NativeEarlyDot14.start,leftEq]
  · simp [frame,shape,setCell,rightEq]
  · simp [frame,setCell]
  · simp [frame,shape,setCell,NativeEarlyDot14.start,NativeDomainOwners14.vacant,Cell.value]
  · simp [frame,shape,setCell,NativeEarlyDot14.start,NativeDomainOwners14.vacant,Cell.value]

theorem returns {s layout single mode before args l r p kept index funds}
    (entered : NativeDotState14.arguments s layout single mode = some (before,args,l,r))
    (ran : NativeDotGrowth14.enter s layout single mode kept (NativeSuffix14.header index)
      (NativeGrowSuffix14.plan (NativeSuffix14.data index) (NativeDotPlan14.upper mode) 0) = some p)
    (plan : NativeDotPlan14.Admitted before kept mode index p)
    (leftEq : p.leftLoan = l) (rightEq : p.rightLoan = r) (enough : NativeDotPlan14.funds mode ≤ funds) :
    ∃ out, NativeDotReturn14.run p funds = some out ∧ NativeDotReturn14.Effect p funds out :=
  NativeDotReturn14.succeeds plan.ready (sources entered ran plan leftEq rightEq)
    (NativeDotPlan14.complete plan enough)

theorem returns_pinned (im : NativeDotReturn14.Image raw manifest)
    {s layout single mode before args l r p kept index funds}
    (entered : NativeDotState14.arguments s layout single mode = some (before,args,l,r))
    (ran : NativeDotGrowth14.enter s layout single mode kept (NativeSuffix14.header index)
      (NativeGrowSuffix14.plan (NativeSuffix14.data index) (NativeDotPlan14.upper mode) 0) = some p)
    (plan : NativeDotPlan14.Admitted before kept mode index p)
    (leftEq : p.leftLoan = l) (rightEq : p.rightLoan = r) (enough : NativeDotPlan14.funds mode ≤ funds) :
    ∃ out, NativeDotReturn14.run p funds = some out ∧ NativeDotReturn14.Effect p funds out ∧
      out.state.read out.result = some (RustCharsetAlphabet.dotIntervals mode false) ∧
      (im.calls.raw.capture.image.splitOn "\n")[29918-1]? =
        some NativeDomainOwners14.dotSite.render ∧
      ∀ row, ∀ (_mem : row ∈ NativeDotReturn14.rows),
        (im.calls.raw.capture.image.splitOn "\n")[row.1-1]? = some row.2 :=
  im.execution plan.ready (sources entered ran plan leftEq rightEq)
    (NativeDotPlan14.complete plan enough)

end RegexRel.SourceMatch.Trust.NativeDotReturnEntry14
