module

public import RegexRel.SourceMatch.Trust.NativeCensusDotInput14
public import RegexRel.SourceMatch.Trust.NativeDotReturnHeap14

/-! Dot publishes in the existing result header, possibly with a changed
epoch, then drops the two actual operand allocations. The caller retains a
complete census at the return cut. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCensusDotReturn14

open NativeCensusRegistry14 (Exact)
open NativeDomainOwners14 (Returned)
open NativeDotReturn14 (resultPlace publish retire finish)
open NativeNormalize14 (Memory)
open NativeLoan14 (Pointer)

theorem published {p grown m kept}
    (exactly : Exact p.memory (p.result :: kept))
    (ran : publish p grown = some m) : Exact m (resultPlace p grown :: kept) := by
  unfold publish at ran
  obtain ⟨a, located, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · cases ran
    have same := (NativeLoan14.locate_sound located).2
    have identity := congrArg NativeLoan14.Place.id same
    change a.id = p.result.id at identity
    have identified :
        NativeLoan14.place p.result.address
          {a with epoch := (resultPlace p grown).epoch, payload := some grown.slot.region} =
        resultPlace p grown := by
      simp [NativeLoan14.place, resultPlace, identity]
    have removed := exactly.update (NativeLoan14.store_here ..) identified
      (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
    rwa [exactly.without_head] at removed
  · contradiction

theorem retired {m t : Memory} {ptr : Pointer} {kept}
    (exactly : Exact m (ptr.place :: kept)) (ran : retire m ptr = some t) :
    Exact t kept ∧ t.atAddress ptr.place.address = none := by
  unfold retire at ran
  obtain ⟨_, released, dropped⟩ := Option.bind_eq_some_iff.mp ran
  have loanCensus := NativeCensusRegistry14.release_exact exactly released
  obtain ⟨_, vacant, _, other⟩ := NativeLoan14.free_spec dropped
  have dropCensus := loanCensus.remove vacant other
  rw [loanCensus.without_head] at dropCensus
  exact ⟨dropCensus, vacant⟩

theorem finished {p grown out kept}
    (exactly : Exact p.memory (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept))
    (ran : finish p grown = some out) :
    Exact out.state.owners (out.result :: kept) := by
  unfold finish at ran
  obtain ⟨m, recorded, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨frame, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  have census := published exactly recorded
  cases cell : (frame 3).value with
  | none => simp [cell] at ran
  | some value =>
    cases value with
    | shared => simp [cell] at ran
    | owned left =>
      simp only [cell, Option.bind_some, Bind.bind] at ran
      split at ran
      · contradiction
      obtain ⟨afterLeft, leftDrop, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨moved, _, ran⟩ := Option.bind_eq_some_iff.mp ran
      have reordered := census.perm (List.Perm.swap p.leftLoan.place
        (resultPlace p grown) (p.rightLoan.place :: kept))
      obtain ⟨leftCensus, _⟩ := retired reordered leftDrop
      cases cell : (moved 9).value with
      | none => simp [cell] at ran
      | some value =>
        cases value with
        | shared => simp [cell] at ran
        | owned right =>
          simp only [cell, Option.bind_some] at ran
          split at ran
          · contradiction
          obtain ⟨afterRight, rightDrop, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
          cases same
          have reordered := leftCensus.perm (List.Perm.swap p.rightLoan.place
            (resultPlace p grown) kept)
          exact (retired reordered rightDrop).1

theorem returned {p out kept funds}
    (exactly : Exact p.memory (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept))
    (ran : NativeDotReturn14.run p funds = some out) :
    Exact out.state.owners (out.result :: kept) := by
  unfold NativeDotReturn14.run at ran
  dsimp only at ran
  split at ran
  · exact finished exactly ran
  · contradiction

theorem preserves {before kept mode index p funds out}
    (plan : NativeDotPlan14.Admitted before kept mode index p)
    (exactly : Exact p.memory (p.result :: p.leftLoan.place :: p.rightLoan.place :: kept))
    (paid : (p.pay funds).stop = none) (effect : NativeDotReturn14.Effect p funds out)
    (ran : NativeDotReturn14.run p funds = some out)
    (leftFresh : p.leftLoan.place ∉ kept) (rightFresh : p.rightLoan.place ∉ kept) :
    NativeCensus14.Valid out.state.bytes out.state.owners (out.result :: kept)
      (NativeGrowSuffix14.mark (NativeSuffix14.data index) (NativeDotPlan14.upper mode)) ∧
      NativeHistory14.Gone out.state.owners p.leftLoan.place ∧
      NativeHistory14.Gone out.state.owners p.rightLoan.place := by
  have post := NativeDotReturnHeap14.preserves plan paid effect ran leftFresh rightFresh
  exact ⟨⟨post.heap, post.fence, returned exactly ran⟩, post.operandRetired⟩

end RegexRel.SourceMatch.Trust.NativeCensusDotReturn14
