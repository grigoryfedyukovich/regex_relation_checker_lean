module

public import RegexRel.SourceMatch.Trust.NativeClassCensusUpdate14
public import RegexRel.SourceMatch.Trust.NativeCensusDotInput14
public import RegexRel.SourceMatch.Trust.NativeClassOutcome14

/-! The two class member paths advance the same exact census. A unit
introduces one operand. A range also accounts for two endpoint aggregates
and the scratch vector of the interval constructor until they are dropped. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCensusStep14

open NativeCensusRegistry14 (Exact)
open NativeClassCensusUpdate14 (Updated drop_head)
open NativeClassUpdate14 (Kind)
open NativeClassStep14 (Machine Member)
open NativeLoan14 (Place)
open NativeFrame14 (setCell)
open MirPaid14 (Exec)

private theorem lift_output {x : Option α} {a : α}
    (ran : (MirPaid14.lift x).output = .ok (some a)) : x = some a :=
  Except.ok.inj ran

private theorem charged {fails stack op k} {a : α}
    (ran : (Journal.issue fails stack op k).output = .ok (some a)) :
    (k ()).output = .ok (some a) := by
  unfold Journal.issue at ran
  split at ran
  · contradiction
  · exact ran

theorem boot {cap f s bytes m index result kept}
    (exactly : Exact m kept)
    (ran : NativeClassBoot14.run cap f s bytes m index = some result) :
    Exact result.memory (result.owner :: kept) := by
  unfold NativeClassBoot14.run at ran
  obtain ⟨⟨_, _⟩, allocation, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact (NativeCensusRegistry14.allocated exactly allocation).1

theorem item {meter cursor cap f s mark tok words bytes m p kept out}
    (exactly : Exact m (p :: kept))
    (left : (s (f.base+9)).value = some (.owned p))
    (ran : (NativeClassRequests14.run meter cursor cap f s mark tok words bytes m p kept).output =
      .ok (some out)) : Updated f kept out := by
  unfold NativeClassRequests14.run at ran
  split at ran
  · cases ran
  · rename_i q next after allocation
    have prepared := (NativeCensus14.checked_exact exactly allocation).1
    dsimp only at ran
    split at ran
    · cases ran
    · unfold NativeClassCost14.paidRun at ran
      split at ran
      · cases ran
      · dsimp only at ran
        split at ran
        · cases ran
        · have updated := lift_output (charged ran)
          have l : ((NativeClassLocals14.install .item f s q) (f.base+9)).value =
              some (.owned p) := by
            simpa [NativeClassLocals14.install, Kind.itemOwner, setCell] using left
          have r : ((NativeClassLocals14.install .item f s q) (f.base+Kind.item.itemOwner)).value =
              some (.owned q) := by simp [NativeClassLocals14.install, setCell, NativeFrame14.Cell.value]
          exact NativeClassCensusUpdate14.updated prepared l r updated

theorem range_constructor {s layout spans lo hi after p places}
    (exactly : Exact s.owners places)
    (ran : NativeRangeOwner14.run s layout spans lo hi = some (.returned after p)) :
    Exact after.owners (p :: places) := by
  have built := (NativeRangeOwner14.built ran).2
  unfold NativeRangeOwner14.build at built
  split at built
  · obtain ⟨⟨scratch, _⟩, first, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨⟨_, _⟩, second, built⟩ := Option.bind_eq_some_iff.mp built
    dsimp only at built
    split at built
    · obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨⟨_, _⟩, sorted, same⟩ := Option.bind_eq_some_iff.mp built
      cases same
      have scratchCensus := (NativeCensusDotInput14.reserved exactly first).1
      have both := (NativeCensusDotInput14.reserved scratchCensus second).1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, freed, _⟩ :=
        NativeSortLoop14.run_spec sorted
      exact drop_head (both.perm (List.Perm.swap scratch p places)) freed
    · contradiction
  · contradiction

private theorem range_prepare {cap f s u kept layout lo hi g live p}
    (exactly : Exact u.owners (p :: kept))
    (left : (s (f.base+9)).value = some (.owned p))
    (ran : NativeEarlyClass14.prepare cap f s u kept layout lo hi = some (g, live)) :
    ∃ q, Exact live.owners (q :: p :: kept) ∧
      (g (f.base+9)).value = some (.owned p) ∧
      (g (f.base+Kind.range.itemOwner)).value = some (.owned q) := by
  unfold NativeEarlyClass14.prepare at ran
  simp only [left, Option.bind_some, Bind.bind] at ran
  obtain ⟨⟨ptr, _⟩, borrowed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨outcome, built, ran⟩ := Option.bind_eq_some_iff.mp ran
  cases outcome with
  | panicked => contradiction
  | returned _ q =>
    obtain ⟨_, installed, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    have loanCensus := (NativeCensusRegistry14.borrowed exactly borrowed).1
    obtain ⟨_, _, stack⟩ := NativeFrame14.init_storage installed
    refine ⟨q, range_constructor loanCensus built, ?_, ?_⟩
    · simpa [stack, setCell, NativeLiveUnion14.withLeft, Kind.site] using left
    · simp [stack, setCell, Kind.itemOwner, NativeFrame14.Cell.value]

private theorem range_union {meter cursor cap f s u kept index lo hi out p}
    (exactly : Exact u.owners (p :: kept))
    (left : (s (f.base+9)).value = some (.owned p))
    (ran : (NativeRangeCost14.run meter cursor cap f s u kept index lo hi).output =
      .ok (some out)) : Updated f kept out := by
  unfold NativeRangeCost14.run at ran
  split at ran
  · cases ran
  · rename_i g live prepared
    obtain ⟨q, census, left', right⟩ := range_prepare exactly left prepared
    unfold NativeRangeCost14.charge at ran
    split at ran
    · cases ran
    · dsimp only at ran
      split at ran
      · cases ran
      · exact NativeClassCensusUpdate14.invoked census left' right (lift_output (charged ran))

private theorem endpoints {limit f locals lo hi a b bytes m p kept out}
    (exactly : Exact m (p :: kept))
    (ran : NativeClassEndpoints14.prepare limit f locals lo hi a b bytes m p kept = some out) :
    Exact out.memory (p :: out.second.owner :: out.first.owner :: kept) ∧
    out.locals (f.base+53) = .initialized out.second ∧
    out.locals (f.base+34) = .initialized out.first := by
  unfold NativeClassEndpoints14.prepare at ran
  obtain ⟨⟨first, _, _⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨second, _, _⟩, two, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have firstCensus := (NativeCensus14.checked_exact exactly one).1
  have pFirst := firstCensus.perm (List.Perm.swap p first kept)
  have secondCensus := (NativeCensus14.checked_exact pFirst two).1
  exact ⟨secondCensus.perm (List.Perm.swap p second (first :: kept)),
    by simp [NativeClassEndpoints14.install, setCell],
    by simp [NativeClassEndpoints14.install, setCell]⟩

private theorem aggregate {cap f localId next out locals r remaining atom kept}
    (exactly : Exact out.memory (atom.owner :: kept))
    (stored : locals (f.base+localId) = .initialized atom)
    (ran : NativeClassCleanup14.drop cap f localId next out locals = some (r, remaining)) :
    Exact r.memory kept ∧ r.owner = out.owner ∧ r.stack = out.stack ∧
      remaining = setCell locals (f.base+localId) .vacant := by
  unfold NativeClassCleanup14.drop at ran
  obtain ⟨address, located, ran⟩ := Option.bind_eq_some_iff.mp ran
  have same := (NativeFrame14.locate_iff.mp located).2.2
  subst address
  simp only [stored, NativeFrame14.Cell.value, Bind.bind, Option.bind_some] at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, freed, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact ⟨drop_head exactly freed, rfl, rfl, rfl⟩

private theorem cleanup {cap f out locals r remaining first second kept}
    (updated : Updated f (second.owner :: first.owner :: kept) out)
    (fst : locals (f.base+34) = .initialized first)
    (snd : locals (f.base+53) = .initialized second)
    (ran : NativeClassCleanup14.range cap f out locals = some (r, remaining)) :
    Updated f kept r := by
  unfold NativeClassCleanup14.range at ran
  split at ran
  · obtain ⟨⟨mid, rest⟩, dropSecond, dropFirst⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨one, owner, stack, frame⟩ := aggregate
      (updated.exact.perm (List.Perm.swap second.owner out.owner (first.owner :: kept))) snd dropSecond
    rw [← owner] at one
    have ready : rest (f.base+34) = .initialized first := by simp [frame, setCell, fst]
    obtain ⟨final, rOwner, rStack, _⟩ := aggregate
      (one.perm (List.Perm.swap first.owner mid.owner kept)) ready dropFirst
    exact ⟨by simpa only [rOwner] using final, by rw [rStack, stack, rOwner, owner, updated.slot]⟩
  · contradiction

theorem range {meter cursor cap f s locals limit lo hi a b u p kept out rest}
    (exactly : Exact u.owners (p :: kept))
    (left : (s (f.base+9)).value = some (.owned p))
    (ran : (NativeClassRange14.run meter cursor cap f s locals limit lo hi a b u p kept).output =
      .ok (some (out, rest))) : Updated f kept out := by
  unfold NativeClassRange14.run at ran
  split at ran
  · cases ran
  · rename_i operands placed
    obtain ⟨census, second, first⟩ := endpoints exactly placed
    split at ran
    · cases ran
    · unfold NativeRangeFinish14.paid at ran
      obtain ⟨_, merged, cleared⟩ := NativeClassOutcome14.normal ran
      exact cleanup (range_union census left merged) first second (lift_output cleared)

theorem advanced {meter cursor cap f w x kept out}
    (exactly : Exact w.heap.owners (w.owner :: kept))
    (left : (w.stack (f.base+9)).value = some (.owned w.owner))
    (ran : (NativeClassStep14.advance meter cursor cap f w x kept).output = .ok (some out)) :
    Exact out.heap.owners (out.owner :: kept) ∧
      out.stack (f.base+9) = .initialized (.owned out.owner) := by
  unfold NativeClassStep14.advance at ran
  split at ran
  · cases ran
  · cases x with
    | unit tok words =>
      obtain ⟨_, done, returned⟩ := NativeClassOutcome14.normal ran
      cases returned
      have step := item exactly left done
      exact ⟨step.exact, step.slot⟩
    | range l r lo hi a b =>
      obtain ⟨⟨_, _⟩, done, returned⟩ := NativeClassOutcome14.normal ran
      cases returned
      have step := range exactly left done
      exact ⟨step.exact, step.slot⟩

end RegexRel.SourceMatch.Trust.NativeClassCensusStep14
