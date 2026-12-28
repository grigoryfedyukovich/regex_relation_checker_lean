module

public import RegexRel.SourceMatch.Trust.NativeCensus14
public import RegexRel.SourceMatch.Trust.NativeDotGrowth14

/-! The entered dot prefix has exactly its two operand owners and one
empty result owner in addition to the caller's earlier allocations. The
actual scratch vector is created and retired before this cut. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCensusDotInput14

open NativeCensusRegistry14 (Exact without)
open NativeDomainOwners14 (State reserve make makeNewline borrowLocalFrom)
open NativeLoan14 (Place)
open NativeDotGrowth14 (Prepared)

theorem reserved {s layout fresh after places}
    (exactly : Exact s.owners places)
    (ran : reserve s layout = some (fresh, after)) :
    Exact after.owners (fresh :: places) ∧ NativeHistory14.Future s.owners after.owners := by
  unfold reserve at ran
  split at ran
  · contradiction
  · simp only [Pure.pure, Bind.bind] at ran
    obtain ⟨⟨_, _⟩, allocation, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact NativeCensusRegistry14.allocated exactly allocation

private theorem constants_free {bytes m src dst kind out after}
    (ran : NativeConstants14.run bytes m src dst kind = some (out, after)) :
    NativeLoan14.free m src.address src = some after := by
  unfold NativeConstants14.run at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · obtain ⟨_, _, normalized⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, freed⟩ :=
      NativeNormalize14.run_spec normalized
    exact freed
  · contradiction

theorem domain {s layout mode keep after result places}
    (exactly : Exact s.owners places)
    (ran : make s layout mode keep = some (after, result)) :
    Exact after.owners (result :: places) ∧ NativeHistory14.Future s.owners after.owners := by
  unfold make at ran
  obtain ⟨⟨src, scratch⟩, first, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨dst, pair⟩, second, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨⟨_, _⟩, normalized, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    obtain ⟨scratchExact, scratchHistory⟩ := reserved exactly first
    obtain ⟨pairExact, pairHistory⟩ := reserved scratchExact second
    have reordered := pairExact.perm (List.Perm.swap src result places)
    have freed := constants_free normalized
    obtain ⟨_, vacant, _, other⟩ := NativeLoan14.free_spec freed
    have final := reordered.remove vacant other
    rw [reordered.without_head] at final
    exact ⟨final, scratchHistory.trans (pairHistory.trans (NativeHistory14.freed freed))⟩
  · contradiction

theorem newline {s layout d p after places}
    (exactly : Exact s.owners places)
    (ran : makeNewline s layout d = some (after, p)) :
    Exact after.owners (p :: places) ∧ NativeHistory14.Future s.owners after.owners := by
  unfold makeNewline at ran
  split at ran
  · obtain ⟨⟨_, _⟩, allocation, ran⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      simpa only using reserved exactly allocation
    · contradiction
  · contradiction

theorem borrowed_local {s frame src dst after final ptr places}
    (exactly : Exact s.owners places)
    (ran : borrowLocalFrom s frame src dst = some (after, final, ptr)) :
    Exact after.owners places ∧ NativeHistory14.Future s.owners after.owners ∧
      NativeDomainOwners14.ownedAt frame src = some ptr.place := by
  unfold borrowLocalFrom at ran
  obtain ⟨owner, loaded, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, borrowed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨census, history⟩ := NativeCensusRegistry14.borrowed exactly borrowed
  exact ⟨census, history, (NativeDomainOwners14.borrow_owner borrowed).1.symm ▸ loaded⟩

private theorem prepare_operands {s single d after frame l p places}
    (exactly : Exact s.owners (d :: places))
    (ran : NativeEarlyDot14.prepare s single d = some (after, frame, l, p)) :
    Exact after.owners (d :: p :: places) ∧ NativeHistory14.Future s.owners after.owners ∧
      l.place = d ∧ NativeDomainOwners14.ownedAt frame 9 = some p := by
  unfold NativeEarlyDot14.prepare at ran
  obtain ⟨⟨loaned, firstFrame, _⟩, borrowed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, both, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, installed, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨loanCensus, loanHistory, receiver⟩ := borrowed_local exactly borrowed
  obtain ⟨newlineCensus, newlineHistory⟩ := newline loanCensus both
  have left : l.place = d := Option.some.inj (receiver.symm.trans (show
    NativeDomainOwners14.ownedAt (NativeEarlyDot14.start d) 3 = some d from rfl))
  have right : NativeDomainOwners14.ownedAt frame 9 = some p := by
    have changed := NativeDomainOwners14.ownLocal_frame installed
    rw [changed]
    rfl
  exact ⟨newlineCensus.perm (List.Perm.swap d p places), loanHistory.trans newlineHistory, left, right⟩

theorem arguments {s layout single mode after args l r places}
    (exactly : Exact s.owners places)
    (ran : NativeDotState14.arguments s layout single mode = some (after, args, l, r)) :
    Exact after.owners (l.place :: r.place :: places) ∧ NativeHistory14.Future s.owners after.owners := by
  unfold NativeDotState14.arguments at ran
  obtain ⟨⟨_, _⟩, made, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _, _, _⟩, prepared, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _, _⟩, borrowed, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨domainCensus, domainHistory⟩ := domain exactly made
  obtain ⟨bothCensus, bothHistory, left, rightLocal⟩ := prepare_operands domainCensus prepared
  obtain ⟨final, borrowHistory, receiver⟩ := borrowed_local bothCensus borrowed
  have right := Option.some.inj (receiver.symm.trans rightLocal)
  exact ⟨by simpa only [left, right] using final, domainHistory.trans (bothHistory.trans borrowHistory)⟩

theorem entered {s layout single mode places header bank p}
    (exactly : Exact s.owners places) (valid : NativeRegistry14.Valid s.owners)
    (ran : NativeDotGrowth14.enter s layout single mode places header bank = some p) :
    Exact p.memory (p.result :: p.leftLoan.place :: p.rightLoan.place :: places) ∧
      NativeHistory14.Future s.owners p.memory := by
  unfold NativeDotGrowth14.enter at ran
  obtain ⟨⟨_, _, _, _⟩, loaded, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, collected, _, _, _, _, _, _⟩ := NativeDotState14.collect_arguments valid loaded
  obtain ⟨both, history⟩ := arguments exactly loaded
  unfold NativeDotGrowth14.prepare at ran
  simp only [collected, Option.bind_some, Bind.bind] at ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _, _⟩, allocated, ran⟩ := Option.bind_eq_some_iff.mp ran
  split at ran
  · cases ran
    obtain ⟨result, allocatedHistory⟩ := NativeCensus14.checked_exact both allocated
    exact ⟨result, history.trans allocatedHistory⟩
  · contradiction

end RegexRel.SourceMatch.Trust.NativeCensusDotInput14
