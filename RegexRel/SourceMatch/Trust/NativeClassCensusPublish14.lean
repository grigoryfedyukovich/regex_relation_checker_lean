module

public import RegexRel.SourceMatch.Trust.NativeClassCensusReplay14
public import RegexRel.SourceMatch.Trust.NativeCensusDotReturn14
public import RegexRel.SourceMatch.Trust.NativeClassPaid14

/-! A completed class publication adds the alphabet domain and the result
reservation, changes the result epoch in place, and retires the temporary
domain. The caller then drops the original accumulator. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassCensusPublish14

open NativeCensusRegistry14 (Exact)
open NativeLoan14 (Place)
open NativeClassCensusUpdate14 (drop_head)
open NativeClassCensusReplay14 (Complete)
open NativeAlphabetReturn14 (resultPlace)

private theorem walked_gates {fails stack cuts k} {a : α}
    (ran : (Journal.walk fails stack cuts k).output = .ok (some a)) :
    (k ()).output = .ok (some a) := by
  induction cuts with
  | nil => exact ran
  | cons x xs ih =>
    rw [Journal.walk, Journal.issue] at ran
    split at ran
    · contradiction
    · exact ih ran

private theorem lift_output {x : Option α} {a : α}
    (ran : (MirPaid14.lift x).output = .ok (some a)) : x = some a :=
  Except.ok.inj ran

private theorem held {s raw mode index clip args kept}
    (exactly : Exact s.owners (raw :: kept))
    (ran : NativeAlphabetHeld14.prepare s raw mode index clip = some args) :
    Exact args.state.owners (args.domain :: raw :: kept) := by
  unfold NativeAlphabetHeld14.prepare at ran
  obtain ⟨⟨_, _⟩, borrowed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _⟩, constructed, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_, _, _⟩, loaned, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have borrowedCensus := (NativeCensusRegistry14.borrowed exactly borrowed).1
  have made := (NativeCensusDotInput14.domain borrowedCensus constructed).1
  exact (NativeCensusDotInput14.borrowed_local made loaned).1

private theorem checked_new {bytes m declared header data capacity items p out after places}
    (exactly : Exact m places)
    (ran : NativeHeapGuard14.checkedAllocatePublish bytes m declared header data capacity items =
      some (p, out, after)) : Exact after (p :: places) := by
  obtain ⟨_, allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨_, _⟩, step, rest⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  exact (NativeCensusRegistry14.allocated exactly step).1

private theorem prepared {clip s frame kept index bank p places}
    (exactly : Exact s.owners places)
    (ran : NativeAlphabetGrowth14.prepare clip s frame kept index bank = some p) :
    Exact p.memory (p.result :: places) := by
  unfold NativeAlphabetGrowth14.prepare at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_, _, _⟩, allocated, same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    exact checked_new exactly allocated
  · contradiction

private theorem published {p grown out kept}
    (exactly : Exact p.memory (p.result :: kept))
    (ran : NativeAlphabetReturn14.publish p grown = some out) :
    Exact out (resultPlace p grown :: kept) := by
  unfold NativeAlphabetReturn14.publish at ran
  obtain ⟨a, located, ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · cases ran
    have identity := congrArg Place.id (NativeLoan14.locate_sound located).2
    change a.id = p.result.id at identity
    have identified :
        NativeLoan14.place p.result.address
          {a with epoch := (resultPlace p grown).epoch, payload := some grown.slot.region} =
          resultPlace p grown := by
      simp [NativeLoan14.place, resultPlace, identity]
    have updated := exactly.update (NativeLoan14.store_here ..) identified
      (fun _ away => NativeLoan14.store_elsewhere _ _ _ _ away)
    rwa [exactly.without_head] at updated
  · contradiction

private theorem finished {clip args p grown out raw kept}
    (exactly : Exact p.memory (p.result :: args.domain :: raw :: kept))
    (ran : NativeAlphabetReturn14.finish clip args p grown = some out) :
    Exact out.state.owners (out.result :: raw :: kept) := by
  unfold NativeAlphabetReturn14.finish at ran
  obtain ⟨_, publication, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨frame, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  have census := published exactly publication
  cases cell : (frame (NativeDomainOwners14.domainLocal clip)).value with
  | none => simp [cell] at ran
  | some value =>
    cases value with
    | shared => simp [cell] at ran
    | owned domain =>
      simp only [cell, Option.bind_some, Bind.bind] at ran
      split at ran
      · rename_i identified
        obtain ⟨_, retired, ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨_, released, same⟩ := Option.bind_eq_some_iff.mp ran
        cases same
        have ordered := census.perm (List.Perm.swap args.domain (resultPlace p grown) (raw :: kept))
        rw [identified.1.symm.trans identified.2] at ordered
        exact NativeCensusRegistry14.release_exact (NativeCensusDotReturn14.retired ordered retired).1 released
      · contradiction

private theorem transfer_frame {cap f s src dst map out loc}
    (source : loc ≠ f.base+src) (destination : loc ≠ f.base+dst)
    (ran : NativeClassReturn14.transfer cap f s src dst map = some out) :
    out loc = s loc := by
  unfold NativeClassReturn14.transfer at ran
  obtain ⟨⟨_, _⟩, moved, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, installed⟩ := NativeFrame14.init_storage ran
  obtain ⟨_, _, motion⟩ := NativeFrame14.fetch_move_storage moved
  simp [installed, motion, NativeFrame14.setCell, source, destination]

private theorem class_return {cap f caller start close ret out raw kept}
    (exactly : Exact ret.state.owners (ret.result :: raw :: kept))
    (slot : caller (f.base+9) = .initialized (.owned raw))
    (ran : NativeClassReturn14.run cap f caller start close ret = some out) :
    Exact out.state.owners (ret.result :: kept) := by
  unfold NativeClassReturn14.run at ran
  by_cases block : ret.block ≠ 5
  · simp [block] at ran
  · simp only [block, ite_false, Pure.pure, Bind.bind] at ran
    obtain ⟨⟨value, _⟩, _, ran⟩ := Option.bind_eq_some_iff.mp ran
    cases value with
    | shared => contradiction
    | owned p =>
      obtain ⟨s22, initialized, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨s30, moved22, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨s29, moved30, ran⟩ := Option.bind_eq_some_iff.mp ran
      by_cases span : close+1 ≥ 2^64
      · rw [ite_eq_left span] at ran
        cases ran
      · rw [ite_eq_right span] at ran
        obtain ⟨s28, moved29, ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨s0, moved28, ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨⟨value, _⟩, fetched, ran⟩ := Option.bind_eq_some_iff.mp ran
        have at9 : s0 (f.base+9) = .initialized (.flat (.owned raw)) := by
          have change22 := (NativeFrame14.init_storage initialized).2.2
          rw [transfer_frame (by omega) (by omega) moved28,
            transfer_frame (by omega) (by omega) moved29,
            transfer_frame (by omega) (by omega) moved30,
            transfer_frame (by omega) (by omega) moved22, change22]
          simp [NativeFrame14.setCell, NativeClassReturn14.lift, slot]
        obtain ⟨_, stored, _⟩ := NativeFrame14.fetch_move_storage fetched
        rw [at9] at stored
        cases stored
        obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨_, freed, same⟩ := Option.bind_eq_some_iff.mp ran
        cases same
        exact drop_head (exactly.perm (List.Perm.swap raw ret.result kept)) freed

private theorem consumed {cap f w start close clip args p limit g out kept}
    (exactly : Exact p.memory (p.result :: args.domain :: w.owner :: kept))
    (slot : w.stack (f.base+9) = .initialized (.owned w.owner))
    (ran : NativeClassGates14.consume cap f w start close clip args p limit g = some out) :
    Exact out.out.state.owners (out.result :: kept) := by
  unfold NativeClassGates14.consume at ran
  obtain ⟨_, published, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, returned, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact class_return (finished exactly published) slot returned

theorem run {meter cursor c w start close mode clip out ops v}
    (before : Complete c ops w v) (room : NativeClassGates14.enough w v mode clip)
    (ran : (NativeClassGates14.run meter cursor c w start close mode clip).output = .ok (some out)) :
    Exact out.out.state.owners (out.result :: c.kept) := by
  have domainRoom := NativeClassPaid14.domain_room room
  obtain ⟨args, made, _⟩ := NativeAlphabetHeld14.succeeds (clip := clip) before.live.valid.loop
    before.live.valid.fence (NativeSuffix14.nextIndex_above _) (NativeSuffix14.nextIndex_positive _) domainRoom
  unfold NativeClassGates14.run at ran
  rw [NativeClassGates14.begin_exact meter cursor mode clip before.live.valid domainRoom made] at ran
  obtain ⟨actual, taken, binary⟩ := NativeClassOutcome14.normal ran
  have selected := walked_gates taken
  cases selected
  unfold NativeClassGates14.binary at binary
  rw [before.live.valid.read] at binary
  dsimp only at binary
  split at binary
  · cases binary
  · rename_i p growth
    obtain ⟨g, _, released⟩ := NativeClassOutcome14.normal binary
    unfold NativeClassGates14.release at released
    split at released
    · cases released
    · have consumedRun := lift_output (walked_gates released)
      have exactDomain := held before.heap.exact made
      have exactGrowth := prepared exactDomain growth
      exact consumed exactGrowth before.live.valid.loop.idle.owner consumedRun

end RegexRel.SourceMatch.Trust.NativeClassCensusPublish14
