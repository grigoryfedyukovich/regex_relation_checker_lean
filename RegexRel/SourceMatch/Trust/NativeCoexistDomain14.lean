module

public import RegexRel.SourceMatch.Trust.NativeJointDomain14
public import RegexRel.SourceMatch.Trust.NativeClassGates14

/-! The class domain sequence preserves the prefix before the copy,
after the copy, and after normalization and the shared domain borrow. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistDomain14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_borrowed)
open NativeDomainOwners14 (State domainLocal localFrame)
open NativeSuffix14 (header nextIndex)
open NativeNormalize14 (registered)

theorem cost {limit meter cursor raw mode index} {s : State}
    (lower : Lower limit s.owners) (starts : limit ≤ header index) :
    let out := NativeAlphabetCost14.run meter cursor raw s mode index
    Keeps limit s.bytes out.state.bytes ∧ Lower limit out.state.owners := by
  have noChange : Keeps limit s.bytes s.bytes ∧ Lower limit s.owners :=
    ⟨Keeps.rfl _ _,lower⟩
  by_cases short : meter.bytes < 8 * (raw + NativeDotDomain14.capacity mode)
  · simpa [NativeAlphabetCost14.run,short,NativeAlphabetCost14.stopped] using noChange
  · cases copied : NativeAlphabetCost14.copy s mode index with
    | none => simpa [NativeAlphabetCost14.run,short,copied] using noChange
    | some pair =>
      obtain ⟨scratch,src⟩ := pair
      have prepared := NativeJointDomain14.copy lower starts copied
      cases measured : NativeAlphabetCost14.measure scratch src with
      | none => simpa [NativeAlphabetCost14.run,short,copied,measured] using prepared
      | some count =>
        by_cases denied : meter.bytes < 8 * (raw + NativeDotDomain14.capacity mode + count)
        · simpa [NativeAlphabetCost14.run,short,copied,measured,denied,NativeAlphabetCost14.stopped] using prepared
        · cases finished : NativeAlphabetCost14.finish scratch src mode index with
          | none => simpa [NativeAlphabetCost14.run,short,copied,measured,denied,finished] using prepared
          | some pair =>
            obtain ⟨after,d⟩ := pair
            obtain ⟨rest,afterLower⟩ := NativeJointDomain14.finish prepared.2 starts finished
            have normalized : Keeps limit s.bytes after.bytes ∧ Lower limit after.owners :=
              ⟨prepared.1.trans rest,afterLower⟩
            simpa [NativeAlphabetCost14.run,short,copied,measured,denied,finished] using normalized

private theorem borrow_initialized {m p ptr after}
    (ran : NativeLoan14.borrow m p.address p .shared = some (ptr,after)) :
    ∃ r, registered m p = some r := by
  unfold NativeLoan14.borrow at ran
  obtain ⟨a,found,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases payload : a.payload with
  | none => simp [payload] at ran
  | some r => exact ⟨r,by simp [registered,found,payload]⟩

theorem finished {limit} {s : State} {d ptr clip args}
    (lower : Lower limit s.owners)
    (ran : NativeAlphabetStart14.finish s d ptr clip = some args) :
    args.state.bytes = s.bytes ∧ Lower limit args.state.owners ∧ limit ≤ args.domain.address := by
  unfold NativeAlphabetStart14.finish at ran
  obtain ⟨owned,installed,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨operands,stored,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,ready,ran⟩ := Option.bind_eq_some_iff.mp ran
  unfold NativeDomainOwners14.borrowLocalFrom at ready
  obtain ⟨p,loaded,ready⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨⟨loan,after⟩,borrowed,ready⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨done,_,ready⟩ := Option.bind_eq_some_iff.mp ready
  cases ready
  cases ran
  have initial := NativeDomainOwners14.ownLocal_frame installed
  have intermediate := (NativeFrame14.init_storage stored).2.2
  have identified : p = d := by
    cases clip <;> simpa [NativeDomainOwners14.ownedAt,initial,intermediate,localFrame,
      domainLocal,NativeFrame14.setCell,NativeFrame14.Cell.value,eq_comm] using loaded
  subst p
  obtain ⟨r,reg⟩ := borrow_initialized borrowed
  exact ⟨rfl,lower_borrowed lower borrowed,(lower d r reg).1⟩

theorem started {limit meter cursor mode clip} {w : NativeClassStep14.Machine} {out}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : NativeAlphabetStart14.run meter cursor w mode clip = some out) :
    Keeps limit w.heap.bytes out.state.bytes ∧ Lower limit out.state.owners ∧
    ∀ args, out.journal.output = .ok (some args) →
      out.state = args.state ∧ limit ≤ args.domain.address := by
  unfold NativeAlphabetStart14.run at ran
  obtain ⟨⟨ptr,owners⟩,borrowed,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨result,borrowedRun,ran⟩ := Option.bind_eq_some_iff.mp ran
  unfold NativeAlphabetCost14.runBorrowed at borrowedRun
  obtain ⟨r,_,borrowedRun⟩ := Option.bind_eq_some_iff.mp borrowedRun
  obtain ⟨words,_,same⟩ := Option.bind_eq_some_iff.mp borrowedRun
  cases same
  have above := enclosed.trans (NativeSuffix14.nextIndex_above w.limit)
  obtain ⟨frame,post⟩ := cost (meter := meter) (cursor := cursor) (raw := r.capacity)
    (s := ⟨w.heap.bytes,owners⟩) (mode := mode) (index := nextIndex w.limit)
    (lower_borrowed lower borrowed) above
  dsimp only at ran
  split at ran
  · cases ran
    exact ⟨frame,post,fun _ no => by cases no⟩
  · cases ran
    exact ⟨frame,post,fun _ no => by cases no⟩
  · obtain ⟨args,shape,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    obtain ⟨keeps,owners,dom⟩ := finished post shape
    refine ⟨fun q below => by rw [keeps]; exact frame q below,owners,?_⟩
    intro observed result
    cases result
    exact ⟨rfl,dom⟩

theorem entered {limit meter cursor mode clip} {w : NativeClassStep14.Machine} {args}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : (NativeClassGates14.enter meter cursor w mode clip).output = .ok (some args)) :
    Keeps limit w.heap.bytes args.state.bytes ∧ Lower limit args.state.owners ∧ limit ≤ args.domain.address := by
  unfold NativeClassGates14.enter at ran
  split at ran
  · cases ran
  · rename_i out startedRun
    obtain ⟨frame,post,result⟩ := started lower enclosed startedRun
    obtain ⟨same,above⟩ := result args ran
    exact ⟨same ▸ frame,same ▸ post,above⟩

theorem bank_start {limit} {w : NativeClassStep14.Machine}
    (enclosed : limit ≤ w.limit) (mode : Alphabet) :
    limit ≤ header (NativeClassGates14.index w mode) := by
  have start := enclosed.trans (NativeSuffix14.nextIndex_above w.limit)
  have endBound := NativeSuffix14.nextIndex_above (NativeDotDomain14.mark mode (nextIndex w.limit))
  rw [NativeDotDomain14.mark_eq] at endBound
  rw [NativeClassGates14.index,NativeDotDomain14.mark_eq]
  omega

end RegexRel.SourceMatch.Trust.NativeCoexistDomain14
