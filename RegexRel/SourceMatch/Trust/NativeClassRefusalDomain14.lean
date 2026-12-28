module

public import RegexRel.SourceMatch.Trust.NativeClassCensus14

/-! The domain preparation already returns its physical state on either
refusal. Recover its complete registry by following the original borrow
and the possible scratch copy. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRefusalDomain14

open NativeClassCensusReplay14 (Complete)
open NativeCensusRegistry14 (Exact)
open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeSuffix14 (Space nextIndex header data endAddress)
open NativeDotDomain14 (capacity layout mark)
open NativeAlphabetCost14 (copy run stopped)
open NativeAlphabetStart14 (Result)

theorem copy_census {s : State} {places limit index mode out src}
    (given : NativeCensus14.Valid s.bytes s.owners places limit)
    (room : Space limit index (capacity mode))
    (ran : copy s mode index = some (out, src)) :
    NativeCensus14.Valid out.bytes out.owners (src :: places) (endAddress index (capacity mode)) := by
  unfold copy at ran
  obtain ⟨⟨p, reserved⟩, allocated, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨items, initialized, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨bytes, published, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have alloc : NativeLoan14.allocate s.owners (header index)
      (NativeHeapGuard14.fresh s.owners (data index) (capacity mode)) = some (src, reserved.owners) := by
    unfold NativeDomainOwners14.reserve at allocated
    split at allocated
    · contradiction
    · obtain ⟨⟨_, _⟩, issued, same⟩ := Option.bind_eq_some_iff.mp allocated
      cases same
      exact issued
  have before := (NativeDomainOwners14.reserve_spec allocated).1
  have encoded : NativeSet14.publish s.bytes (NativeHeapGuard14.fresh s.owners (data index) (capacity mode))
      (NativeNormalize14.view src) items = some bytes := by
    simpa [layout, NativeDotDomain14.storage, NativeDomainOwners14.Storage.region,
      NativeHeapGuard14.fresh, before] using published
  have fits := NativeSuffix14.fence_fits (capacity := capacity mode) given.fence room.above
  have checked : NativeHeapGuard14.checkedAllocatePublish s.bytes s.owners places (header index)
      (data index) (capacity mode) items = some (src, bytes, reserved.owners) := by
    simp [NativeHeapGuard14.checkedAllocatePublish, NativeHeapGuard14.fitsCheck_iff.mpr fits,
      NativeHeapGuard14.allocatePublish, alloc, encoded]
  exact (NativeCensus14.allocate_fence given room checked).1

theorem scratch_space {limit mode} (room : mark mode (nextIndex limit) ≤ 2^64) :
    Space limit (nextIndex limit) (capacity mode) := by
  have size : capacity mode ≤ 2 := by cases mode <;> decide
  have total : endAddress (nextIndex limit) (capacity mode) ≤ 2^64 := by
    unfold mark endAddress data header NativeDotDomain14.destIndex at room
    unfold endAddress data header
    omega
  exact Space.of_positive_capacity (NativeSuffix14.nextIndex_above _)
    (NativeSuffix14.nextIndex_positive _) (NativeDotDomain14.capacity_positive _) total (by omega)

inductive Cut (m : MirPaid14.Meter) (cursor : Nat) (w : NativeClassStep14.Machine)
    (mode : Alphabet) (kept : List Place) (out : Result) (halt : Journal.Halt) : Prop where
  | copyDenied
      (recorded : out.journal = ⟨[], .error halt⟩)
      (reason : halt = ⟨MirPaidClassPublish14.request cursor .copyDomain (out.rawCapacity + capacity mode),
        .publish cursor :: m.parents⟩)
      (short : m.bytes < 8 * (out.rawCapacity + capacity mode))
      (census : NativeCensus14.Valid out.state.bytes out.state.owners (w.owner :: kept) w.limit)
  | reserveDenied (src : Place) (count : Nat)
      (recorded : out.journal = ⟨NativeAlphabetCost14.copySort cursor out.rawCapacity (capacity mode), .error halt⟩)
      (reason : halt = ⟨MirPaidClassPublish14.request cursor .reserveDomain
        (out.rawCapacity + capacity mode + count), .publish cursor :: m.parents⟩)
      (short : m.bytes < 8 * (out.rawCapacity + capacity mode + count))
      (copied : NativeAlphabetCost14.measure out.state src = some count)
      (census : NativeCensus14.Valid out.state.bytes out.state.owners
        (src :: w.owner :: kept) (endAddress (nextIndex w.limit) (capacity mode)))

theorem denied {m cursor w mode clip out halt c ops v}
    (before : Complete c ops w v) (room : mark mode (nextIndex w.limit) ≤ 2^64)
    (ran : NativeAlphabetStart14.run m cursor w mode clip = some out)
    (failure : out.journal.output = .error halt) :
    Cut m cursor w mode c.kept out halt ∧
      out.accLoan.place = w.owner ∧ NativeFrameGuard14.LiveShared out.state.owners out.accLoan := by
  obtain ⟨ptr, after, issued, borrowed⟩ := NativeAlphabetHeld14.borrow_owned before.live.valid.loop.owner
    before.heap.heap before.heap.fence (by simp)
  have census : NativeCensus14.Valid w.heap.bytes after (w.owner :: c.kept) w.limit :=
    ⟨borrowed.heap, borrowed.fence, (NativeCensusRegistry14.borrowed before.heap.exact issued).1⟩
  unfold NativeAlphabetStart14.run at ran
  simp only [issued, Bind.bind, Option.bind_some] at ran
  obtain ⟨cost, costRun, ran⟩ := Option.bind_eq_some_iff.mp ran
  unfold NativeAlphabetCost14.runBorrowed at costRun
  obtain ⟨region, reg, costRun⟩ := Option.bind_eq_some_iff.mp costRun
  obtain ⟨items, read, same⟩ := Option.bind_eq_some_iff.mp costRun
  cases same
  let s : State := ⟨w.heap.bytes, after⟩
  let cost := run m cursor region.capacity s mode (nextIndex w.limit)
  change (match cost.journal.output with
    | .error f => some ⟨cost.state, ptr, items.length, region.capacity, ⟨cost.journal.admitted,.error f⟩⟩
    | .ok none => some ⟨cost.state, ptr, items.length, region.capacity, ⟨cost.journal.admitted,.ok none⟩⟩
    | .ok (some d) => (NativeAlphabetStart14.finish cost.state d ptr clip).bind fun args =>
      some ⟨args.state, ptr, items.length, region.capacity, ⟨cost.journal.admitted,.ok (some args)⟩⟩) =
    some out at ran
  cases halted : cost.journal.output with
  | ok result =>
    rw [halted] at ran
    cases result with
    | none => cases ran; cases failure
    | some p =>
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ran
      cases eq
      cases failure
  | error cause =>
    rw [halted] at ran
    cases ran
    cases failure
    by_cases early : m.bytes < 8 * (region.capacity + capacity mode)
    · have execution := NativeAlphabetCost14.copy_denied m cursor region.capacity s mode
        (nextIndex w.limit) early
      change cost = _ at execution
      rw [execution] at halted ⊢
      cases halted
      exact ⟨.copyDenied rfl rfl early census, borrowed.place, borrowed.live⟩
    · cases copied : copy s mode (nextIndex w.limit) with
      | none => simp [cost, run, early, copied, MirPaid14.lift, Journal.Receipt.pure, Journal.Receipt.prepend] at halted
      | some pair =>
        obtain ⟨scratch, src⟩ := pair
        cases measured : NativeAlphabetCost14.measure scratch src with
        | none => simp [cost, run, early, copied, measured, MirPaid14.lift, Journal.Receipt.pure, Journal.Receipt.prepend] at halted
        | some count =>
          by_cases short : m.bytes < 8 * (region.capacity + capacity mode + count)
          · have execution : cost = stopped m cursor (NativeAlphabetCost14.copySort cursor region.capacity (capacity mode))
                (MirPaidClassPublish14.request cursor .reserveDomain (region.capacity + capacity mode + count)) scratch := by
              simp [cost, run, early, copied, measured, short]
            rw [execution] at halted ⊢
            cases halted
            have full := copy_census census (scratch_space room) copied
            obtain ⟨_, _, present, _⟩ := borrowed.live.locate
            have memory : scratch.owners.atAddress ptr.place.address = after.atAddress ptr.place.address := by
              unfold copy at copied
              obtain ⟨⟨_, _⟩, reserved, tail⟩ := Option.bind_eq_some_iff.mp copied
              obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
              obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
              cases eq
              exact (NativeDomainOwners14.reserve_spec reserved).2.2.2.2 _ (by simp [s, present])
            exact ⟨.reserveDenied src count rfl rfl short measured full, borrowed.place, borrowed.live.memory memory⟩
          · cases finished : NativeAlphabetCost14.finish scratch src mode (nextIndex w.limit) <;>
              simp [cost, run, early, copied, measured, short, finished, MirPaid14.lift,
                MirPaid14.pure, Journal.Receipt.pure, Journal.Receipt.prepend] at halted

end RegexRel.SourceMatch.Trust.NativeClassRefusalDomain14
