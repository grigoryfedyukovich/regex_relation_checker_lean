module

public import RegexRel.SourceMatch.Trust.NativeSnapshotMember14

/-! Match the executor's domain snapshot with the census of the actual
borrow and scratch allocation, including the header read used by the
observer to locate the scratch Vec. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSnapshotDomain14

open NativeClassCensusReplay14 (Complete)
open NativeClassRefusalDomain14 (Cut copy_census scratch_space)
open NativeCensusRegistry14 (Exact current)
open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeSuffix14 (nextIndex header endAddress)
open NativeDotDomain14 (capacity layout mark)
open NativeAlphabetCost14 (copy run stopped)
open NativeAlphabetStart14 (Result)
open NativeClassRefusalCapture14 (Snapshot domain)
open NativeSnapshotMember14 (Census)

private theorem copy_address {s : State} {mode index out src}
    (ran : copy s mode index = some (out, src)) : src.address = header index := by
  unfold copy at ran
  obtain ⟨⟨_, _⟩, reserved, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have place := (NativeDomainOwners14.reserve_spec reserved).2.1
  exact congrArg Place.address place

theorem denied {m cursor w mode clip out halt c ops v}
    (before : Complete c ops w v) (room : mark mode (nextIndex w.limit) ≤ 2^64)
    (ran : NativeAlphabetStart14.run m cursor w mode clip = some out)
    (failure : out.journal.output = .error halt) :
    ∃ snapshot : Snapshot, domain w c mode out = some snapshot ∧ Census snapshot ∧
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
      exact ⟨⟨s,w.owner :: c.kept,w.limit⟩,rfl,census,.copyDenied rfl rfl early census,
        borrowed.place,borrowed.live⟩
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
            have srcAddress := copy_address copied
            have present := (full.exact.census src).mp (by simp)
            rw [srcAddress] at present
            exact ⟨⟨scratch,src :: w.owner :: c.kept,endAddress (nextIndex w.limit) (capacity mode)⟩,
              by simp [domain, stopped, MirPaidClassPublish14.request, present], full, .reserveDenied src count rfl rfl short measured full,
              borrowed.place,borrowed.live.memory memory⟩
          · cases finished : NativeAlphabetCost14.finish scratch src mode (nextIndex w.limit) <;>
              simp [cost, run, early, copied, measured, short, finished, MirPaid14.lift,
                MirPaid14.pure, Journal.Receipt.pure, Journal.Receipt.prepend] at halted

end RegexRel.SourceMatch.Trust.NativeSnapshotDomain14
