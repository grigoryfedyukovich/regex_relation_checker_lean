module

public import RegexRel.SourceMatch.Trust.NativeCoexistClassSeries14
public import RegexRel.SourceMatch.Trust.NativeCoexistGrowth14
public import RegexRel.SourceMatch.Trust.NativeCoexistDomain14
public import RegexRel.SourceMatch.Trust.NativeJointPrefix14
public import RegexRel.SourceMatch.Trust.NativeClassPaid14

/-! Class publication allocates and grows only suffix reservations,
then clears the just-created domain and the active class accumulator.
The published owner is entirely beyond the old caller frontier. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistClassPublishSuffix14

open NativeCoexist14 (Keeps)
open NativeCoexistClassSuffix14 (Owner)
open NativeJointPrefix14 (High)
open NativeDomainOwners14 (State)
open NativeNormalize14 (registered)
open NativeSuffix14 (header data nextIndex)
open NativeClassGates14 (index enough)
open NativeCoexistUnion14 (lift_output)
open NativeClassExit14 (Live)

private theorem unprotect {s after : State} {p d : NativeLoan14.Place} {mode : Alphabet} {index : Nat}
    (built : NativeDomainOwners14.make s (NativeDotDomain14.layout mode index) mode (some p) = some (after,d)) :
    NativeDomainOwners14.make s (NativeDotDomain14.layout mode index) mode none = some (after,d) := by
  unfold NativeDomainOwners14.make at built ⊢
  obtain ⟨⟨_,_⟩,first,built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨⟨_,_⟩,second,built⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at built
  split at built
  · simpa [first,second,Option.all] using built
  · contradiction

theorem held_frame {cut s p mode index clip args}
    (high : High cut s.owners) (above : cut ≤ header index)
    (ran : NativeAlphabetHeld14.prepare s p mode index clip = some args) :
    Keeps cut s.bytes args.state.bytes ∧ High cut args.state.owners := by
  unfold NativeAlphabetHeld14.prepare at ran
  obtain ⟨⟨_,owners⟩,borrowed,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,d⟩,built,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,borrowedDomain,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have mid : High cut owners := by
    unfold High at *
    rw [(NativeLiveUnion14.loan_view borrowed).2.1]
    exact high
  obtain ⟨_,_,trace⟩ := NativeAlphabetCost14.staged (unprotect built)
  obtain ⟨frame,post⟩ := NativeJointPrefix14.staged mid above trace
  rw [(NativeDomainOwners14.borrowLocalFrom_spec borrowedDomain).2.2.2]
  exact ⟨frame,NativeJointPrefix14.borrowed post borrowedDomain⟩

theorem growth_frame {cut clip} {s : State} {frame kept index upper p}
    (above : cut ≤ header index)
    (ran : NativeAlphabetGrowth14.prepare clip s frame kept index
      (NativeGrowSuffix14.plan (data index) upper 0) = some p) :
    Keeps cut s.bytes p.growth.bytes ∧ Owner cut p.memory p.result ∧ NativeCoexistGrowth14.Above cut p.growth := by
  unfold NativeAlphabetGrowth14.prepare at ran
  obtain ⟨⟨_,_⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_,_⟩,allocated,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    have high : cut ≤ data index := above.trans (by unfold data; omega)
    obtain ⟨frame,owner⟩ := NativeCoexistClassSuffix14.checked above (fun _ => high) allocated
    exact ⟨frame,owner,⟨owner.header,high,fun _ listed => high.trans (NativeGrowSuffix14.plan_floor listed)⟩⟩
  · contradiction

private theorem accepted_gate {α : Type} {fails stack cuts} {a b : α}
    (ran : (Journal.walk fails stack cuts (fun _ => MirPaid14.pure a)).output = .ok (some b)) :
    b = a := by
  induction cuts with
  | nil => exact (Option.some.inj (Except.ok.inj ran)).symm
  | cons cut rest ih =>
    rw [Journal.walk,Journal.issue] at ran
    split at ran
    · contradiction
    · exact ih ran

private theorem terminal_consumed {m cursor cap f w start close clip args p frontier capacity g d}
    (ran : (NativeClassGates14.release m cursor cap f w start close clip args p frontier capacity g).output =
      .ok (some d)) :
    NativeClassGates14.consume cap f w start close clip args p frontier g = some d := by
  unfold NativeClassGates14.release at ran
  split at ran
  · cases ran
  · have issued {cuts} (ran : (Journal.walk m.fails m.parents cuts
        (fun _ => MirPaid14.lift (NativeClassGates14.consume cap f w start close clip args p frontier g))).output =
          .ok (some d)) :
      NativeClassGates14.consume cap f w start close clip args p frontier g = some d := by
      induction cuts with
      | nil => exact lift_output ran
      | cons cut cuts ih =>
        rw [Journal.walk,Journal.issue] at ran
        split at ran
        · contradiction
        · exact ih ran
    exact issued ran

theorem completed {cut} {c : NativeClassReplay14.Caller} {ops w v} {m cursor start close mode clip d}
    (live : Live c ops w v) (high : High cut w.heap.owners) (active : Owner cut w.heap.owners w.owner)
    (enclosed : cut ≤ w.limit)
    (locals : NativeClassReturn14.Locals c.cap c.f w.stack w.owner)
    (endpoint : close+1 < 2^64) (room : enough w v mode clip)
    (ran : (NativeClassGates14.run m cursor c w start close mode clip).output = .ok (some d)) :
    Keeps cut w.heap.bytes d.out.state.bytes ∧ Owner cut d.out.state.owners d.result := by
  let domainIndex := nextIndex w.limit
  let resultIndex := index w mode
  have domainRoom := NativeClassPaid14.domain_room room
  have domainAbove := NativeSuffix14.nextIndex_above w.limit
  obtain ⟨args,made,held⟩ := NativeAlphabetHeld14.succeeds (clip := clip) live.valid.loop live.valid.fence
    domainAbove (NativeSuffix14.nextIndex_positive _) domainRoom
  obtain ⟨domainFrame,domainHigh⟩ := held_frame high (enclosed.trans domainAbove) made
  have domainHead : cut ≤ args.domain.address := by
    rw [held.place]
    change cut ≤ header (NativeDotDomain14.destIndex mode domainIndex)
    rw [NativeDotDomain14.consecutive]
    have floor : cut ≤ header domainIndex := enclosed.trans domainAbove
    unfold NativeSuffix14.endAddress data
    omega
  have resultAbove : NativeDotDomain14.mark mode domainIndex ≤ header resultIndex :=
    NativeSuffix14.nextIndex_above _
  have resultHead := NativeCoexistDomain14.bank_start enclosed mode
  obtain ⟨p,prepared,entered⟩ := NativeAlphabetGrowthEntry14.enter held
    (NativeClassExit14.contents live).1 resultAbove (NativeSuffix14.nextIndex_positive _) room
  obtain ⟨reserved,resultOwner,bank⟩ := growth_frame resultHead prepared
  let amount := NativeAlphabetTyped14.funds clip mode v.words
  have paid := NativeAlphabetTyped14.numeric_funded entered (Nat.le_refl _)
  obtain ⟨full,fullRan,trace⟩ := NativeAlphabetJournal14.exact m cursor entered.admitted
  have same : full = (p.pay clip amount).state :=
    Option.some.inj (fullRan.symm.trans (NativePaidGrowth14.fold_success paid))
  obtain ⟨ret,retRun,retEffect,preserved⟩ := NativeAlphabetReturnHeap14.returns
    live.valid.loop.heap live.valid.loop.distinct made held entered prepared resultAbove paid
  have rearrange : ∀ q, q ∈ w.owner :: ret.result :: c.kept → q ∈ ret.result :: w.owner :: c.kept := by
    simp [or_left_comm]
  have fresh : w.owner ∉ ret.result :: c.kept := by
    have ne : ret.result ≠ w.owner := fun eq => preserved.fresh (List.mem_cons.mpr (.inl eq))
    simpa only [List.mem_cons,not_or] using And.intro (Ne.symm ne) live.valid.loop.distinct
  obtain ⟨out,returned,post⟩ := NativeClassReturn14.succeeds (start := start) locals retEffect.frame.1
    retEffect.block endpoint preserved.rawOwned (NativeClassEntry14.restrict preserved.heap rearrange) fresh
  have delivered : NativeClassGates14.consume c.cap c.f w start close clip args p
      (NativeClassDeliver14.mark clip mode v.words resultIndex) full =
      some ⟨out,ret.result,NativeClassDeliver14.mark clip mode v.words resultIndex⟩ := by
    rw [same,NativeClassGates14.consume_exact paid]
    simp [NativeClassDeliver14.deliver,retRun,returned]
  unfold NativeClassGates14.run at ran
  obtain ⟨actualArgs,argRun,ran⟩ := NativeClassOutcome14.normal ran
  rw [NativeClassGates14.begin_exact (c := c) m cursor mode clip live.valid domainRoom made] at argRun
  have actual : actualArgs = args := accepted_gate argRun
  subst actualArgs
  have actualPrepared : NativeAlphabetGrowth14.prepare clip args.state args.frame c.kept (index w mode)
      (NativeGrowSuffix14.plan (data (index w mode)) (NativeAlphabetGrowthEntry14.bound clip mode v.words) 0) = some p :=
    prepared
  simp only [NativeClassGates14.binary,live.valid.read,actualPrepared] at ran
  obtain ⟨grown,grew,released⟩ := NativeClassOutcome14.normal ran
  have final : grown = full := by
    rw [trace.journal] at grew
    exact accepted_gate grew
  subst grown
  have dEq := Option.some.inj (delivered.symm.trans (terminal_consumed released))
  cases dEq
  obtain ⟨recent,physical,_⟩ := NativeCoexistGrowth14.run bank (meter := m) (cursor := cursor) (clip := clip)
  have current : (NativeAlphabetJournal14.run m cursor clip p).state = full := by
    have projected : (NativeAlphabetJournal14.run m cursor clip p).journal.output = .ok (some full) := by
      -- The actual successful growth receipt selected this final state.
      simpa only using grew
    exact ((NativeCoexistGrowth14.run bank).2.2 full projected).symm
  rw [current] at recent physical
  have resultRead : registered ret.state.owners ret.result = some (p.pay clip amount).state.slot.region :=
    retEffect.registered
  have resultHigh : Owner cut ret.state.owners ret.result := by
    apply Owner.known _ (fun _ => same ▸ physical.payload) resultRead
    rw [retEffect.result]
    exact resultOwner.header
  have finalOwner := resultHigh.frame (post.allocations ret.result (by simp))
  have argsRegion : registered args.state.owners args.domain =
      some (NativeAlphabetReturn14.domainRegion clip p) := by
    have l := NativeCoexistGrowth14.receiver_region entered.admitted.ready.leftResolved
    have r := NativeCoexistGrowth14.receiver_region entered.admitted.ready.rightResolved
    have geometry := NativeAlphabetReturn14.slot_addresses entered.admitted.ready
    have reserve := (NativeAlphabetReturn14.reservation prepared).2.2
    have left := (NativeHeapGuard14.registered_frame (reserve p.left.place.address geometry.2.1)).symm.trans l
    have right := (NativeHeapGuard14.registered_frame (reserve p.right.place.address geometry.2.2)).symm.trans r
    cases clip
    · simpa [entered.left,NativeAlphabetHeld14.Arguments.left,held.domainPlace,NativeAlphabetReturn14.domainRegion] using left
    · simpa [entered.right,NativeAlphabetHeld14.Arguments.right,held.domainPlace,NativeAlphabetReturn14.domainRegion] using right
  have clearDomain : Keeps cut full.bytes ret.state.bytes := by
    rw [retEffect.bytes,← same]
    exact (Owner.known domainHead (domainHigh args.domain _ domainHead argsRegion) argsRegion).clear argsRegion
  obtain ⟨raw,reg,_,cleared⟩ := post.cleared
  have rawOwner : Owner cut ret.state.owners w.owner :=
    ⟨active.header,fun r registered => active.payload r ((preserved.regions w.owner (by simp)).symm.trans registered)⟩
  have clearAccumulator : Keeps cut ret.state.bytes out.state.bytes := by
    rw [cleared]
    exact rawOwner.clear reg
  exact ⟨((((domainFrame.trans reserved).trans recent).trans clearDomain).trans clearAccumulator),finalOwner⟩

end RegexRel.SourceMatch.Trust.NativeCoexistClassPublishSuffix14
