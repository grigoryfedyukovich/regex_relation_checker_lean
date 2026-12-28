module

public import RegexRel.SourceMatch.Trust.NativeCoexistRange14
public import RegexRel.SourceMatch.Trust.NativeSnapshotReplay14

/-! Thread the receiver frame through the admitted class members and
through the preparation performed before a refused member charge. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistReplay14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistRange14 (mark_forward endpoint_forward index_forward)
open NativeClassReplay14 (Caller)
open NativeClassRefusalCapture14 (Snapshot)
open NativeSuffix14 (header data nextIndex endAddress)

structure Through (limit : Nat) (before : NativeDomainOwners14.State) (w : NativeClassStep14.Machine) : Prop where
  bytes : Keeps limit before.bytes w.heap.bytes
  owners : Lower limit w.heap.owners
  enclosed : limit ≤ w.limit

theorem Through.next {limit before w next}
    (initial : Through limit before w) (step : Through limit w.heap next) :
    Through limit before next :=
  ⟨initial.bytes.trans step.bytes,step.owners,step.enclosed⟩

private theorem class_boot {limit frontier cap f s bytes m out}
    (lower : Lower limit m) (enclosed : limit ≤ frontier)
    (ran : NativeClassBoot14.run cap f s bytes m (nextIndex frontier) = some out) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory ∧ limit ≤ NativeSuffix14.endAddress (nextIndex frontier) 0 := by
  unfold NativeClassBoot14.run at ran
  obtain ⟨⟨p,after⟩,allocated,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨written,published,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨stack,_,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have bound := enclosed.trans (NativeSuffix14.nextIndex_above frontier)
  have endBound : limit ≤ NativeSuffix14.endAddress (nextIndex frontier) 0 := by
    unfold NativeSuffix14.endAddress data
    omega
  have empty : NativeSet14.publish bytes (NativeConstruct14.emptyRegion (NativeClassBoot14.cell m))
      (NativeClassBoot14.constructorView m (nextIndex frontier)) [] = some written := by
    unfold NativeConstruct14.emptySet at published
    rw [MirCharsetEmptyCall14.empty_exact (NativeClassBoot14.cell m) rfl rfl] at published
    exact published
  have newLower := NativeCoexistFrames14.lower_allocated lower bound (by simp [NativeHeapGuard14.fresh]) allocated
  refine ⟨?_,newLower,endBound⟩
  intro q below
  apply NativeSet14.frame empty q
  · exact .inl (below.trans_le bound)
  · simp [NativeConstruct14.emptyRegion]; omega

theorem init {limit} {c : Caller} {r}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (ran : NativeClassBoot14.run c.cap c.f c.s c.u.bytes c.u.owners (nextIndex c.limit) = some r) :
    Through limit c.u (NativeClassSeries14.initial c.limit r c.locals) := by
  obtain ⟨bytes,owners,bound⟩ := class_boot lower enclosed ran
  exact ⟨bytes,owners,bound⟩

private theorem range_forward (frontier : Nat) : frontier ≤ NativeClassRange14.mark frontier :=
  (endpoint_forward frontier).trans (NativeClassRange14.above frontier)

private theorem member_forward (frontier : Nat) (old : MirPaidClassUnion14.State) (x : NativeClassStep14.Member) :
    frontier ≤ x.after frontier old := by
  have first : frontier ≤ x.before frontier := by
    cases x with
    | unit tok words => exact mark_forward frontier _
    | range => exact range_forward frontier
  exact first.trans (mark_forward (x.before frontier) _)

theorem step {limit meter cursor cap f} {w : NativeClassStep14.Machine} {x kept out}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : (NativeClassStep14.advance meter cursor cap f w x kept).output = .ok (some out)) :
    Through limit w.heap out := by
  unfold NativeClassStep14.advance at ran
  split at ran
  · cases ran
  · rename_i old read
    cases x with
    | unit tok words =>
      obtain ⟨_,updated,returned⟩ := NativeClassOutcome14.normal ran
      cases returned
      obtain ⟨frame,owners⟩ := NativeCoexistUnion14.item lower enclosed updated
      exact ⟨frame,owners,enclosed.trans (member_forward w.limit old _)⟩
    | range l r lo hi a b =>
      obtain ⟨⟨_,_⟩,updated,returned⟩ := NativeClassOutcome14.normal ran
      cases returned
      obtain ⟨frame,owners⟩ := NativeCoexistRange14.range lower enclosed updated
      exact ⟨frame,owners,enclosed.trans (member_forward w.limit old _)⟩

theorem journal {limit before meter cursor cap f kept ops w out}
    (initial : Through limit before w)
    (ran : (NativeClassJournal14.run meter cursor cap f kept ops w).output = .ok (some out)) :
    Through limit before out := by
  induction ops generalizing w with
  | nil => cases ran; exact initial
  | cons x xs ih =>
    rw [NativeClassJournal14.run] at ran
    obtain ⟨middle,first,rest⟩ := NativeClassOutcome14.normal ran
    exact ih (initial.next (step initial.owners initial.enclosed first)) rest

theorem accepted {limit meter cursor} {c : Caller} {ops out}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (ran : (NativeClassExit14.prefixRun meter cursor c ops).output = .ok (some out)) :
    Through limit c.u out := by
  unfold NativeClassExit14.prefixRun NativeClassSeries14.run at ran
  split at ran
  · rename_i boot started
    exact journal (init lower enclosed started) ran
  · cases ran

theorem replayed {raw manifest} {limit : Nat} {im : NativeClassReplay14.Image raw manifest}
    {a r start fuel owner seen cell m} {c : Caller} {out}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (ran : (NativeClassReplay14.execute im a r start fuel owner seen cell m c).output =
      .ok (some out)) :
    Through limit c.u out.machine := by
  unfold NativeClassReplay14.execute at ran
  split at ran
  · cases ran
  · rename_i boot started
    rw [NativeClassWalk14.interleave] at ran
    obtain ⟨_,prior,tail⟩ := NativeClassOutcome14.normal ran
    cases tail
    exact journal (init lower enclosed started) prior

theorem captured_member {limit} {w : NativeClassStep14.Machine} {c x snap}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : NativeClassRefusalCapture14.member c w x = some snap) :
    Keeps limit w.heap.bytes snap.state.bytes ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  cases x with
  | unit token words =>
    unfold NativeClassRefusalCapture14.member at ran
    obtain ⟨⟨_,_,_⟩,ready,same⟩ := Option.bind_eq_some_iff.mp ran
    cases same
    obtain ⟨frame,post⟩ := NativeCoexistUnion14.prepared_item lower enclosed ready
    exact ⟨frame,post,enclosed.trans (mark_forward w.limit _)⟩
  | range l r lo hi a b =>
    unfold NativeClassRefusalCapture14.member at ran
    obtain ⟨_,endpoints,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,ordered,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨⟨_,_⟩,made,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨value,_,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases value with
    | shared => contradiction
    | owned p =>
      cases ran
      obtain ⟨before,placed⟩ := NativeCoexistRange14.endpoints lower enclosed endpoints
      obtain ⟨frame,post⟩ := NativeCoexistRange14.prepared placed (enclosed.trans (index_forward _)) made
      exact ⟨before.trans frame,post,enclosed.trans (range_forward w.limit)⟩

theorem gate {limit} {w : NativeClassStep14.Machine} {c x cut}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (atGate : NativeClassRefusalMember14.AtGate c w x cut) :
    Keeps limit w.heap.bytes cut.state.bytes ∧ Lower limit cut.state.owners := by
  cases x with
  | unit token words =>
    exact NativeCoexistUnion14.prepared_item lower enclosed atGate.1
  | range l r lo hi a b =>
    obtain ⟨_,_,_,placed,_,made,_,_,_,_⟩ := atGate
    obtain ⟨before,placedOwners⟩ := NativeCoexistRange14.endpoints lower enclosed placed
    obtain ⟨frame,post⟩ := NativeCoexistRange14.prepared placedOwners (enclosed.trans (index_forward _)) made
    exact ⟨before.trans frame,post⟩

theorem denied {raw manifest} {limit : Nat} {im : NativeClassReplay14.Image raw manifest}
    {a r start fuel owner cell m} {c : Caller} {halt}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (ready : NativeClassReplay14.Ready c) (exactly : NativeCensusRegistry14.Exact c.u.owners c.kept)
    (space : NativeClassReplay14.fits im a r start fuel owner false cell c)
    (ran : (NativeClassReplay14.execute im a r start fuel owner false cell m c).output = .error halt) :
    ∃ snap : Snapshot, (NativeClassRefusalCapture14.replay im a r start fuel owner cell m c).live = some snap ∧
      NativeSnapshotMember14.Census snap ∧ Keeps limit c.u.bytes snap.state.bytes ∧
      Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  obtain ⟨pre,x,rest,paid,w,_,prior,_,cut,atGate,valid,observed,_⟩ :=
    NativeSnapshotReplay14.denied ready exactly space ran
  have fromPrefix := accepted lower enclosed (congrArg Journal.Receipt.output prior)
  obtain ⟨frame,post⟩ := gate fromPrefix.owners fromPrefix.enclosed atGate
  have member : cut.owner ∈ (NativeSnapshotMember14.snapshot cut).places := by
    simp [NativeSnapshotMember14.snapshot]
  obtain ⟨region,_,reg,_⟩ := valid.1.heap.live cut.owner member
  have high := (valid.1.fence.bounds cut.owner member region reg).1
  have bound := (post cut.owner region reg).1.trans ((Nat.le_add_right _ 24).trans high)
  exact ⟨NativeSnapshotMember14.snapshot cut,observed,valid.1,fromPrefix.bytes.trans frame,post,bound⟩

theorem members {limit meter cursor c ops} {w : NativeClassStep14.Machine} {snap}
    (lower : Lower limit w.heap.owners) (enclosed : limit ≤ w.limit)
    (ran : (NativeClassRefusalCapture14.members meter cursor c ops w).live = some snap) :
    Keeps limit w.heap.bytes snap.state.bytes ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  induction ops generalizing w with
  | nil => cases ran
  | cons x xs ih =>
    let one := NativeClassStep14.advance meter cursor c.cap c.f w x c.kept
    cases outcome : one.output with
    | error halt =>
      have captured : NativeClassRefusalCapture14.member c w x = some snap := by
        simpa only [NativeClassRefusalCapture14.members, NativeClassRefusalCapture14.bind,
          ← show one = NativeClassStep14.advance meter cursor c.cap c.f w x c.kept from rfl, outcome] using ran
      exact captured_member lower enclosed captured
    | ok result =>
      cases result with
      | none =>
        simp only [NativeClassRefusalCapture14.members, NativeClassRefusalCapture14.bind,
          ← show one = NativeClassStep14.advance meter cursor c.cap c.f w x c.kept from rfl, outcome] at ran
        cases ran
      | some next =>
        have captured : (NativeClassRefusalCapture14.members meter cursor c xs next).live = some snap := by
          simpa only [NativeClassRefusalCapture14.members, NativeClassRefusalCapture14.bind,
            ← show one = NativeClassStep14.advance meter cursor c.cap c.f w x c.kept from rfl, outcome] using ran
        obtain ⟨firstFrame,post,bound⟩ := step lower enclosed outcome
        obtain ⟨frame,final,endpoint⟩ := ih post bound captured
        exact ⟨firstFrame.trans frame,final,endpoint⟩

theorem observed {raw manifest} {limit : Nat} {im : NativeClassReplay14.Image raw manifest}
    {a r start fuel owner cell m} {c : Caller} {snap}
    (lower : Lower limit c.u.owners) (enclosed : limit ≤ c.limit)
    (ran : (NativeClassRefusalCapture14.replay im a r start fuel owner cell m c).live = some snap) :
    Keeps limit c.u.bytes snap.state.bytes ∧ Lower limit snap.state.owners ∧ limit ≤ snap.limit := by
  unfold NativeClassRefusalCapture14.replay at ran
  split at ran
  · cases ran
  · rename_i r entered
    have initial := init lower enclosed entered
    dsimp only at ran
    unfold NativeClassRefusalCapture14.bind at ran
    split at ran
    · obtain ⟨frame,post,bound⟩ := members initial.owners initial.enclosed ran
      exact ⟨initial.bytes.trans frame,post,bound⟩
    · cases ran
    · cases ran

end RegexRel.SourceMatch.Trust.NativeCoexistReplay14
