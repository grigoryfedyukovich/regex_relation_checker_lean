module

public import RegexRel.SourceMatch.Trust.NativeSnapshotDomain14

/-! The publication snapshot is the certified gate state. After a push
the observer reads the current result through the same registry
projection supplied by the prefix-census proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSnapshotPublish14

open NativeClassReplay14 (Caller)
open NativeClassCensusReplay14 (Complete)
open NativeClassRefusalCapture14 (Snapshot publish growing)
open NativeSnapshotMember14 (Census)
open NativeClassGates14 (index enough)
open MirPaid14 (Meter)

private theorem continued {m : Meter} {cursor c w start close mode clip args paid}
    (entered : NativeClassGates14.enter m cursor w mode clip = ⟨paid,.ok (some args)⟩) :
    (publish m cursor c w start close mode clip).live =
      (NativeClassRefusalCapture14.binary m cursor c w start close mode clip args).live := by
  cases ran : NativeAlphabetStart14.run m cursor w mode clip with
  | none =>
    simp [NativeClassGates14.enter, ran, MirPaid14.lift, Journal.Receipt.pure] at entered
  | some result =>
    have output : result.journal.output = .ok (some args) := by
      simpa [NativeClassGates14.enter, ran] using congrArg Journal.Receipt.output entered
    simp [publish, ran, NativeClassRefusalCapture14.bind, output]

private theorem snapshot_growing
    {c : Caller} {w mode clip words args p g used}
    (certified : NativeClassRefusalPublish14.Pending c w mode clip words args p g used) :
    ∃ snap : Snapshot,
      growing w c (NativeClassDeliver14.mark clip mode words (index w mode)) args p g = some snap ∧
      Census snap := by
  obtain ⟨m, projected, census, _, _, _⟩ := certified.heap
  exact ⟨⟨⟨g.bytes,m⟩,NativeAlphabetReturn14.resultPlace p g :: w.owner :: args.domain :: c.kept,
    NativeClassDeliver14.mark clip mode words (index w mode)⟩,
    by simp [growing, projected], census⟩

theorem denied {m cursor c w start close mode clip halt ops v}
    (before : Complete c ops w v)
    (room : enough w v mode clip)
    (ran : (NativeClassGates14.run m cursor c w start close mode clip).output = .error halt) :
    ∃ snap : Snapshot, (publish m cursor c w start close mode clip).live = some snap ∧ Census snap ∧
      NativeClassRefusalPublish14.Receipt m cursor c w mode clip v.words
        (NativeClassGates14.run m cursor c w start close mode clip).admitted halt := by
  have proof := NativeClassRefusalPublish14.denied before room ran
  have captured : ∃ snap : Snapshot,
      (publish m cursor c w start close mode clip).live = some snap ∧ Census snap := by
    generalize paidEq : (NativeClassGates14.run m cursor c w start close mode clip).admitted = paid at proof
    cases proof with
    | domain out halt executed cut owner active =>
      have failure : out.journal.output = .error halt := by cases cut <;> simp_all
      obtain ⟨snap, observed, census, _⟩ :=
        NativeSnapshotDomain14.denied before (NativeClassPaid14.domain_room room) executed failure
      exact ⟨snap,by simp [publish, executed, NativeClassRefusalCapture14.bind, failure, observed],census⟩
    | push args p ended domainPaid halt entered prepared grew stopped count next census =>
      obtain ⟨snap, observed, valid⟩ := snapshot_growing census
      refine ⟨snap,?_,valid⟩
      rw [continued entered]
      simp [NativeClassRefusalCapture14.binary, before.live.valid.read, prepared, grew, NativeClassRefusalCapture14.bind, stopped, observed]
    | terminal args p ended domainPaid cuts failed entered prepared grew pushed rawCapacity physical endCuts found census =>
      obtain ⟨snap, observed, valid⟩ := snapshot_growing census
      have refused : (NativeClassGates14.release m cursor c.cap c.f w start close clip args p
          (NativeClassDeliver14.mark clip mode v.words (index w mode)) v.capacity ended.state).output =
          .error ⟨failed,Journal.context failed :: m.parents⟩ := by
        simpa [NativeClassGates14.run, entered, NativeClassGates14.binary, before.live.valid.read, prepared,
          grew, pushed, MirPaid14.bind, Journal.Receipt.bind, Journal.Receipt.prepend] using ran
      refine ⟨snap,?_,valid⟩
      rw [continued entered]
      simp [NativeClassRefusalCapture14.binary, before.live.valid.read, prepared, grew, NativeClassRefusalCapture14.bind, pushed, refused, observed]
  obtain ⟨snap,observed,valid⟩ := captured
  exact ⟨snap,observed,valid,proof⟩

end RegexRel.SourceMatch.Trust.NativeSnapshotPublish14
