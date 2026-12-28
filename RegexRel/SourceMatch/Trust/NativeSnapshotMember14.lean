module

public import RegexRel.SourceMatch.Trust.NativeClassRefusalCapture14

/-! The executable refusal observer obtains the same member operands
as the proof of the first denied gate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeSnapshotMember14

open NativeClassStep14 (Room)
open NativeCensusRegistry14 (Exact)
open NativeDomainOwners14 (State)
open NativeClassRefusalMember14 (Cut AtGate Valid)
open NativeClassRefusalCapture14 (Snapshot member)
open NativeSuffix14 (nextIndex)

def snapshot {c w x} (cut : Cut c w x) : Snapshot :=
  ⟨cut.state, cut.owner :: w.owner :: cut.temporaries ++ c.kept, cut.limit⟩

def Census (cut : Snapshot) : Prop :=
  NativeCensus14.Valid cut.state.bytes cut.state.owners cut.places cut.limit

private theorem endpoints {limit f locals lo hi a b bytes m p kept out}
    (exactly : Exact m (p :: kept))
    (ran : NativeClassEndpoints14.prepare limit f locals lo hi a b bytes m p kept = some out) :
    Exact out.memory (p :: out.second.owner :: out.first.owner :: kept) := by
  unfold NativeClassEndpoints14.prepare at ran
  obtain ⟨⟨first, _, _⟩, one, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨second, _, _⟩, two, same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  have firstCensus := (NativeCensus14.checked_exact exactly one).1
  have pFirst := firstCensus.perm (List.Perm.swap p first kept)
  have secondCensus := (NativeCensus14.checked_exact pFirst two).1
  exact secondCensus.perm (List.Perm.swap p second (first :: kept))

theorem denied {raw manifest} (im : NativeClassRange14.Image raw manifest)
    {m cursor w x v} (owner : Nat) {c : NativeClassReplay14.Caller} (valid : NativeClassStep14.Valid c.cap c.f c.kept w v)
    (exactly : Exact w.heap.owners (w.owner :: c.kept))
    (ordered : x.ordered) (room : Room m w.limit v x)
    (short : m.bytes < x.cost v) :
    ∃ cut : Cut c w x, AtGate c w x cut ∧ Valid c w x cut ∧
      member c w x = some (snapshot cut) ∧
      NativeClassStep14.advance m cursor c.cap c.f w x c.kept =
        ⟨[], .error ⟨x.event cursor v, .member cursor :: m.parents⟩⟩ := by
  have stopped := (NativeClassStep14.denied im cursor owner valid ordered room short).1
  cases x with
  | unit token words =>
    obtain ⟨q, bytes, owners, prepared, _⟩ := NativeClassRequests14.denied m im.code.program
      cursor owner token words valid.loop valid.fence valid.read
      (NativeClassStep14.space_of_end room.source) room.size short
    have census := (NativeCensus14.checked_exact exactly prepared.ran).1
    let cut : Cut c w (.unit token words) :=
      ⟨⟨bytes,owners⟩,q,[],NativeClassRequests14.itemMark w.limit token words,
        NativeClassLocals14.install .item c.f w.stack q,w.locals,none⟩
    refine ⟨cut, ⟨prepared.ran,rfl,rfl,rfl,rfl⟩, ⟨?_, by simp [cut]⟩, ?_, stopped⟩
    · exact ⟨NativeClassEntry14.restrict prepared.loop.heap (by simp [cut, or_left_comm]), prepared.fence, census⟩
    · simp [member, prepared.ran, cut, snapshot]
  | range l r lo hi a b =>
    have enough : NativeClassRange14.mark w.limit ≤ 2^64 :=
      (Nat.le_of_lt room.source).trans (by decide)
    obtain ⟨entry, built, _, reached, _⟩ := NativeClassRange14.branch (u := w.heap) im valid.loop
      valid.fence valid.vacant a b ordered enough m cursor
    have branch : NativeRangeBranch14.ordered c.f entry.locals = some (lo,hi) :=
      (im.branch.reaches built ordered).1
    obtain ⟨req⟩ := NativeRangeFinish14.prepared (u := w.heap) built valid.read ordered enough
    have prior := endpoints exactly built.ran
    have allocated := NativeClassCensusStep14.range_constructor prior req.made
    obtain ⟨ptr, live, borrowed, ran⟩ := NativeEarlyClass14.prepared req.loop req.made
    obtain ⟨loop, _, _⟩ := NativeEarlyClass14.returned req.loop req.made
    have fence := req.fence
    rw [req.left, req.right] at fence
    have reordered : NativeHeapGuard14.Valid req.after.bytes req.after.owners
        (req.q :: w.owner :: entry.second.owner :: entry.first.owner :: c.kept) :=
      NativeClassEntry14.restrict loop.heap (by simp [or_left_comm])
    have suffix := fence.restrict (subset := req.q :: w.owner :: entry.second.owner :: entry.first.owner :: c.kept)
      (by simp [or_left_comm])
    obtain ⟨ptr', live', issued, active⟩ := NativeAlphabetHeld14.borrow_owned loop.owner reordered suffix
      (by simp)
    have same := Option.some.inj (borrowed.symm.trans issued)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    let stack := NativeLiveUnion14.withLeft .range c.f (NativeClassLocals14.install .range c.f w.stack req.q) ptr
    let cut : Cut c w (.range l r lo hi a b) :=
      ⟨⟨req.after.bytes,live⟩,req.q,[entry.second.owner,entry.first.owner],
        NativeRangeSuffix14.mark (NativeRangeFinish14.index w.limit),stack,entry.locals,some ptr⟩
    refine ⟨cut, ⟨entry,lo,hi,built.ran,branch,ran,?_,?_,rfl,rfl⟩, ⟨?_,?_⟩, ?_, stopped⟩
    · simp [cut,stack,NativeLiveUnion14.withLeft,NativeClassLocals14.install,
        NativeFrame14.setCell, NativeClassUpdate14.Kind.itemOwner, NativeClassUpdate14.Kind.site,
        NativeFrame14.Cell.value]
    · simp [cut,stack,NativeLiveUnion14.withLeft,NativeFrame14.setCell,NativeFrame14.Cell.value]
    · exact ⟨active.heap, active.fence, (NativeCensusRegistry14.borrowed allocated borrowed).1⟩
    · intro q same
      cases same
      exact ⟨active.place,active.live⟩

    · simp [member, built.ran, branch, ran, cut, snapshot,
        NativeLiveUnion14.withLeft, NativeClassLocals14.install, NativeClassUpdate14.Kind.site,
        NativeClassUpdate14.Kind.itemOwner, NativeFrame14.setCell, NativeFrame14.Cell.value]

end RegexRel.SourceMatch.Trust.NativeSnapshotMember14
