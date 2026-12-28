module

public import RegexRel.SourceMatch.Trust.NativeClassRefusalDomain14

/-! A refused member has already evaluated its operands. In the range
arm both endpoint aggregates and the interval temporary survive, and
the accumulator shared loan is still active. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassRefusalMember14

open NativeClassStep14 (Machine Member Room)
open NativeCensusRegistry14 (Exact)
open NativeDomainOwners14 (State)
open NativeLoan14 (Place Pointer)
open NativeSuffix14 (nextIndex)
open NativeClassEndpoints14 (Prepared)

structure Cut (c : NativeClassReplay14.Caller) (w : NativeClassStep14.Machine) (x : NativeClassStep14.Member) where
  state : State
  owner : Place
  temporaries : List Place
  limit : Nat
  stack : NativeFrame14.Stack NativeSetCall14.Value
  locals : NativeClassCleanup14.Aggregates
  loan : Option Pointer

def Valid (c : NativeClassReplay14.Caller) (w : NativeClassStep14.Machine) (x : NativeClassStep14.Member) (atGate : Cut c w x) : Prop :=
  NativeCensus14.Valid atGate.state.bytes atGate.state.owners
      (atGate.owner :: w.owner :: atGate.temporaries ++ c.kept) atGate.limit ∧
  ∀ ptr, atGate.loan = some ptr →
    ptr.place = w.owner ∧ NativeFrameGuard14.LiveShared atGate.state.owners ptr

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

/-- The claimed live heap is obtained by replaying the same operand
evaluation that precedes the denied charge. -/
def AtGate (c : NativeClassReplay14.Caller) (w : NativeClassStep14.Machine) (x : NativeClassStep14.Member) (cut : Cut c w x) : Prop :=
  match x with
  | .unit token words =>
    NativeClassRequests14.prepare w.limit token words w.heap.bytes w.heap.owners w.owner c.kept =
      some (cut.owner, cut.state.bytes, cut.state.owners) ∧
    cut.temporaries = [] ∧ cut.loan = none ∧ cut.locals = w.locals ∧
    cut.stack = NativeClassLocals14.install .item c.f w.stack cut.owner
  | .range _ _ lo hi a b =>
    ∃ operands : NativeClassEndpoints14.Result, ∃ branchLo branchHi : Scalar,
      NativeClassEndpoints14.prepare w.limit c.f w.locals lo hi a b
        w.heap.bytes w.heap.owners w.owner c.kept = some operands ∧
      NativeRangeBranch14.ordered c.f operands.locals = some (branchLo, branchHi) ∧
      NativeEarlyClass14.prepare c.cap c.f w.stack ⟨operands.bytes, operands.memory⟩
        (operands.second.owner :: operands.first.owner :: c.kept)
        (NativeRangeSuffix14.layout (NativeRangeFinish14.index w.limit)) branchLo branchHi =
        some (cut.stack, cut.state) ∧
      (cut.stack (c.f.base + NativeClassUpdate14.Kind.range.itemOwner)).value = some (.owned cut.owner) ∧
      (cut.stack (c.f.base + NativeClassUpdate14.Kind.range.site.left)).value =
        cut.loan.map NativeSetCall14.Value.shared ∧
      cut.temporaries = [operands.second.owner, operands.first.owner] ∧ cut.locals = operands.locals

theorem denied {raw manifest} (im : NativeClassRange14.Image raw manifest)
    {m cursor w x v} (owner : Nat) {c : NativeClassReplay14.Caller} (valid : NativeClassStep14.Valid c.cap c.f c.kept w v)
    (exactly : Exact w.heap.owners (w.owner :: c.kept))
    (ordered : x.ordered) (room : Room m w.limit v x)
    (short : m.bytes < x.cost v) :
    ∃ cut : Cut c w x, AtGate c w x cut ∧ Valid c w x cut ∧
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
    refine ⟨cut, ⟨prepared.ran,rfl,rfl,rfl,rfl⟩, ⟨?_, by simp [cut]⟩, stopped⟩
    exact ⟨NativeClassEntry14.restrict prepared.loop.heap (by simp [cut, or_left_comm]), prepared.fence, census⟩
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
    refine ⟨cut, ⟨entry,lo,hi,built.ran,branch,ran,?_,?_,rfl,rfl⟩, ⟨?_,?_⟩, stopped⟩
    · simp [cut,stack,NativeLiveUnion14.withLeft,NativeClassLocals14.install,
        NativeFrame14.setCell, NativeClassUpdate14.Kind.itemOwner, NativeClassUpdate14.Kind.site,
        NativeFrame14.Cell.value]
    · simp [cut,stack,NativeLiveUnion14.withLeft,NativeFrame14.setCell,NativeFrame14.Cell.value]
    · exact ⟨active.heap, active.fence, (NativeCensusRegistry14.borrowed allocated borrowed).1⟩
    · intro q same
      cases same
      exact ⟨active.place,active.live⟩

end RegexRel.SourceMatch.Trust.NativeClassRefusalMember14
