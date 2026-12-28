module

public import RegexRel.SourceMatch.Trust.NativeClassStep14

/-! The live allocations unrelated to the accumulator survive every
accepted class member, with their native words unchanged. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeClassKept14

open NativeClassUpdate14 (Initial)
open NativeClassLocals14 (install)
open NativeClassStep14
open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeNormalize14 (read)
open MirPaid14 (Exec)

structure Kept (before after : State) (places : List Place) : Prop where
  slots : ∀ (q : Place) (_member : q ∈ places),
    after.owners.atAddress q.address = before.owners.atAddress q.address
  reads : ∀ (q : Place) (_member : q ∈ places),
    read after.bytes after.owners q = read before.bytes before.owners q

theorem Kept.refl (s : State) (places : List Place) : Kept s s places :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Kept.trans {s t u : State} {places : List Place}
    (st : Kept s t places) (tu : Kept t u places) : Kept s u places :=
  ⟨fun q mem => (tu.slots q mem).trans (st.slots q mem),
    fun q mem => (tu.reads q mem).trans (st.reads q mem)⟩

theorem Kept.restrict {s t : State} {places subset : List Place}
    (same : Kept s t places)
    (included : ∀ (q : Place) (_member : q ∈ subset), q ∈ places) : Kept s t subset :=
  ⟨fun q mem => same.slots q (included q mem),fun q mem => same.reads q (included q mem)⟩

theorem Kept.shared {s t : State} {places : List Place} {ptr : NativeLoan14.Pointer}
    (same : Kept s t places) (member : ptr.place ∈ places)
    (live : NativeFrameGuard14.LiveShared s.owners ptr) :
    NativeFrameGuard14.LiveShared t.owners ptr ∧
      NativeSharedState14.readShared t.bytes t.owners ptr =
        NativeSharedState14.readShared s.bytes s.owners ptr := by
  have later := live.memory (same.slots ptr.place member)
  exact ⟨later,by rw [NativeSharedState14.readShared_eq later,
    NativeSharedState14.readShared_eq live,same.reads ptr.place member]⟩

private theorem read_exact {s t : State} {q : Place} (same : t.read q = s.read q) :
    read t.bytes t.owners q = read s.bytes s.owners q := by
  rw [State.read_words,State.read_words] at same
  cases a : read t.bytes t.owners q <;> cases b : read s.bytes s.owners q <;>
    simp_all
  exact NativeClassCost14.words_eq same

private theorem unit_kept {cap f s bytes m p kept mark tok words q out after}
    (loop : NativeClassEntry14.Loop cap f s bytes m p kept)
    (fence : NativeSuffix14.Fence bytes m (p :: kept) mark)
    (ready : NativeClassRequests14.Prepared cap f s mark tok words bytes m p kept q out after) :
    Kept ⟨bytes,m⟩ ⟨out,after⟩ kept := by
  have ran := ready.ran
  unfold NativeClassRequests14.prepare at ran
  obtain ⟨_,_,_,retained,_⟩ := NativeHeapGuard14.checked_extend loop.heap ran
  obtain ⟨_,allocated⟩ := NativeHeapGuard14.checked_allocatePublish_spec ran
  unfold NativeHeapGuard14.allocatePublish at allocated
  obtain ⟨⟨new,memory⟩,step,tail⟩ := Option.bind_eq_some_iff.mp allocated
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  refine ⟨?_,fun p' mem => (retained p' (by simp [mem])).2⟩
  intro p' mem
  have hp : p' ∈ p :: kept := by simp [mem]
  obtain ⟨r,_,reg,_⟩ := loop.heap.live p' hp
  have below := (fence.bounds p' hp r reg).1
  have above := NativeSuffix14.nextIndex_above mark
  exact (NativeLoan14.allocate_spec step).2.2.2.2 p'.address (by omega)

private theorem bind_some {α β} {a : Exec α} {k : α → Exec β} {x : β}
    (done : (MirPaid14.bind a k).output = .ok (some x)) :
    ∃ y, a.output = .ok (some y) ∧ (k y).output = .ok (some x) := by
  cases a with
  | mk events result =>
    cases result with
    | error e => simp [MirPaid14.bind,Journal.Receipt.bind] at done
    | ok o =>
      cases o with
      | none => simp [MirPaid14.bind,Journal.Receipt.bind,MirPaid14.lift,Journal.Receipt.pure,Journal.Receipt.prepend] at done
      | some y =>
        exact ⟨y,rfl,by simpa [MirPaid14.bind,Journal.Receipt.bind,Journal.Receipt.prepend] using done⟩

private theorem paid_kept {raw manifest k cap f s bytes m q out meter cursor endpoints kept pool}
    (im : NativeClassUpdate14.Input raw manifest)
    (i : Initial k cap f (install k f s q) bytes m)
    (track : NativeClassGuard14.Tracking i kept)
    (done : (NativeClassCost14.paidRun meter cursor k endpoints cap f
      (install k f s q) kept pool bytes m).output = .ok (some out)) :
    Kept ⟨bytes,m⟩ ⟨out.bytes,out.memory⟩ kept := by
  rw [NativeClassCost14.paidRun,NativeClassCost14.operands_eq i] at done
  dsimp only at done
  split at done
  · simp [MirPaid14.lift,Journal.Receipt.pure] at done
  · unfold Journal.issue at done
    split at done
    · contradiction
    · simp only [Journal.Receipt.prepend,MirPaid14.lift,Journal.Receipt.pure,Except.ok.injEq] at done
      obtain ⟨_,_,_,guarded⟩ := NativeClassGuard14.checked_preserves im i track done
      exact ⟨guarded.allocations,guarded.reads⟩

theorem preserved {cap cursor : Nat} {f : NativeFrame14.Region} {kept : List NativeLoan14.Place}
    {w actual : NativeClassStep14.Machine} {old : MirPaidClassUnion14.State} {x : NativeClassStep14.Member}
    {meter : MirPaid14.Meter} {events}
    (im : NativeClassRange14.Image raw manifest) (valid : Valid cap f kept w old)
    (order : x.ordered) (room : Room meter w.limit old x) (yes : x.cost old ≤ meter.bytes)
    (ran : advance meter cursor cap f w x kept = ⟨events,.ok (some actual)⟩) :
    Kept w.heap actual.heap kept := by
  have done := congrArg Journal.Receipt.output ran
  rw [advance,valid.read] at done
  cases x with
  | unit tok words =>
    obtain ⟨r,unit,eq⟩ := bind_some done
    simp [MirPaid14.pure,Journal.Receipt.pure] at eq
    subst actual
    obtain ⟨q,b,m,prepared⟩ :=
      NativeClassRequests14.prepare_exact valid.loop valid.fence tok words (space_of_end room.source)
    obtain ⟨i,tr,_,oldEq,itemEq⟩ := prepared.initial valid.read
    rw [prepared.run_eq meter cursor oldEq itemEq] at unit
    exact (unit_kept valid.loop valid.fence prepared).trans (paid_kept im.cleanup.update i tr unit)
  | range l r lo hi a b =>
    obtain ⟨⟨finished,rem⟩,made,eq⟩ := bind_some done
    simp [MirPaid14.pure,Journal.Receipt.pure] at eq
    subst actual
    have dest := room.dest yes
    obtain ⟨st,entry,_,_,path⟩ := NativeClassRange14.branch im valid.loop valid.fence
      valid.vacant a b order (dest.forward.trans dest.endpoint) meter cursor
    rw [path] at made
    unfold NativeRangeFinish14.paid at made
    obtain ⟨res,issued,closed⟩ := bind_some made
    obtain ⟨ready⟩ := NativeRangeFinish14.prepared (u := w.heap) entry valid.read order
      (dest.forward.trans dest.endpoint)
    obtain ⟨res',_,receipt⟩ := ready.succeeds im.cleanup.update im.code meter cursor 0 dest yes
    have sameResult := Option.some.inj (Except.ok.inj
      ((congrArg Journal.Receipt.output receipt.native).symm.trans issued))
    subst res'
    have snd := entry.secondOwned.frame (receipt.allocations _ (by simp))
    have fst := entry.firstOwned.frame (receipt.allocations _ (by simp))
    obtain ⟨finished',rem',drops,effect,_⟩ := im.cleanup.execution receipt.block receipt.loop
      entry.bound snd fst entry.distinct entry.secondNew entry.firstNew
    have closeEq : NativeClassCleanup14.range cap f res st.locals = some (finished,rem) := by
      simpa [MirPaid14.lift,Journal.Receipt.pure] using closed
    have equal := Option.some.inj (closeEq.symm.trans drops)
    cases equal
    rw [NativeRangeCost14.run_eq ready.loop ready.made ready.i ready.left] at issued
    have endpointKept : Kept w.heap ⟨st.bytes,st.memory⟩ kept :=
      ⟨fun q mem => entry.allocations q (by simp [mem]),fun q mem => entry.reads q (by simp [mem])⟩
    have constructKept : Kept ⟨st.bytes,st.memory⟩ ready.after kept :=
      ⟨fun q mem => NativeRangeOwner14.kept_slot ready.made (by simp [mem]),
        fun q mem => read_exact (NativeRangeOwner14.kept_read ready.made (by simp [mem]))⟩
    have unionKept := paid_kept im.cleanup.update ready.i ready.tracking issued
    have dropKept : Kept ⟨res.bytes,res.memory⟩ ⟨finished.bytes,finished.memory⟩ kept :=
      ⟨fun q mem => effect.allocations q (by simp [mem]),fun q mem => effect.reads q (by simp [mem])⟩
    have all := (((endpointKept.trans constructKept).trans (unionKept.restrict
      (fun q mem => by simp [mem]))).trans dropKept)
    exact all

end RegexRel.SourceMatch.Trust.NativeClassKept14
