module

public import RegexRel.SourceMatch.Trust.NativeUseSearchScan14

/-! Lift the typed expansion trace to the physical scan. Each candidate
    needs its ordinary byte geometry and a clock image. The native
    execution receipt is produced by the iterator-to-successor proof. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchScanPlan14

open NativeLoan14 (Place)
open NativeUseSearchAttempt14 (Readable Writes)
open NativeUseSearchCommit14 (Outcome)
open NativeUseSearchCommitGrowth14 (After StateAt)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchRegister14 (child outcomeState)
open NativeUseSearchScan14 (Context Cursor Report Trace head)
open RustSearchMachine (Key Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)
open VecHeader14 (Header)

structure CursorAt {query : Query} (ctx : Context query) (cursor : Cursor) (q : Descriptor)
    (before : RustSearchInit.State query) (letters : List Scalar) : Prop where
  physical : StateAt cursor.state ctx.layout.storage q cursor.addresses before.store
  letters : NativeUseSearchIterator14.At cursor.state ctx.layout.iterator letters
  counter : WordAt cursor.state.bytes ctx.layout.generated before.generated
  observations : cursor.observations = before.observations

structure ClockAt {query : Query} (ctx : Context query) (cursor : Cursor) (deadline timeout : Nat) : Prop where
  word : WordAt cursor.state.bytes ctx.layout.clock.address timeout
  scale : 1000000*timeout = deadline
  apart : ∀ p, ctx.layout.clock.address ≤ p → p < ctx.layout.clock.address+8 →
    NativeUseSearchIterator14.Outside ctx.layout.iterator p

structure Prepared {query : Query} (ctx : Context query) (cursor : Cursor) (q : Descriptor)
    (before : RustSearchInit.State query) (letter : Scalar) (tail : List Scalar)
    (cap deadline : Nat) (h : Header) (places : List Place) (limit timeout : Nat)
    (node : Node query) : Prop where
  frame : ctx.frame.Space
  read : Readable cursor.state ctx.layout q h cursor.addresses places limit cap timeout
    query ctx.views (RustSearchExpand.poll before) (letter::tail)
  clock : ClockAt ctx cursor deadline timeout
  selected : nodeAt before.store ctx.parent = some node
  valid : RustSearchMachine.Valid query node.key
  fits : before.generated+1 < 2^64
  counterApart : ∀ p, ctx.layout.generated ≤ p → p < ctx.layout.generated+8 →
    NativeUseSearchIterator14.Outside ctx.layout.iterator p
  iteratorApart : ∀ item, NativeUseSearchIterator14.next cursor.state ctx.layout.iterator = some (some item) →
    ∀ p, NativeUseSearchIterator14.ByteAt item.state ctx.layout.iterator p →
      NativeUseSearchGenerate14.Outside ctx.layout.generated p
  separate : ∀ p, NativeUseSearchAttempt14.Protected cursor.state ctx.layout q cursor.addresses places limit
      query ctx.views p →
    NativeUseSearchIterator14.Outside ctx.layout.iterator p ∧ NativeUseSearchGenerate14.Outside ctx.layout.generated p
  visitedRoom : before.store.visited.length < (RustSearchStorage.forCap cap).visited
  queueRoom : before.store.queue.length ≤ before.store.nodes.length
  writeRoom : ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
    NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
      ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
      some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
    Writes ctx.program t ctx.layout q h cursor.addresses (ctx.allocation cursor.observations)
      (RustSearchExpand.poll before) ctx.parent cap letter key

def continued {query : Query} (ctx : Context query) (cursor : Cursor) (q : Descriptor)
    (before : RustSearchInit.State query) (letter : Scalar) (tail : List Scalar) (key : Key query)
    (outcome : Outcome)
    (world : Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop) : Prop :=
  let layout := ctx.allocation cursor.observations
  let store := NativeUseSearchCommitGrowth14.Attempt.store
    (outcome.abstract (RustSearchExpand.poll before) (child layout ctx.parent letter) key)
  let after : RustSearchInit.State query := ⟨store,before.generated+1,before.observations+1⟩
  match outcome with
  | .limit _ _ => True
  | .duplicate s addresses => world (cursor.next s addresses) q after tail
  | .queued _ s addresses =>
    world (cursor.next s addresses) (NativeUseSearchQueuePush14.extended (layout.successor.queue.descriptor q)) after tail

structure Geometry {query : Query} (ctx : Context query) (cap deadline : Nat)
    (world : Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop) : Prop where
  clock : ∀ cursor q before letters, CursorAt ctx cursor q before letters →
    world cursor q before letters → ∃ timeout, ClockAt ctx cursor deadline timeout
  timeoutFrame : ∀ cursor q before letter tail, CursorAt ctx cursor q before (letter::tail) →
    world cursor q before (letter::tail) → deadline ≤ ctx.clock before.observations →
    ∀ p, NativeUseSearchRegister14.StateByte cursor.state ctx.layout.storage q cursor.addresses query p ∨
      (ctx.layout.generated ≤ p ∧ p < ctx.layout.generated+8) →
      NativeUseSearchIterator14.Outside ctx.layout.iterator p
  live : ∀ cursor q before letter tail, CursorAt ctx cursor q before (letter::tail) →
    world cursor q before (letter::tail) → ctx.clock before.observations < deadline →
    ∃ h places limit timeout node, Prepared ctx cursor q before letter tail cap deadline h places limit timeout node
  preserved : ∀ cursor q before letter tail, CursorAt ctx cursor q before (letter::tail) →
    world cursor q before (letter::tail) → ∀ key outcome,
      head ctx cursor = some (.attempted outcome letter (before.generated+1)) →
      After ctx.layout.storage q (ctx.allocation cursor.observations).successor (RustSearchExpand.poll before)
        (child (ctx.allocation cursor.observations) ctx.parent letter) key outcome →
      NativeUseSearchIterator14.At (outcomeState outcome) ctx.layout.iterator tail →
      WordAt (outcomeState outcome).bytes ctx.layout.generated (before.generated+1) →
      continued ctx cursor q before letter tail key outcome world

def ImageAt {query : Query} (ctx : Context query) :
    Report → RustSearchExpand.Result query → Prop
  | .complete cursor, .complete after => ∃ q, CursorAt ctx cursor q after []
  | .timeout cursor, .timeout after suffix => ∃ q, CursorAt ctx cursor q after suffix.tail
  | .limit cursor, .limit after suffix => ∃ q, CursorAt ctx cursor q after suffix
  | _,_ => False

theorem Prepared.executes {bytes manifest rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image rows) {query : Query} {ctx : Context query} {cursor : Cursor} {q : Descriptor}
    {before : RustSearchInit.State query} {letter : Scalar} {tail : List Scalar}
    {cap deadline : Nat} {h : Header} {places : List Place} {limit timeout : Nat}
    {node : Node query}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (ready : Prepared ctx cursor q before letter tail cap deadline h places limit timeout node)
    (live : ctx.clock before.observations < deadline) :
    ∃ key outcome,
      head ctx cursor = some (.attempted outcome letter (before.generated+1)) ∧
      RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
        some (outcome.abstract (RustSearchExpand.poll before)
          (child (ctx.allocation cursor.observations) ctx.parent letter) key) ∧
      After ctx.layout.storage q (ctx.allocation cursor.observations).successor (RustSearchExpand.poll before)
        (child (ctx.allocation cursor.observations) ctx.parent letter) key outcome ∧
      NativeUseSearchIterator14.At (outcomeState outcome) ctx.layout.iterator tail ∧
      WordAt (outcomeState outcome).bytes ctx.layout.generated (before.generated+1) := by
  have timely : ctx.clock cursor.observations < 1000000*timeout := by
    rwa [ready.clock.scale,atCursor.observations]
  have room := ready.writeRoom
  rw [advance,program] at room
  obtain ⟨key,outcome,ran,semantic,_,after,rest,counter⟩ :=
    NativeUseSearchAttempt14.live_refines im keys ctx.service ctx.profile ready.frame ready.read
      ready.selected ready.valid timely ready.fits ready.clock.apart ready.counterApart ready.iteratorApart
      ready.separate ready.visitedRoom ready.queueRoom room
  exact ⟨key,outcome,by simpa [head,advance,program,RustSearchExpand.poll] using ran,semantic,after,rest,counter⟩

theorem trace_of_prefix {bytes manifest rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image rows) {query : Query} {ctx : Context query} {cap deadline : Nat}
    {world : Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (geometry : Geometry ctx cap deadline world)
    {before : RustSearchInit.State query} {letters : List Scalar} {result : RustSearchExpand.Result query}
    (abstract : RustSearchExpand.PrefixTrace ctx.profile cap ctx.parent deadline ctx.clock before letters result)
    {cursor : Cursor} {q : Descriptor} (atCursor : CursorAt ctx cursor q before letters)
    (safe : world cursor q before letters) :
    ∃ physical, Trace ctx cap deadline cursor before letters physical result ∧ ImageAt ctx physical result := by
  induction abstract generalizing cursor q with
  | done before =>
    have ran : head ctx cursor = some (.done (NativeUseSearchGenerate14.resumeBlock query)) :=
      NativeUseSearchAttempt14.run_empty ctx.advance ctx.profile atCursor.letters
    exact ⟨_,.done ran,q,atCursor⟩
  | timeout before letter later expired =>
    obtain ⟨timeout,clock⟩ := geometry.clock cursor q before (letter::later) atCursor safe
    have late : 1000000*timeout ≤ ctx.clock cursor.observations := by
      rwa [clock.scale,atCursor.observations]
    obtain ⟨item,ran,_,rest,frame⟩ := NativeUseSearchAttempt14.run_timeout (l := ctx.layout) (frame := ctx.frame)
      (views := ctx.views) (parent := ctx.parent) (program := ctx.program) (service := ctx.service)
      (addresses := cursor.addresses) (allocation := ctx.allocation cursor.observations)
      ctx.advance ctx.profile atCursor.letters clock.word clock.apart late
    have apart := geometry.timeoutFrame cursor q before letter later atCursor safe expired
    have saved := NativeUseSearchRegister14.state_frame atCursor.physical (fun p live => frame p (apart p (Or.inl live)))
    have count := NativeUseSearchMemory14.SameBytes.word
      (fun p lo hi => frame p (apart p (Or.inr ⟨lo,hi⟩))) atCursor.counter
    exact ⟨_,.timeout expired ran,q,⟨saved,rest,count,by
      change cursor.observations+1 = before.observations+1
      rw [atCursor.observations]⟩⟩
  | @limit before after letter later allowed attempted =>
    have live := Nat.lt_of_not_ge allowed
    obtain ⟨h,places,limit,timeout,node,room⟩ := geometry.live cursor q before letter later atCursor safe live
    obtain ⟨key,outcome,ran,logical,afterImage,rest,count⟩ := room.executes im keys advance program atCursor live
    have reply := Option.some.inj (logical.symm.trans attempted)
    cases outcome with
    | limit s addresses =>
      have isAfter := RustSearchSuccessor.Attempt.limit.inj reply
      subst after
      exact ⟨_,.limit live ran attempted,q,⟨afterImage,rest,count,by
        change cursor.observations+1 = before.observations+1
        rw [atCursor.observations]⟩⟩
    | duplicate s addresses | queued id s addresses =>
      simp [Outcome.abstract] at reply
  | @duplicate before middle letter later result allowed attempted tail ih =>
    have live := Nat.lt_of_not_ge allowed
    obtain ⟨h,places,limit,timeout,node,room⟩ := geometry.live cursor q before letter later atCursor safe live
    obtain ⟨key,outcome,ran,logical,after,rest,counter⟩ := room.executes im keys advance program atCursor live
    have worldNext := geometry.preserved cursor q before letter later atCursor safe key outcome ran after rest counter
    have reply := Option.some.inj (logical.symm.trans attempted)
    cases outcome with
    | duplicate s addresses =>
      have isMiddle := RustSearchSuccessor.Attempt.duplicate.inj reply
      subst middle
      obtain ⟨physical,next,image⟩ := ih (cursor := cursor.next s addresses) (q := q)
        ⟨after,rest,counter,by
          change cursor.observations+1 = before.observations+1
          rw [atCursor.observations]⟩ worldNext
      exact ⟨physical,.duplicate live ran attempted next,image⟩
    | limit s addresses | queued id s addresses => simp [Outcome.abstract] at reply
  | @enqueue before middle letter later result id allowed attempted tail ih =>
    have live := Nat.lt_of_not_ge allowed
    obtain ⟨h,places,limit,timeout,node,room⟩ := geometry.live cursor q before letter later atCursor safe live
    obtain ⟨key,outcome,ran,logical,after,rest,counter⟩ := room.executes im keys advance program atCursor live
    have worldNext := geometry.preserved cursor q before letter later atCursor safe key outcome ran after rest counter
    have reply := Option.some.inj (logical.symm.trans attempted)
    cases outcome with
    | queued assigned s addresses =>
      obtain ⟨sameId,isMiddle⟩ := RustSearchSuccessor.Attempt.queued.inj reply
      subst id middle
      let nextQ := NativeUseSearchQueuePush14.extended ((ctx.allocation cursor.observations).successor.queue.descriptor q)
      obtain ⟨physical,next,image⟩ := ih (cursor := cursor.next s addresses) (q := nextQ)
        ⟨after,rest,counter,by
          change cursor.observations+1 = before.observations+1
          rw [atCursor.observations]⟩ worldNext
      exact ⟨physical,.queued live ran attempted next,image⟩
    | limit s addresses | duplicate s addresses => simp [Outcome.abstract] at reply

end RegexRel.SourceMatch.Trust.NativeUseSearchScanPlan14
