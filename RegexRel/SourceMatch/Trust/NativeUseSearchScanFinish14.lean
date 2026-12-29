module

public import RegexRel.SourceMatch.Trust.NativeUseSearchScanCheck14

/-! The entire representative scan returns a valid arena and
    preserves its graph and caller words, including when the scan
    stops early on timeout or state limit. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchScanFinish14

open MirIntervalBytes14 (Heap)
open NativeLoan14 (Place)
open NativeUseSearchAttemptFrame14 (direct reservation Preserved written_preserves)
open NativeUseSearchBootCheck14 (below)
open NativeUseSearchLayoutCheck14 (Avoids Covered Range separated)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchReadCheck14 (counterWrite graphs owned pointerWrite)
open NativeUseSearchRegister14 (child outcomeState)
open NativeUseSearchScan14 (Context Cursor Report Trace head)
open NativeUseSearchScanCheck14 (Checks Snapshot after_prepared prepared retained)
open NativeUseSearchScanPlan14 (CursorAt ImageAt)
open RustSearchMachine (Query)
open SourceRelation.Checked.CapturedKeys14 (Image)

structure Keeps {query : Query} (ctx : Context query) (places : List Place)
    (limit cap timeout : Nat) (initial : Heap) (extra : List Range) (after : Cursor) : Prop where
  valid : NativeCensus14.Valid after.state.bytes after.state.owners places limit
  graphs : NativeUseSearchNext14.GraphsAt after.state places query ctx.views
  clock : WordAt after.state.bytes ctx.layout.clock.address timeout
  capWord : WordAt after.state.bytes ctx.layout.storage.stateLimit cap
  extra : ∀ p, Covered extra p → after.state.bytes p = initial p

theorem Keeps.of_snapshot {query : Query} {ctx : Context query} {places : List Place}
    {limit cap timeout : Nat} {initial : Heap} {extra : List Range} {cursor : Cursor}
    {before : RustSearchInit.State query} (known : Snapshot ctx places limit cap timeout initial extra cursor before) :
    Keeps ctx places limit cap timeout initial extra cursor :=
  ⟨known.valid,known.graphs,known.clock,known.stateLimit,known.kept⟩

theorem Keeps.of_frame {query : Query} {ctx : Context query} {places : List Place}
    {limit cap timeout : Nat} {initial : Heap} {extra : List Range} {cursor after : Cursor}
    {before : RustSearchInit.State query}
    (known : Snapshot ctx places limit cap timeout initial extra cursor before)
    (stable : Preserved ctx cursor after.state places limit (retained ctx extra)) :
    Keeps ctx places limit cap timeout initial extra after := by
  have keepWord (base p : Nat) (member : (⟨base,8⟩ : Range) ∈ retained ctx extra)
      (lo : base ≤ p) (hi : p < base+8) : after.state.bytes p = cursor.state.bytes p :=
    stable.extra p ⟨_,member,lo,hi⟩
  exact ⟨stable.valid,stable.graphs,
    SameBytes.word (keepWord ctx.layout.clock.address · (by simp [retained])) known.clock,
    SameBytes.word (keepWord ctx.layout.storage.stateLimit · (by simp [retained])) known.stateLimit,
    fun p part => by
      obtain ⟨r,member,inside⟩ := part
      exact (stable.extra p ⟨r,List.mem_append_left _ member,inside⟩).trans (known.kept p ⟨r,member,inside⟩)⟩

theorem stopped {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query}
    {letter : Scalar} {tail : List Scalar}
    (scale : 1000000*timeout = deadline)
    (directFrame : separated (direct ctx) (retained ctx extra) = true)
    (read : NativeUseSearchReadCheck14.Checks cursor.state ctx.layout q cursor.addresses places limit query ctx.views)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before)
    (late : deadline ≤ ctx.clock before.observations) :
    ∃ item, head ctx cursor = some (.timeout item (NativeUseSearchGenerate14.timeoutBlock query)) ∧
      CursorAt ctx (cursor.next item.state cursor.addresses) q (RustSearchExpand.poll before) tail ∧
      Keeps ctx places limit cap timeout initial extra (cursor.next item.state cursor.addresses) := by
  have expired : 1000000*timeout ≤ ctx.clock cursor.observations := by
    rwa [scale,atCursor.observations]
  obtain ⟨item,got,_,rest,owners,frame⟩ := NativeUseSearchIterator14.next_some atCursor.letters
  have afterClock := SameBytes.word (fun p lo hi => frame p (NativeUseSearchReadCheck14.clock_apart read lo hi)) snapshot.clock
  have ran : head ctx cursor = some (.timeout item (NativeUseSearchGenerate14.timeoutBlock query)) := by
    simp [head,NativeUseSearchAttempt14.run,NativeUseSearchGenerate14.run,got,
      NativeUseSearchCaller14.Deadline.expired_exact afterClock,expired]
  have all : separated (direct ctx)
      ((owned cursor.state places ++ graphs cursor.state query ctx.views) ++ retained ctx extra) = true := by
    apply List.all_eq_true.mpr
    intro w written
    apply List.all_eq_true.mpr
    intro r member
    rcases List.mem_append.mp member with first | second
    · exact List.all_eq_true.mp (List.all_eq_true.mp read.noAlias w written) r (List.mem_append_left _ first)
    · exact List.all_eq_true.mp (List.all_eq_true.mp directFrame w written) r second
  have bounds : below limit (direct ctx) = true := by
    have pointer : (pointerWrite ctx.layout).base+(pointerWrite ctx.layout).width ≤ limit := read.pointerEnd
    simp [below,direct,pointer,read.counterEnd,counterWrite]
  have stable := written_preserves (cursor := cursor) snapshot.valid snapshot.graphs bounds all owners
    (fun p away => frame p (away (pointerWrite ctx.layout) (by simp [direct])))
  have keepState (p : Nat) (part : NativeUseSearchRegister14.StateByte cursor.state ctx.layout.storage q
      cursor.addresses query p) : item.state.bytes p = cursor.state.bytes p :=
    frame p (NativeUseSearchReadCheck14.separate read (Or.inr (Or.inl part))).1
  have keepCount : WordAt item.state.bytes ctx.layout.generated before.generated :=
    SameBytes.word (fun p lo hi => frame p (NativeUseSearchReadCheck14.counter_apart read lo hi)) atCursor.counter
  exact ⟨item,ran,⟨NativeUseSearchRegister14.state_frame atCursor.physical keepState,rest,keepCount,
    congrArg Nat.succ atCursor.observations⟩,Keeps.of_frame snapshot stable⟩

structure Route {query : Query} (ctx : Context query) (places : List Place)
    (limit cap deadline timeout : Nat) (initial : Heap) (extra : List Range)
    (route : Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop) : Prop where
  scale : 1000000*timeout = deadline
  directFrame : separated (direct ctx) (retained ctx extra) = true
  read : ∀ cursor q before letter tail, CursorAt ctx cursor q before (letter::tail) →
    Snapshot ctx places limit cap timeout initial extra cursor before → route cursor q before (letter::tail) →
    NativeUseSearchReadCheck14.Checks cursor.state ctx.layout q cursor.addresses places limit query ctx.views
  ready : ∀ cursor q before letter tail, CursorAt ctx cursor q before (letter::tail) →
    Snapshot ctx places limit cap timeout initial extra cursor before → route cursor q before (letter::tail) →
    ctx.clock before.observations < deadline →
    ∃ h node, NativeUseSearchScanPlan14.Prepared ctx cursor q before letter tail cap deadline h places limit timeout node ∧
      ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
        NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
          ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
          some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
        below limit (reservation ctx cursor q h key) = true ∧
        separated (reservation ctx cursor q h key) ((owned t places ++ graphs t query ctx.views) ++ retained ctx extra) =
          true
  next : ∀ cursor q before letter tail key outcome, CursorAt ctx cursor q before (letter::tail) →
    route cursor q before (letter::tail) → ctx.clock before.observations < deadline →
    head ctx cursor = some (.attempted outcome letter (before.generated+1)) →
    RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
      some (outcome.abstract (RustSearchExpand.poll before)
        (child (ctx.allocation cursor.observations) ctx.parent letter) key) →
    NativeUseSearchScanPlan14.continued ctx cursor q before letter tail key outcome route

theorem trace_of_route {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    {route : Cursor → Descriptor → RustSearchInit.State query → List Scalar → Prop}
    (checks : Route ctx places limit cap deadline timeout initial extra route)
    {before : RustSearchInit.State query} {letters : List Scalar} {result : RustSearchExpand.Result query}
    (semantic : RustSearchExpand.PrefixTrace ctx.profile cap ctx.parent deadline ctx.clock before letters result)
    {cursor : Cursor} {q : Descriptor} (atCursor : CursorAt ctx cursor q before letters)
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before) (reached : route cursor q before letters) :
    ∃ physical, Trace ctx cap deadline cursor before letters physical result ∧ ImageAt ctx physical result ∧
      Keeps ctx places limit cap timeout initial extra (NativeUseSearchDrive14.scanned physical) := by
  induction semantic generalizing cursor q with
  | done before =>
    have ran : head ctx cursor = some (.done (NativeUseSearchGenerate14.resumeBlock query)) :=
      NativeUseSearchAttempt14.run_empty ctx.advance ctx.profile atCursor.letters
    exact ⟨_,.done ran,⟨q,atCursor⟩,Keeps.of_snapshot snapshot⟩
  | timeout before letter later expired =>
    obtain ⟨item,ran,rest,stable⟩ := stopped checks.scale checks.directFrame
      (checks.read cursor q before letter later atCursor snapshot reached) atCursor snapshot expired
    exact ⟨_,.timeout expired ran,⟨q,rest⟩,stable⟩
  | @limit before after letter later allowed attempted =>
    have live := Nat.lt_of_not_ge allowed
    obtain ⟨_,_,room,writeFrame⟩ := checks.ready cursor q before letter later atCursor snapshot reached live
    obtain ⟨_,outcome,ran,logical,afterImage,rest,count⟩ := room.executes im keys advance program atCursor live
    have stable := (after_prepared im keys advance program checks.directFrame atCursor snapshot live room writeFrame ran afterImage).1
    have reply := Option.some.inj (logical.symm.trans attempted)
    cases outcome with
    | limit s addresses =>
      cases RustSearchSuccessor.Attempt.limit.inj reply
      exact ⟨_,.limit live ran attempted,⟨q,⟨afterImage,rest,count,congrArg Nat.succ atCursor.observations⟩⟩,
        Keeps.of_frame snapshot stable⟩
    | duplicate s addresses | queued id s addresses =>
      simp [NativeUseSearchCommit14.Outcome.abstract] at reply
  | @duplicate before middle letter later result allowed attempted tail ih =>
    have live := Nat.lt_of_not_ge allowed
    obtain ⟨_,_,room,writeFrame⟩ := checks.ready cursor q before letter later atCursor snapshot reached live
    obtain ⟨key,outcome,ran,logical,after,rest,count⟩ := room.executes im keys advance program atCursor live
    have nextWorld := (after_prepared im keys advance program checks.directFrame atCursor snapshot live room writeFrame ran after).2
    have nextRoute := checks.next cursor q before letter later key outcome atCursor reached live ran logical
    have reply := Option.some.inj (logical.symm.trans attempted)
    cases outcome with
    | duplicate s addresses =>
      cases RustSearchSuccessor.Attempt.duplicate.inj reply
      obtain ⟨physical,next,image,kept⟩ := ih (cursor := cursor.next s addresses) (q := q)
        ⟨after,rest,count,congrArg Nat.succ atCursor.observations⟩ nextWorld nextRoute
      exact ⟨physical,.duplicate live ran attempted next,image,kept⟩
    | limit s addresses | queued id s addresses => simp [NativeUseSearchCommit14.Outcome.abstract] at reply
  | @enqueue before middle letter later result id allowed attempted tail ih =>
    have live := Nat.lt_of_not_ge allowed
    obtain ⟨_,_,room,writeFrame⟩ := checks.ready cursor q before letter later atCursor snapshot reached live
    obtain ⟨key,outcome,ran,logical,after,rest,count⟩ := room.executes im keys advance program atCursor live
    have nextWorld := (after_prepared im keys advance program checks.directFrame atCursor snapshot live room writeFrame ran after).2
    have nextRoute := checks.next cursor q before letter later key outcome atCursor reached live ran logical
    have reply := Option.some.inj (logical.symm.trans attempted)
    cases outcome with
    | queued assigned s addresses =>
      obtain ⟨sameId,isMiddle⟩ := RustSearchSuccessor.Attempt.queued.inj reply
      subst id middle
      let nextQ := NativeUseSearchQueuePush14.extended ((ctx.allocation cursor.observations).successor.queue.descriptor q)
      obtain ⟨physical,next,image,kept⟩ := ih (cursor := cursor.next s addresses) (q := nextQ)
        ⟨after,rest,count,congrArg Nat.succ atCursor.observations⟩ nextWorld nextRoute
      exact ⟨physical,.queued live ran attempted next,image,kept⟩
    | limit s addresses | duplicate s addresses => simp [NativeUseSearchCommit14.Outcome.abstract] at reply

theorem route_of_checks {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (checks : Checks ctx places limit cap deadline timeout initial extra) :
    Route ctx places limit cap deadline timeout initial extra (fun _ _ _ _ => True) := by
  refine ⟨checks.scale,checks.directFrame,?_,?_,?_⟩
  · intro c ring b l ls held stable _
    exact NativeUseSearchReadCheck14.check_sound (checks.read c ring b l ls held stable)
  · intro c ring b l ls held stable _ live
    exact prepared im keys advance program checks held stable live
  · intro c ring b l ls key result _ _ _ _ _
    cases result <;> trivial

theorem trace {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (checks : Checks ctx places limit cap deadline timeout initial extra)
    {before : RustSearchInit.State query} {letters : List Scalar} {result : RustSearchExpand.Result query}
    (semantic : RustSearchExpand.PrefixTrace ctx.profile cap ctx.parent deadline ctx.clock before letters result)
    {cursor : Cursor} {q : Descriptor} (atCursor : CursorAt ctx cursor q before letters)
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before) :
    ∃ physical, Trace ctx cap deadline cursor before letters physical result ∧ ImageAt ctx physical result ∧
      Keeps ctx places limit cap timeout initial extra (NativeUseSearchDrive14.scanned physical) := by
  exact trace_of_route im keys advance program (route_of_checks im keys advance program checks)
    semantic atCursor snapshot trivial

end RegexRel.SourceMatch.Trust.NativeUseSearchScanFinish14
