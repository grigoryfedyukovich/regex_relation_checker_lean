module

public import RegexRel.SourceMatch.Trust.NativeUseSearchAttemptFrame14
public import RegexRel.SourceMatch.Trust.NativeUseSearchCandidateLayout14

/-! Reduce a whole representative scan to finite memory checks at
    each reached candidate. The graph, census, configuration words
    and logical readiness are preserved between candidates. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchScanCheck14

open MirIntervalBytes14 (Heap)
open NativeLoan14 (Place)
open NativeUseSearchAttemptFrame14 (direct reservation Preserved)
open NativeUseSearchBootCheck14 (below)
open NativeUseSearchLayoutCheck14 (Covered Range separated)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (GraphsAt)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchReadCheck14 (graphs owned)
open NativeUseSearchScan14 (Context Cursor head)
open NativeUseSearchScanPlan14 (CursorAt ClockAt Geometry Prepared)
open NativeUseSearchRegister14 (child outcomeState)
open RustSearchMachine (Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)
open VecHeader14 (Header)

def retained {query : Query} (ctx : Context query) (extra : List Range) : List Range :=
  extra ++ [⟨ctx.layout.clock.address,8⟩,⟨ctx.layout.storage.stateLimit,8⟩]

structure Snapshot {query : Query} (ctx : Context query) (places : List Place)
    (limit cap timeout : Nat) (initial : Heap) (extra : List Range)
    (cursor : Cursor) (before : RustSearchInit.State query) : Prop where
  valid : NativeCensus14.Valid cursor.state.bytes cursor.state.owners places limit
  graphs : GraphsAt cursor.state places query ctx.views
  clock : WordAt cursor.state.bytes ctx.layout.clock.address timeout
  stateLimit : WordAt cursor.state.bytes ctx.layout.storage.stateLimit cap
  kept : ∀ p, Covered extra p → cursor.state.bytes p = initial p
  ready : RustSearchExpand.Ready ctx.profile cap before
  parent : ∃ node, nodeAt before.store ctx.parent = some node

structure Checks {query : Query} (ctx : Context query) (places : List Place)
    (limit cap deadline timeout : Nat) (initial : Heap) (extra : List Range) : Prop where
  frame : ctx.frame.Space
  scale : 1000000*timeout = deadline
  directFrame : separated (direct ctx) (retained ctx extra) = true
  read : ∀ cursor q before letter tail,
    CursorAt ctx cursor q before (letter::tail) →
    Snapshot ctx places limit cap timeout initial extra cursor before →
    NativeUseSearchReadCheck14.check cursor.state ctx.layout q cursor.addresses places limit query ctx.views = true
  counterFits : ∀ cursor q before letter tail,
    CursorAt ctx cursor q before (letter::tail) →
    Snapshot ctx places limit cap timeout initial extra cursor before →
    ctx.clock before.observations < deadline → before.generated+1 < 2^64
  write : ∀ cursor q before letter tail h node,
    CursorAt ctx cursor q before (letter::tail) →
    Snapshot ctx places limit cap timeout initial extra cursor before →
    ctx.clock before.observations < deadline →
    VecHeader14.read cursor.state.bytes ctx.layout.storage.table = some h →
    nodeAt before.store ctx.parent = some node →
    ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
      NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
        ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
        some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
      NativeUseSearchWriteCheck14.Checks ctx.program t ctx.layout q h cursor.addresses (ctx.allocation cursor.observations)
        (RustSearchExpand.poll before) ctx.parent cap letter key ∧
      below limit (reservation ctx cursor q h key) = true ∧
      separated (reservation ctx cursor q h key) ((owned t places ++ graphs t query ctx.views) ++ retained ctx extra) = true

theorem ClockAt.of_snapshot {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    {cursor : Cursor} {before : RustSearchInit.State query}
    (checks : Checks ctx places limit cap deadline timeout initial extra)
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before) :
    ClockAt ctx cursor deadline timeout := by
  refine ⟨snapshot.clock,checks.scale,?_⟩
  intro p lo hi
  have hit : Covered (retained ctx extra) p := ⟨⟨ctx.layout.clock.address,8⟩,by simp [retained],lo,hi⟩
  exact NativeUseSearchLayoutCheck14.avoids_of_separated checks.directFrame hit (NativeUseSearchReadCheck14.pointerWrite _)
    (by simp [direct])

theorem prepared {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query} {letter : Scalar} {tail : List Scalar}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (checks : Checks ctx places limit cap deadline timeout initial extra)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before)
    (live : ctx.clock before.observations < deadline) :
    ∃ h node, Prepared ctx cursor q before letter tail cap deadline h places limit timeout node ∧
      ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
        NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
          ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
          some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
        below limit (reservation ctx cursor q h key) = true ∧
        separated (reservation ctx cursor q h key) ((owned t places ++ graphs t query ctx.views) ++ retained ctx extra) =
          true := by
  obtain ⟨node,selected⟩ := snapshot.parent
  obtain ⟨h,header,_,_,_⟩ := atCursor.physical.nodes.keys.entries
  have admitted : RustSearchMachine.Valid query node.key :=
    snapshot.ready.store.admitted _ ((snapshot.ready.store.synchronized _).mpr
      (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? selected))))
  have length := snapshot.ready.counts
  have nodeBound : before.store.nodes.length ≤ cap := snapshot.ready.store.nodesFit
  have slots : before.store.visited.length < (RustSearchStorage.forCap cap).visited := by
    change before.store.visited.length < cap+1
    omega
  have readImage : NativeUseSearchAttempt14.Readable cursor.state ctx.layout q h cursor.addresses
      places limit cap timeout query ctx.views (RustSearchExpand.poll before) (letter::tail) :=
    ⟨⟨snapshot.valid.heap,snapshot.valid.fence,snapshot.graphs,atCursor.physical.nodes.keys⟩,
      atCursor.physical,header,snapshot.stateLimit,snapshot.clock,atCursor.counter,atCursor.letters⟩
  let writeChecks := checks.write cursor q before letter tail h node atCursor snapshot live header selected
  exact ⟨h,node,NativeUseSearchCandidateLayout14.prepared_of_checks im keys advance program checks.frame
    readImage selected admitted (checks.read cursor q before letter tail atCursor snapshot)
    checks.scale (atCursor.observations.symm ▸ live) (checks.counterFits cursor q before letter tail atCursor snapshot live)
    slots snapshot.ready.queue (fun t k computed executed => (writeChecks t k computed executed).1),
    fun t k computed executed => (writeChecks t k computed executed).2⟩

theorem continuedState {query : Query} {ctx : Context query} {cap deadline : Nat}
    {before after : RustSearchInit.State query} {letter : Scalar}
    (ready : RustSearchExpand.Ready ctx.profile cap before)
    (parent : ∃ node, nodeAt before.store ctx.parent = some node)
    (live : ctx.clock before.observations < deadline)
    (attempted : RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
        some (.duplicate after) ∨
      ∃ id, RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter =
        some (.queued id after)) :
    RustSearchExpand.Ready ctx.profile cap after ∧ ∃ node, nodeAt after.store ctx.parent = some node := by
  obtain ⟨node,picked⟩ := parent
  have runs : RustSearchExpand.run ctx.profile cap ctx.parent deadline ctx.clock [letter] before =
      some (.complete after) := by
    rcases attempted with duplicate | ⟨id,queued⟩
    · simp [RustSearchExpand.run,Nat.not_le_of_gt live,duplicate]
    · simp [RustSearchExpand.run,Nat.not_le_of_gt live,queued]
  obtain ⟨r,ran,account⟩ := RustSearchExpand.expand_prefix_invariant ctx.profile cap ctx.parent deadline
    (before.generated+1) ctx.clock [letter] before node ready picked (by simp)
  cases Option.some.inj (ran.symm.trans runs)
  have parentIndex := (List.getElem?_eq_some_iff.mp picked).1
  exact ⟨account.1,node,(account.2.1.2 ctx.parent parentIndex).trans picked⟩

theorem publishedKey_unique {query : Query} {l : NativeUseSearchCommit14.Layout}
    {q : Descriptor} {plan : NativeUseSearchPublish14.Plan} {before : RustSearchInit.State query}
    {payload : NativeUseSearchAppend14.Child} {first second : RustSearchMachine.Key query}
    {s : NativeDomainOwners14.State} {addresses : List Nat} {id : Nat}
    (a : NativeUseSearchCommitGrowth14.After l q plan before payload first (.queued id s addresses))
    (b : NativeUseSearchCommitGrowth14.After l q plan before payload second (.queued id s addresses)) :
    first = second := by
  have left := NativeUseSearchKey14.from_node (id := before.store.nodes.length) a.nodes.keys
    (node := ⟨first,some (payload.parent,payload.scalar)⟩)
    (by simp [nodeAt,NativeUseSearchCommit14.Outcome.abstract,NativeUseSearchCommitGrowth14.Attempt.store])
  have right := NativeUseSearchKey14.from_node (id := before.store.nodes.length) b.nodes.keys
    (node := ⟨second,some (payload.parent,payload.scalar)⟩)
    (by simp [nodeAt,NativeUseSearchCommit14.Outcome.abstract,NativeUseSearchCommitGrowth14.Attempt.store])
  exact Option.some.inj (left.symm.trans right)

theorem after_prepared {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {h : Header} {node : Node query} {initial : Heap} {extra : List Range}
    {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query} {letter : Scalar} {tail : List Scalar}
    {key : RustSearchMachine.Key query} {outcome : NativeUseSearchCommit14.Outcome}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (directFrame : separated (direct ctx) (retained ctx extra) = true)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before)
    (live : ctx.clock before.observations < deadline)
    (room : Prepared ctx cursor q before letter tail cap deadline h places limit timeout node)
    (writeFrame : ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
      NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
        ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
        some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
      below limit (reservation ctx cursor q h key) = true ∧
      separated (reservation ctx cursor q h key) ((owned t places ++ graphs t query ctx.views) ++ retained ctx extra) =
        true)
    (actual : head ctx cursor = some (.attempted outcome letter (before.generated+1)))
    (after : NativeUseSearchCommitGrowth14.After ctx.layout.storage q (ctx.allocation cursor.observations).successor
      (RustSearchExpand.poll before) (child (ctx.allocation cursor.observations) ctx.parent letter) key outcome) :
    Preserved ctx cursor (outcomeState outcome) places limit (retained ctx extra) ∧
    NativeUseSearchScanPlan14.continued ctx cursor q before letter tail key outcome
      (fun next _ logical _ => Snapshot ctx places limit cap timeout initial extra next logical) := by
  have stable := NativeUseSearchAttemptFrame14.live im keys advance program atCursor room snapshot.valid live
    directFrame writeFrame actual
  refine ⟨stable,?_⟩
  obtain ⟨chosen,reply,ran,read,chosenImage,_,_⟩ := room.executes im keys advance program atCursor live
  have equal := NativeUseSearchAttempt14.Result.attempted.inj (Option.some.inj (ran.symm.trans actual))
  cases equal.1
  have clock := SameBytes.word (fun p lo hi => stable.extra p
    ⟨⟨ctx.layout.clock.address,8⟩,by simp [retained],lo,hi⟩) snapshot.clock
  have capWord := SameBytes.word (fun p lo hi => stable.extra p
    ⟨⟨ctx.layout.storage.stateLimit,8⟩,by simp [retained],lo,hi⟩) snapshot.stateLimit
  have framed (p : Nat) (part : Covered extra p) : (outcomeState outcome).bytes p = initial p := by
    obtain ⟨r,member,inside⟩ := part
    exact (stable.extra p ⟨r,List.mem_append_left _ member,inside⟩).trans (snapshot.kept p ⟨r,member,inside⟩)
  cases outcome with
  | limit state addresses => trivial
  | duplicate state addresses =>
    have kept := continuedState snapshot.ready snapshot.parent live (Or.inl read)
    exact ⟨stable.valid,stable.graphs,clock,capWord,framed,kept.1,kept.2⟩
  | queued id state addresses =>
    have keyEq := publishedKey_unique chosenImage after
    subst chosen
    have kept := continuedState snapshot.ready snapshot.parent live (Or.inr ⟨id,read⟩)
    exact ⟨stable.valid,stable.graphs,clock,capWord,framed,kept.1,kept.2⟩

theorem after_live {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query} {letter : Scalar} {tail : List Scalar}
    {key : RustSearchMachine.Key query} {outcome : NativeUseSearchCommit14.Outcome}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (checks : Checks ctx places limit cap deadline timeout initial extra)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before)
    (actual : head ctx cursor = some (.attempted outcome letter (before.generated+1)))
    (after : NativeUseSearchCommitGrowth14.After ctx.layout.storage q (ctx.allocation cursor.observations).successor
      (RustSearchExpand.poll before) (child (ctx.allocation cursor.observations) ctx.parent letter) key outcome) :
    Preserved ctx cursor (outcomeState outcome) places limit (retained ctx extra) ∧
    NativeUseSearchScanPlan14.continued ctx cursor q before letter tail key outcome
      (fun next _ logical _ => Snapshot ctx places limit cap timeout initial extra next logical) := by
  have live : ctx.clock before.observations < deadline := by
    by_contra expired
    have late : 1000000*timeout ≤ ctx.clock cursor.observations := by
      rw [checks.scale,atCursor.observations]
      omega
    have clock := ClockAt.of_snapshot checks snapshot
    obtain ⟨item,ran,_,_,_⟩ := NativeUseSearchAttempt14.run_timeout (frame := ctx.frame) (views := ctx.views)
      (parent := ctx.parent) (program := ctx.program) (service := ctx.service) (addresses := cursor.addresses)
      (allocation := ctx.allocation cursor.observations) ctx.advance ctx.profile atCursor.letters clock.word clock.apart late
    have observed : head ctx cursor = some (.timeout item (NativeUseSearchGenerate14.timeoutBlock query)) := ran
    cases Option.some.inj (actual.symm.trans observed)
  obtain ⟨h,node,room,writeFrame⟩ := prepared im keys advance program checks atCursor snapshot live
  exact after_prepared im keys advance program checks.directFrame atCursor snapshot live room writeFrame actual after

theorem geometry {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (checks : Checks ctx places limit cap deadline timeout initial extra) :
    Geometry ctx cap deadline (fun cursor _ before _ => Snapshot ctx places limit cap timeout initial extra cursor before) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro cursor _ before _ _ snapshot
    exact ⟨timeout,ClockAt.of_snapshot checks snapshot⟩
  · intro cursor q before letter tail atCursor snapshot _ p needed
    have read := NativeUseSearchReadCheck14.check_sound (checks.read cursor q before letter tail atCursor snapshot)
    rcases needed with state | ⟨lo,hi⟩
    · exact (NativeUseSearchReadCheck14.separate read (Or.inr (Or.inl state))).1
    · exact NativeUseSearchReadCheck14.counter_apart read lo hi
  · intro cursor q before letter tail atCursor snapshot live
    obtain ⟨h,node,ready,_⟩ := prepared im keys advance program checks atCursor snapshot live
    exact ⟨h,places,limit,timeout,node,ready⟩
  · intro cursor q before letter tail atCursor snapshot key outcome got after _ _
    exact (after_live im keys advance program checks atCursor snapshot got after).2

end RegexRel.SourceMatch.Trust.NativeUseSearchScanCheck14
