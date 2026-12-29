module

public import RegexRel.SourceMatch.Trust.NativeUseSearchScanFinish14
public import RegexRel.SourceMatch.Trust.NativeUseSearchWriteCert14

/-! Check the byte layout only along the reached representative
    scan. The certificate follows the observed candidate branch
    and the corresponding typed successor, without quantifying
    over unrelated heaps or typed stores. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchScanCert14

open MirIntervalBytes14 (Heap)
open NativeLoan14 (Place)
open NativeUseSearchAttemptFrame14 (direct reservation)
open NativeUseSearchBootCheck14 (below)
open NativeUseSearchLayoutCheck14 (Range separated)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchReadCheck14 (graphs owned)
open NativeUseSearchRegister14 (child)
open NativeUseSearchScan14 (Context Cursor head)
open NativeUseSearchScanCheck14 (Snapshot retained)
open NativeUseSearchScanFinish14 (Keeps Route)
open NativeUseSearchScanPlan14 (CursorAt ImageAt Prepared)
open RustSearchMachine (Query)
open RustSearchStorage (nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)

structure Scope {query : Query} (ctx : Context query) (deadline timeout : Nat)
    (extra : List Range) : Prop where
  frame : ctx.frame.Space
  scale : 1000000*timeout = deadline
  directFrame : separated (direct ctx) (retained ctx extra) = true

def candidate {query : Query} (ctx : Context query) (places : List Place) (limit cap : Nat)
    (extra : List Range) (cursor : Cursor) (q : Descriptor) : Bool :=
  match VecHeader14.read cursor.state.bytes ctx.layout.storage.table,
    NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
      ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views with
  | some h,some (.advanced result letter _) =>
    NativeUseSearchWriteCert14.check ctx.program ctx.service result.state ctx.layout q h cursor.addresses
      (ctx.allocation cursor.observations) ctx.parent cap letter result.key &&
    below limit (reservation ctx cursor q h result.key) &&
    separated (reservation ctx cursor q h result.key)
      ((owned result.state places ++ graphs result.state query ctx.views) ++ retained ctx extra)
  | _,_ => false

def readCheck {query : Query} (ctx : Context query) (places : List Place) (limit : Nat)
    (cursor : Cursor) (q : Descriptor) : Bool :=
  NativeUseSearchReadCheck14.check cursor.state ctx.layout q cursor.addresses places limit query ctx.views

def check {query : Query} (ctx : Context query) (places : List Place) (limit cap deadline : Nat) (extra : List Range) :
    List Scalar → Cursor → Descriptor → RustSearchInit.State query → Bool
  | [], _, _, _ => true
  | letter::tail, cursor, q, before =>
    readCheck ctx places limit cursor q &&
    if ctx.clock cursor.observations < deadline then
      decide (before.generated+1 < 2^64) && candidate ctx places limit cap extra cursor q &&
      match head ctx cursor, RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter with
      | some (.attempted (.duplicate s addresses) _ _),some (.duplicate after) =>
        check ctx places limit cap deadline extra tail (cursor.next s addresses) q after
      | some (.attempted (.queued _ s addresses) _ _),some (.queued _ after) =>
        let nextQ := NativeUseSearchQueuePush14.extended ((ctx.allocation cursor.observations).successor.queue.descriptor q)
        check ctx places limit cap deadline extra tail (cursor.next s addresses) nextQ after
      | some (.attempted (.limit _ _) _ _),some (.limit _) => true
      | _,_ => false
    else true

theorem read_true {query : Query} {ctx : Context query} {places : List Place} {limit cap deadline : Nat}
    {extra : List Range} {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query}
    {letter : Scalar} {tail : List Scalar}
    (ok : check ctx places limit cap deadline extra (letter::tail) cursor q before = true) :
    readCheck ctx places limit cursor q = true :=
  (Bool.and_eq_true_iff.mp ok).1

theorem when_live {query : Query} {ctx : Context query} {places : List Place} {limit cap deadline : Nat}
    {extra : List Range} {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query}
    {letter : Scalar} {tail : List Scalar}
    (timely : ctx.clock cursor.observations < deadline)
    (ok : check ctx places limit cap deadline extra (letter::tail) cursor q before = true) :
    (before.generated+1 < 2^64 ∧ candidate ctx places limit cap extra cursor q = true) ∧
    (match head ctx cursor, RustSearchSuccessor.attempt ctx.profile cap (RustSearchExpand.poll before) ctx.parent letter with
    | some (.attempted (.duplicate s addresses) _ _),some (.duplicate after) =>
      check ctx places limit cap deadline extra tail (cursor.next s addresses) q after
    | some (.attempted (.queued _ s addresses) _ _),some (.queued _ after) =>
      let nextQ := NativeUseSearchQueuePush14.extended ((ctx.allocation cursor.observations).successor.queue.descriptor q)
      check ctx places limit cap deadline extra tail (cursor.next s addresses) nextQ after
    | some (.attempted (.limit _ _) _ _),some (.limit _) => true
    | _,_ => false) = true := by
  simp only [check,timely,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

theorem prepared {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    {cursor : Cursor} {q : Descriptor} {before : RustSearchInit.State query} {letter : Scalar} {tail : List Scalar}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (scope : Scope ctx deadline timeout extra)
    (atCursor : CursorAt ctx cursor q before (letter::tail))
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before)
    (ok : check ctx places limit cap deadline extra (letter::tail) cursor q before = true)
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
  have livePhysical : ctx.clock cursor.observations < deadline := atCursor.observations.symm ▸ live
  have liveChecks := (when_live livePhysical ok).1
  have readSound := NativeUseSearchReadCheck14.check_sound (read_true ok)
  have candidateChecks (t key) (computed : RustSearchMachine.step query ctx.profile node.key letter = some key)
      (advanced : NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
        ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
        some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1))) :
      (NativeUseSearchWriteCert14.check ctx.program ctx.service t ctx.layout q h cursor.addresses
        (ctx.allocation cursor.observations) ctx.parent cap letter key = true ∧
        below limit (reservation ctx cursor q h key) = true) ∧
        separated (reservation ctx cursor q h key) ((owned t places ++ graphs t query ctx.views) ++ retained ctx extra)
          = true := by
    simpa only [candidate,header,advanced,Bool.and_eq_true] using liveChecks.2
  refine ⟨h,node,NativeUseSearchCandidateLayout14.prepared_of_checks im keys advance program scope.frame
    readImage selected admitted (read_true ok) scope.scale livePhysical liveChecks.1 slots snapshot.ready.queue ?_,
    fun t k computed advanced => ⟨(candidateChecks t k computed advanced).1.2,(candidateChecks t k computed advanced).2⟩⟩
  intro t k computed advanced
  have write := (candidateChecks t k computed advanced).1.1
  rw [program] at write ⊢
  have generated := NativeUseSearchCandidateLayout14.generated_image im ctx.profile scope.frame readImage selected
    readSound (scope.scale.symm ▸ livePhysical) liveChecks.1 computed (advance ▸ advanced)
  have validKey := (RustSearchMachine.key_step_correct query ctx.profile node.key admitted letter)
  obtain ⟨key,ran,valid,_⟩ := validKey
  cases Option.some.inj (ran.symm.trans computed)
  exact NativeUseSearchWriteCert14.sound keys ctx.service generated.1 generated.2
    (NativeUseSearchWriteCheck14.bounded snapshot.graphs valid) write

theorem route {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (scope : Scope ctx deadline timeout extra) :
    Route ctx places limit cap deadline timeout initial extra
      (fun cursor q before letters => check ctx places limit cap deadline extra letters cursor q before = true) := by
  refine ⟨scope.scale,scope.directFrame,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ ok
    exact NativeUseSearchReadCheck14.check_sound (read_true ok)
  · intro _ _ _ _ _ atCursor snapshot ok live
    exact prepared im keys advance program scope atCursor snapshot ok live
  · intro cursor q before letter tail key outcome atCursor ok live ran typed
    have next := (when_live (atCursor.observations.symm ▸ live) ok).2
    rw [ran,typed] at next
    cases outcome <;> first | exact next | trivial

theorem trace {raw manifest keyRows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query} {places : List Place}
    {limit cap deadline timeout : Nat} {initial : Heap} {extra : List Range}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (scope : Scope ctx deadline timeout extra)
    {before : RustSearchInit.State query} {letters : List Scalar} {result : RustSearchExpand.Result query}
    (semantic : RustSearchExpand.PrefixTrace ctx.profile cap ctx.parent deadline ctx.clock before letters result)
    {cursor : Cursor} {q : Descriptor} (atCursor : CursorAt ctx cursor q before letters)
    (snapshot : Snapshot ctx places limit cap timeout initial extra cursor before)
    (ok : check ctx places limit cap deadline extra letters cursor q before = true) :
    ∃ physical, NativeUseSearchScan14.Trace ctx cap deadline cursor before letters physical result ∧
      ImageAt ctx physical result ∧ Keeps ctx places limit cap timeout initial extra (NativeUseSearchDrive14.scanned physical) :=
  NativeUseSearchScanFinish14.trace_of_route im keys advance program (route im keys advance program scope)
    semantic atCursor snapshot ok

end RegexRel.SourceMatch.Trust.NativeUseSearchScanCert14
