module

public import RegexRel.SourceMatch.Trust.NativeUseSearchReadCheck14

/-! Assemble a reachable candidate's verification conditions from
    the checked read and write reservations. In particular the
    byte-level store after generation is derived rather than supplied. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchCandidateLayout14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeUseSearchAttempt14 (Layout Readable)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (Views Frame)
open NativeUseSearchQueue14 (Descriptor)
open RustSearchMachine (Key Profile Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked.CapturedKeys14 (Image)
open VecHeader14 (Header)

theorem generated_image {bytes manifest} (im : NativeUseSearchNext14.Image bytes manifest)
    {query : Query} {before : RustSearchInit.State query} {s t : State}
    {l : Layout} {q : Descriptor} {h : Header} {addresses : List Nat} {places : List Place}
    {limit states timeout parent elapsed : Nat} {views : Views query} {frame : Frame}
    {node : Node query} {key : Key query} {letter : Scalar} {tail : List Scalar}
    (profile : Profile query) (frameRoom : frame.Space)
    (image : Readable s l q h addresses places limit states timeout query views before (letter::tail))
    (selected : nodeAt before.store parent = some node)
    (checks : NativeUseSearchReadCheck14.Checks s l q addresses places limit query views)
    (timely : elapsed < 1000000*timeout) (fits : before.generated+1 < 2^64)
    (computed : RustSearchMachine.step query profile node.key letter = some key)
    (actual : NativeUseSearchGenerate14.run im.step.advance.plan frame l.storage.table parent l.iterator l.generated
      l.clock elapsed s query profile views =
      some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1))) :
    StateAt t l.storage q addresses before.store ∧ VecHeader14.read t.bytes l.storage.table = some h := by
  obtain ⟨item,result,loaded,_,_,ran,_,restored⟩ :=
    NativeUseSearchGenerate14.run_live im profile frameRoom image.graph selected image.letters image.clock
      image.generated timely fits (fun _ lo hi => NativeUseSearchReadCheck14.clock_apart checks lo hi)
      (fun _ lo hi => NativeUseSearchReadCheck14.counter_apart checks lo hi)
      (fun _ needed => NativeUseSearchReadCheck14.separate checks (Or.inl needed))
  simp only [computed,Option.map_some] at ran
  have equal := NativeUseSearchGenerate14.Outcome.advanced.inj (Option.some.inj (actual.symm.trans ran))
  have stateEq : t = result := congrArg NativeUseSearchNext14.StepResult.state equal.1
  subst result
  obtain ⟨next,loadedAgain,_,_,_,frameNext⟩ := NativeUseSearchIterator14.next_some image.letters
  have same : next = item := Option.some.inj (Option.some.inj (loadedAgain.symm.trans loaded))
  subst next
  have preserved (p : Nat) (live : NativeUseSearchRegister14.Protected s l.storage q addresses query p) :
      t.bytes p = s.bytes p := by
    have apart := NativeUseSearchReadCheck14.separate checks (Or.inr live)
    rw [restored.bytes]
    exact (NativeUseSearchGenerate14.increment_frame apart.2).trans (frameNext p apart.1)
  have header : SameBytes s.bytes t.bytes l.storage.table 24 :=
    fun p lo hi => preserved p (Or.inl (Or.inl (Or.inl ⟨lo,hi⟩)))
  exact ⟨NativeUseSearchRegister14.state_frame image.physical (fun p live => preserved p (Or.inl live)),
    header.read_header.trans image.header⟩

theorem prepared_of_checks {bytes manifest rows} (im : NativeUseSearchNext14.Image bytes manifest)
    (keys : Image rows) {query : Query} {ctx : NativeUseSearchScan14.Context query}
    {cursor : NativeUseSearchScan14.Cursor} {q : Descriptor} {h : Header}
    {places : List Place} {limit cap deadline timeout : Nat}
    {before : RustSearchInit.State query} {node : Node query} {letter : Scalar} {tail : List Scalar}
    (advance : ctx.advance = im.step.advance.plan) (program : ctx.program = keys.program)
    (frameRoom : ctx.frame.Space)
    (image : Readable cursor.state ctx.layout q h cursor.addresses places limit cap timeout
      query ctx.views (RustSearchExpand.poll before) (letter::tail))
    (selected : nodeAt before.store ctx.parent = some node)
    (valid : RustSearchMachine.Valid query node.key)
    (checked : NativeUseSearchReadCheck14.check cursor.state ctx.layout q cursor.addresses places limit query ctx.views =
      true)
    (clock : 1000000*timeout = deadline)
    (timely : ctx.clock cursor.observations < deadline)
    (fits : before.generated+1 < 2^64)
    (visitedRoom : before.store.visited.length < (RustSearchStorage.forCap cap).visited)
    (queueRoom : before.store.queue.length ≤ before.store.nodes.length)
    (writeChecks : ∀ t key, RustSearchMachine.step query ctx.profile node.key letter = some key →
      NativeUseSearchGenerate14.run ctx.advance ctx.frame ctx.layout.storage.table ctx.parent ctx.layout.iterator
        ctx.layout.generated ctx.layout.clock (ctx.clock cursor.observations) cursor.state query ctx.profile ctx.views =
        some (.advanced ⟨t,key,NativeUseSearchNext14.stepBlock query⟩ letter (before.generated+1)) →
      NativeUseSearchWriteCheck14.Checks ctx.program t ctx.layout q h cursor.addresses
        (ctx.allocation cursor.observations) (RustSearchExpand.poll before) ctx.parent cap letter key) :
    NativeUseSearchScanPlan14.Prepared ctx cursor q before letter tail cap deadline h places limit timeout node := by
  let checks := NativeUseSearchReadCheck14.check_sound checked
  refine ⟨frameRoom,image,
    ⟨image.clock,clock,fun _ lo hi => NativeUseSearchReadCheck14.clock_apart checks lo hi⟩,selected,valid,fits,
    (fun _ lo hi => NativeUseSearchReadCheck14.counter_apart checks lo hi),
    (fun _ next _ live => NativeUseSearchReadCheck14.iterator_apart checks next live),
    (fun _ needed => NativeUseSearchReadCheck14.separate checks needed),visitedRoom,queueRoom,?_⟩
  intro t key computed stored
  have ran := stored
  rw [advance] at ran
  have live := clock.symm ▸ timely
  obtain ⟨physical,header⟩ := generated_image im ctx.profile frameRoom image selected checks live fits computed ran
  have chosen := writeChecks t key computed stored
  rw [program] at chosen ⊢
  exact NativeUseSearchWriteCheck14.writes keys physical header chosen

end RegexRel.SourceMatch.Trust.NativeUseSearchCandidateLayout14
