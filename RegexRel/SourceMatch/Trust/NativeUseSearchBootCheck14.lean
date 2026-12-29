module

public import RegexRel.SourceMatch.Trust.NativeUseSearchHeadCheck14

/-! Produce the initial search world from checked allocations. The
    root's writes are bounded below the scratch mark and separate
    from the compiled graph, label owners, acceptance needles and
    search configuration. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchBootCheck14

open NativeDomainOwners14 (State)
open NativeJointScoped14 (replace)
open NativeParserStore14 (Arena)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchDrive14 (Context Cursor)
open NativeUseSearchHeadPlan14 (Geometry)
open NativeUseSearchLayoutCheck14 (Avoids Covered Range avoids_of_separated keyRegions separated)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchWriteCheck14 (keyWrites)
open RustSearchMachine (Key Query)
open SourceRelation.Checked.CapturedKeys14 (Image Program)

def rootWrites (query : Query) (layout : NativeUseSearchRoot14.Layouts) : List Range :=
  (NativeUseSearchRoot14.writes query layout).map (fun w => ⟨w.base,w.bytes.length⟩)

theorem root_outside {query : Query} {layout : NativeUseSearchRoot14.Layouts} {p : Nat}
    (away : Avoids (rootWrites query layout) p) : NativeUseSearchRoot14.Outside query layout p :=
  fun w member => away ⟨w.base,w.bytes.length⟩ (List.mem_map_of_mem member)

def initWrites (layout : NativeUseSearchInit14.Layout) (query : Query) (key : Key query) : List Range :=
  (keyWrites layout.keys.temporary query key ++ keyWrites layout.keys.visited query key) ++ rootWrites query layout.root

def below (mark : Nat) (regions : List Range) : Bool :=
  regions.all (fun r => decide (r.base+r.width ≤ mark))

theorem above_avoids {mark p : Nat} {regions : List Range} (bound : below mark regions = true)
    (high : mark ≤ p) : Avoids regions p :=
  fun r seen => Or.inr ((of_decide_eq_true (List.all_eq_true.mp bound r seen) : r.base+r.width ≤ mark).trans high)

theorem contained_below {mark p : Nat} {regions : List Range} (bound : below mark regions = true)
    (seen : Covered regions p) : p < mark := by
  obtain ⟨r,member,_,hi⟩ := seen
  exact hi.trans_le (of_decide_eq_true (List.all_eq_true.mp bound r member))

def keptReads {query : Query} {rows : List String} (ctx : Context query rows) (arena : Arena) : List Range :=
  ((NativeUseSearchReadCheck14.owned arena.u arena.kept ++
    NativeUseSearchReadCheck14.graphs arena.u query ctx.scan.views) ++
      NativeUseSearchHeadCheck14.needles query ctx.scan.views) ++
    [⟨ctx.scan.layout.storage.stateLimit,8⟩,⟨ctx.scan.layout.clock.address,8⟩]

structure Fit {query : Query} {rows : List String} (ctx : Context query rows) (program : Program)
    (arena : Arena) (layout : NativeUseSearchInit14.Layout) (key : Key query) : Prop where
  root : NativeUseSearchRoot14.Geometry query layout.root
  bounded : NativeUseSearchKeyClone14.Bounded query key
  source : NativeUseSearchKeyClone14.Room layout.keys.temporary query key
  inlineKey : NativeUseSearchKeyClone14.Room layout.keys.visited query key
  clone : NativeUseSearchWriteCheck14.noCloneAlias arena.u layout.keys key = true
  retain : match NativeUseSearchRegister14.stage program query arena.u layout.keys key with
    | none => False
    | some t =>
      separated (rootWrites query layout.root)
        (keyRegions query t layout.source.base ++ keyRegions query t layout.root.nodeData) = true
  frame : separated (initWrites layout query key) (keptReads ctx arena) = true
  below : below arena.limit (initWrites layout query key) = true

theorem init_geometry {query : Query} {rows : List String} {ctx : Context query rows} {program : Program}
    {arena : Arena} {layout : NativeUseSearchInit14.Layout} {key : Key query}
    (fits : Fit ctx program arena layout key) :
    NativeUseSearchInit14.Geometry program arena.u layout key := by
  refine ⟨fits.root,⟨fits.bounded,fits.source,fits.inlineKey,?_⟩,?_,?_⟩
  · intro t ran p live
    have distinct := fits.clone
    simp only [NativeUseSearchWriteCheck14.noCloneAlias,ran] at distinct
    exact NativeUseSearchWriteCheck14.avoids_key
      (avoids_of_separated distinct (NativeUseSearchLayoutCheck14.key_covered live))
  · intro t ran p live
    obtain ⟨r,member,inside⟩ := NativeUseSearchLayoutCheck14.key_covered live
    have separate := fits.retain
    simp only [ran] at separate
    exact root_outside (avoids_of_separated separate ⟨r,List.mem_append_right _ member,inside⟩)
  · intro t ran p live
    obtain ⟨r,member,inside⟩ := NativeUseSearchLayoutCheck14.key_covered live
    have separate := fits.retain
    simp only [ran] at separate
    exact root_outside (avoids_of_separated separate ⟨r,List.mem_append_left _ member,inside⟩)

structure Initial {query : Query} {rows : List String} (ctx : Context query rows) (cursor : Cursor)
    (ring : NativeUseSearchQueue14.Descriptor) (cap timeout : Nat) (before : RustSearchInit.State query) :
    Prop where
  valid : cursor.arena.Valid
  graphs : NativeUseSearchNext14.GraphsAt cursor.arena.u cursor.arena.kept query ctx.scan.views
  head : Geometry ctx cursor ring timeout before
  ready : RustSearchExpand.Ready ctx.scan.profile cap before
  counter : WordAt cursor.arena.u.bytes ctx.scan.layout.generated before.generated
  stateLimit : WordAt cursor.arena.u.bytes ctx.scan.layout.storage.stateLimit cap

theorem boot {keyRows rows} (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {arena : Arena} {layout : NativeUseSearchInit14.Layout}
    {views : NativeUseSearchStart14.Views query} {cap timeout : Nat}
    (program : ctx.scan.program = keys.program)
    (storage : ctx.scan.layout.storage = layout.root.storage)
    (counterAddr : ctx.scan.layout.generated = layout.root.counter)
    (valid : arena.Valid)
    (graphs : NativeUseSearchNext14.GraphsAt arena.u arena.kept query ctx.scan.views)
    (needles : NativeUseSearchAccept14.NeedlesAt arena.u query ctx.scan.views)
    (stateLimit : WordAt arena.u.bytes ctx.scan.layout.storage.stateLimit cap)
    (clock : WordAt arena.u.bytes ctx.scan.layout.clock.address timeout)
    (start : NativeUseSearchStart14.At arena.u query views) (positive : 0 < cap)
    (fits : ∀ key, RustSearchMachine.start query ctx.scan.profile = some key →
      Fit ctx keys.program arena layout key)
    (headCheck : ∀ t, NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u layout query
      ctx.scan.profile views = some t →
      NativeUseSearchHeadCheck14.check ctx ⟨replace arena t,[layout.source.base],0⟩ layout.root.queue = true) :
    ∃ t before, NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u layout query
        ctx.scan.profile views = some t ∧
      RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) = some before ∧
      Initial ctx ⟨replace arena t,[layout.source.base],0⟩ layout.root.queue cap timeout before := by
  obtain ⟨key,started,_,_⟩ := RustSearchMachine.start_correct query ctx.scan.profile
  let room := fits key started
  obtain ⟨t,ran,root,_ ,zero,owners,frame⟩ :=
    NativeUseSearchInit14.run_exact keys ctx.scan.service ctx.scan.profile start started (init_geometry room)
  obtain ⟨u,before,_,ranAgain,typed,_,_,obs,physical,_ ,generated,ready,_⟩ :=
    NativeUseSearchInit14.initialize_refines keys ctx.scan.service ctx.scan.profile start positive
      (fun key computed => init_geometry (fits key computed))
  have equal := Option.some.inj (ranAgain.symm.trans ran)
  subst u
  have after : NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u layout query ctx.scan.profile views =
      some t := program.symm ▸ ran
  have keep (p : Nat) (read : Covered (keptReads ctx arena) p) : t.bytes p = arena.u.bytes p := by
    have away := avoids_of_separated room.frame read
    exact frame p (NativeUseSearchWriteCheck14.avoids_key away.left.left)
      (NativeUseSearchWriteCheck14.avoids_key away.left.right) (root_outside away.right)
  have registry : NativeUseSearchFrames14.Frame arena.u t arena.kept := by
    refine ⟨owners,?_⟩
    intro p label
    obtain ⟨r,member,inside⟩ := NativeUseSearchReadCheck14.owned_covered label
    exact keep p ⟨r,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member)),inside⟩
  have fence := registry.fence valid.fence (fun p high =>
    let away := above_avoids room.below high
    frame p (NativeUseSearchWriteCheck14.avoids_key away.left.left)
      (NativeUseSearchWriteCheck14.avoids_key away.left.right) (root_outside away.right))
  have stable := registry.heap valid.heap
  have keepGraph : NativeUseSearchNext14.GraphsAt t arena.kept query ctx.scan.views := by
    apply NativeUseSearchFrames14.graphs_frame graphs valid.heap registry
    intro p graph
    obtain ⟨r,member,inside⟩ := NativeUseSearchReadCheck14.graphs_covered graph
    exact keep p ⟨r,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member)),inside⟩
  have keepNeedles : NativeUseSearchAccept14.NeedlesAt t query ctx.scan.views := by
    apply NativeUseSearchCaller14.needles_frame needles
    intro p needle
    obtain ⟨r,member,inside⟩ := NativeUseSearchHeadCheck14.needle_covered needle
    exact keep p ⟨r,List.mem_append_left _ (List.mem_append_right _ member),inside⟩
  have keepLimit : WordAt t.bytes ctx.scan.layout.storage.stateLimit cap :=
    SameBytes.word (fun p lo hi => keep p ⟨⟨ctx.scan.layout.storage.stateLimit,8⟩,List.mem_append_right _ (by simp),lo,hi⟩)
      stateLimit
  have keepClock : WordAt t.bytes ctx.scan.layout.clock.address timeout :=
    SameBytes.word (fun p lo hi => keep p ⟨⟨ctx.scan.layout.clock.address,8⟩,List.mem_append_right _ (by simp),lo,hi⟩)
      clock
  have active := NativeUseSearchHeadCheck14.geometry (headCheck t after)
    (storage.symm ▸ physical) keepNeedles keepClock obs.symm
  exact ⟨t,before,after,typed,⟨⟨stable,fence,owners.symm ▸ valid.exact⟩,keepGraph,active,
    ready,counterAddr.symm ▸ generated,keepLimit⟩⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchBootCheck14
