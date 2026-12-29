module

public import RegexRel.SourceMatch.Trust.NativeUseSearchDriveCert14

/-! Check root writes and the reached heap layouts for the entire
    native relation worker. The definitive Boolean theorem uses a
    computed finite capacity and clock budget. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchEntryCert14

open MirIntervalBytes14 (Heap readBytes)
open NativeJointScoped14 (replace)
open NativeParserStore14 (Arena)
open NativeUseSearchBootCheck14 (Fit below initWrites keptReads rootWrites)
open NativeUseSearchDrive14 (Context Cursor)
open NativeUseSearchKeyClone14 (Bounded)
open NativeUseSearchLayoutCheck14 (keyRegions separated)
open NativeUseSearchNext14 (GraphsAt Views)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchWriteCert14 (room room_sound)
open NativeUseSearchWriteCheck14 (noCloneAlias)
open RustSearchMachine (Key Query)
open SourceRelation.Checked.CapturedKeys14 (Image Program)

def rootCheck {query : Query} {rows : List String} (ctx : Context query rows) (program : Program)
    (arena : Arena) (layout : NativeUseSearchInit14.Layout) (key : Key query) : Bool :=
  decide (NativeUseSearchRoot14.Geometry query layout.root) &&
    room layout.keys.temporary query key && room layout.keys.visited query key &&
    noCloneAlias arena.u layout.keys key &&
    separated (initWrites layout query key) (keptReads ctx arena) &&
    below arena.limit (initWrites layout query key) &&
    match NativeUseSearchRegister14.stage program query arena.u layout.keys key with
    | none => false
    | some t => separated (rootWrites query layout.root)
        (keyRegions query t layout.source.base ++ keyRegions query t layout.root.nodeData)

theorem root_sound {query : Query} {rows : List String} {ctx : Context query rows} {program : Program}
    {arena : Arena} {layout : NativeUseSearchInit14.Layout} {key : Key query}
    (keyBound : Bounded query key) (ok : rootCheck ctx program arena layout key = true) :
    Fit ctx program arena layout key := by
  simp only [rootCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨root,src⟩,dst⟩,cloned⟩,frame⟩,bound⟩,retained⟩ := ok
  refine ⟨root,keyBound,room_sound src,room_sound dst,cloned,?_,frame,bound⟩
  cases staged : NativeUseSearchRegister14.stage program query arena.u layout.keys key with
  | none => simp [staged] at retained
  | some t => simpa only [staged] using retained

def word (bytes : Heap) (base value : Nat) : Bool :=
  decide (readBytes bytes base 8 = some (VecHeader14.encodeWord value)) && decide (value < 2^64)

theorem word_sound {bytes : Heap} {base value : Nat} (ok : word bytes base value = true) :
    WordAt bytes base value := by
  simp only [word,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2⟩

def needles (bytes : Heap) : (query : Query) → Views query → Bool
  | .single g, view => word bytes (NativeUseSearchAccept14.acceptAddress view) g.accept
  | .product _ g h, (u,v) =>
    word bytes (NativeUseSearchAccept14.acceptAddress u) g.accept &&
      word bytes (NativeUseSearchAccept14.acceptAddress v) h.accept

theorem needles_sound {s : NativeDomainOwners14.State} {query : Query} {views : Views query}
    (ok : needles s.bytes query views = true) : NativeUseSearchAccept14.NeedlesAt s query views := by
  cases query with
  | single _ => exact word_sound ok
  | product _ _ _ =>
    obtain ⟨u,v⟩ := views
    exact ⟨word_sound (Bool.and_eq_true_iff.mp ok).1,word_sound (Bool.and_eq_true_iff.mp ok).2⟩

def frameCheck (frame : NativeUseSearchNext14.Frame) : Bool :=
  decide (frame.base+37 ≤ frame.capacity) && (frame.stack (frame.base+3)).value.isNone &&
    (frame.stack (frame.base+23)).value.isNone && (frame.stack (frame.base+25)).value.isNone &&
    (frame.stack (frame.base+24)).value.isNone

theorem frame_sound {frame : NativeUseSearchNext14.Frame} (ok : frameCheck frame = true) :
    frame.Space := by
  simp only [frameCheck,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨room,scalar⟩,transition⟩,loan⟩,answer⟩ := ok
  exact ⟨room,scalar,transition,loan,answer⟩

def locals {query : Query} {rows : List String} (ctx : Context query rows)
    (arena : Arena) (layout : NativeUseSearchInit14.Layout) (cap timeout : Nat) : Bool :=
  decide (ctx.scan.layout.storage.table = layout.root.storage.table) &&
    decide (ctx.scan.layout.storage.queue = layout.root.storage.queue) &&
    decide (ctx.scan.layout.storage.stateLimit = layout.root.storage.stateLimit) &&
    decide (ctx.scan.layout.generated = layout.root.counter) &&
    word arena.u.bytes ctx.scan.layout.storage.stateLimit cap &&
    word arena.u.bytes ctx.scan.layout.clock.address timeout &&
    needles arena.u.bytes query ctx.scan.views && frameCheck ctx.scan.frame

theorem locals_sound {query : Query} {rows : List String} {ctx : Context query rows}
    {arena : Arena} {layout : NativeUseSearchInit14.Layout} {cap timeout : Nat}
    (ok : locals ctx arena layout cap timeout = true) :
    ctx.scan.layout.storage = layout.root.storage ∧ ctx.scan.layout.generated = layout.root.counter ∧
    WordAt arena.u.bytes ctx.scan.layout.storage.stateLimit cap ∧
    WordAt arena.u.bytes ctx.scan.layout.clock.address timeout ∧
    NativeUseSearchAccept14.NeedlesAt arena.u query ctx.scan.views ∧ ctx.scan.frame.Space := by
  simp only [locals,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨table,queue⟩,limit⟩,counter⟩,config⟩,clock⟩,target⟩,frame⟩ := ok
  have same_of_fields (a b : NativeUseSearchCommit14.Layout)
      (table : a.table = b.table) (queue : a.queue = b.queue) (limit : a.stateLimit = b.stateLimit) : a = b := by
    cases a
    cases b
    congr
  have same := same_of_fields _ _ table queue limit
  exact ⟨same,counter,word_sound config,word_sound clock,needles_sound target,frame_sound frame⟩

def ready {query : Query} {rows : List String} (ctx : Context query rows)
    (arena : Arena) (layout : NativeUseSearchInit14.Layout) (views : NativeUseSearchStart14.Views query)
    (cap timeout : Nat) : Bool :=
  decide (0 < cap) && locals ctx arena layout cap timeout &&
    (match RustSearchMachine.start query ctx.scan.profile with
    | none => false
    | some key => rootCheck ctx ctx.scan.program arena layout key) &&
    match NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u layout query ctx.scan.profile views,
        RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) with
    | some s,some before => NativeUseSearchDriveCert14.check ctx cap (1000000*timeout) cap
        ⟨replace arena s,[layout.source.base],0⟩ before
    | _,_ => false

theorem boots {keyRows rows} (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {arena : Arena} {layout : NativeUseSearchInit14.Layout}
    {views : NativeUseSearchStart14.Views query} {cap timeout : Nat}
    (program : ctx.scan.program = keys.program)
    (valid : arena.Valid) (graphs : GraphsAt arena.u arena.kept query ctx.scan.views)
    (start : NativeUseSearchStart14.At arena.u query views)
    (ok : ready ctx arena layout views cap timeout = true) :
    ∃ s before, 0 < cap ∧ ctx.scan.frame.Space ∧
      NativeUseSearchInit14.run ctx.scan.program ctx.scan.service arena.u layout query ctx.scan.profile views = some s ∧
      RustSearchInit.initSearch ctx.scan.profile cap (RustSearchStorage.forCap cap) = some before ∧
      NativeUseSearchDriveCert14.World ctx cap timeout ⟨replace arena s,[layout.source.base],0⟩ before ∧
      NativeUseSearchDriveCert14.check ctx cap (1000000*timeout) cap ⟨replace arena s,[layout.source.base],0⟩ before = true := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨positive,localChecks⟩,root⟩,drive⟩ := ok
  obtain ⟨storage,counter,capWord,clock,needlesAt,frame⟩ := locals_sound localChecks
  obtain ⟨initialKey,started,admitted,_⟩ := RustSearchMachine.start_correct query ctx.scan.profile
  have fits (key : Key query) (ran : RustSearchMachine.start query ctx.scan.profile = some key) :
      Fit ctx keys.program arena layout key := by
    cases Option.some.inj (ran.symm.trans started)
    apply root_sound (NativeUseSearchWriteCheck14.bounded graphs admitted)
    simpa [started,program] using root
  obtain ⟨s,before,key,ran,typed,_,_,_,physical,_,_,_,_⟩ :=
    NativeUseSearchInit14.initialize_refines keys ctx.scan.service ctx.scan.profile start positive
      (fun k computed => NativeUseSearchBootCheck14.init_geometry (fits k computed))
  have native := program.symm ▸ ran
  have first : NativeUseSearchDriveCert14.check ctx cap (1000000*timeout) cap ⟨replace arena s,[layout.source.base],0⟩ before
      = true := by
    simpa only [native,typed] using drive
  have head := NativeUseSearchDriveCert14.checked_head (storage.symm ▸ physical) first
  obtain ⟨t,initial,actual,logical,booted⟩ := NativeUseSearchBootCheck14.boot keys program storage counter valid graphs
    needlesAt capWord clock start positive fits (fun t got => (Option.some.inj (native.symm.trans got)) ▸ head)
  cases Option.some.inj (actual.symm.trans native)
  cases Option.some.inj (logical.symm.trans typed)
  exact ⟨s,before,positive,frame,native,typed,⟨⟨layout.root.queue,booted.head.physical⟩,booted.valid,
    booted.graphs,booted.head.head.needles,booted.head.head.clock,booted.stateLimit,booted.counter,
    booted.head.observations,booted.ready⟩,first⟩

def budget {query : Query} {rows : List String} (ctx : Context query rows) (cap timeout wordMax : Nat) : Bool :=
  let fanout := RustSearchResources.fanout query
  decide (NativeUseSearchFullCover14.capacity query ≤ cap) &&
    decide (cap+1 ≤ wordMax) && decide (cap*fanout ≤ wordMax) && decide (cap*(fanout+1) ≤ wordMax) &&
    (List.range (cap*(fanout+1))).all (fun i => decide (ctx.scan.clock i < 1000000*timeout))

theorem budget_sound {query : Query} {rows : List String} {ctx : Context query rows} {cap timeout wordMax : Nat}
    (ok : budget ctx cap timeout wordMax = true) :
    NativeUseSearchFullCover14.capacity query ≤ cap ∧
      RustSearchRegionComplete.ArithmeticFits cap (RustSearchResources.fanout query) wordMax ∧
      ∀ i < cap*(RustSearchResources.fanout query+1), ctx.scan.clock i < 1000000*timeout := by
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨cap,visited⟩,transitions⟩,observations⟩,clock⟩ := ok
  exact ⟨cap,⟨visited,transitions,observations⟩,fun i seen =>
    of_decide_eq_true (List.all_eq_true.mp clock i (List.mem_range.mpr seen))⟩

def check {query : Query} {rows : List String} (ctx : Context query rows)
    (arena : Arena) (layout : NativeUseSearchInit14.Layout) (views : NativeUseSearchStart14.Views query)
    (cap timeout wordMax : Nat) : Bool :=
  budget ctx cap timeout wordMax && ready ctx arena layout views cap timeout

theorem decide_correct {raw manifest keyRows rows} (im : NativeUseSearchNext14.Image raw manifest) (keys : Image keyRows)
    {query : Query} {ctx : Context query rows} {arena : Arena} {layout : NativeUseSearchInit14.Layout}
    {views : NativeUseSearchStart14.Views query} {cap timeout wordMax : Nat}
    (advance : ctx.scan.advance = im.step.advance.plan) (program : ctx.scan.program = keys.program)
    (valid : arena.Valid) (graphs : GraphsAt arena.u arena.kept query ctx.scan.views)
    (start : NativeUseSearchStart14.At arena.u query views) (ok : check ctx arena layout views cap timeout wordMax = true) :
    ∃ bit, NativeUseSearchDecision14.decideRelation ctx arena layout views cap = some bit ∧
      (bit = true ↔ NativeUseSearchDecision14.Relation query ctx.scan.profile) := by
  obtain ⟨allowed,ready⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨capBound,arithmetic,timing⟩ := budget_sound allowed
  obtain ⟨s,before,positive,frame,native,typed,world,certified⟩ := boots keys program valid graphs start ready
  obtain ⟨logical,ran,correct⟩ := NativeUseSearchFullCover14.run_correct ctx.scan.profile cap (1000000*timeout)
    wordMax ctx.scan.clock capBound arithmetic timing
  have drove : RustSearchDriver.drive ctx.scan.profile cap (1000000*timeout) ctx.scan.clock cap before = some logical := by
    simpa [RustSearchDriver.run,typed] using ran
  obtain ⟨physical,trace⟩ := NativeUseSearchDriveCert14.trace im keys advance program frame rfl world certified drove
  obtain ⟨reported,_,agrees⟩ := NativeUseSearchDrive14.run_refines positive native typed trace
  have definitive := NativeUseSearchVerdict14.transfer agrees correct
  obtain ⟨bit,read,related⟩ := NativeUseSearchDecision14.answer_correct definitive
  exact ⟨bit,by simp [NativeUseSearchDecision14.decideRelation,reported,read],related⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchEntryCert14
