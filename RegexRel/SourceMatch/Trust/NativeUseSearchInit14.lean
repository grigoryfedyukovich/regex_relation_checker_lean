module

public import RegexRel.SourceMatch.Trust.NativeUseSearchRoot14
public import RegexRel.SourceMatch.Trust.NativeUseSearchRegister14

/-! Initialize search from the physically projected epsilon closures.
    The start key moves to the visited service and its clone becomes
    the root's inline key. The predecessor tag has no parent. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchInit14

open NativeDomainOwners14 (State)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchKey14 (KeyByte)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchQueueStore14 (layout64)
open NativeUseSearchRegister14 (WriteRoom)
open RustSearchMachine (Key Profile Query)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Image Program)

structure Layout where
  root : NativeUseSearchRoot14.Layouts
  source : NativeUseSearchKeyClone14.Layout
  firstPayload : Nat
  secondPayload : Nat

def Layout.keys (l : Layout) : NativeUseSearchRegister14.Layouts :=
  ⟨l.source,⟨l.root.nodeData,l.firstPayload,l.secondPayload⟩,⟨.spare,.spare⟩⟩

def run (program : Program) (service : KeyServices14.Service) (s : State) (l : Layout)
    (query : Query) (profile : Profile query) (views : NativeUseSearchStart14.Views query) : Option State := do
  let key ← NativeUseSearchStart14.run s query profile views
  let installed ← NativeUseSearchRegister14.stage program query s l.keys key
  NativeUseSearchRoot14.run program service query installed l.root l.source.base

structure Geometry {query : Query} (program : Program) (s : State) (l : Layout) (key : Key query) : Prop where
  root : NativeUseSearchRoot14.Geometry query l.root
  keys : WriteRoom s l.keys key
  nodeApart : ∀ t, NativeUseSearchRegister14.stage program query s l.keys key = some t →
    ∀ p, KeyByte query t l.root.nodeData p → NativeUseSearchRoot14.Outside query l.root p
  sourceApart : ∀ t, NativeUseSearchRegister14.stage program query s l.keys key = some t →
    ∀ p, KeyByte query t l.source.base p → NativeUseSearchRoot14.Outside query l.root p

theorem run_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {views : NativeUseSearchStart14.Views query}
    {key : Key query} (profile : Profile query)
    (start : NativeUseSearchStart14.At s query views)
    (computed : RustSearchMachine.start query profile = some key)
    (room : Geometry im.program s l key) :
    ∃ t, run im.program service s l query profile views = some t ∧
      StateAt t l.root.storage l.root.queue [l.source.base] (RustSearchInit.rootStore key) ∧
      NativeUseSearchQueueStore14.Writable (layout64 l.root.storage.queue) l.root.queue ∧
      WordAt t.bytes l.root.counter 0 ∧ t.owners = s.owners ∧
      ∀ p, NativeUseSearchKeyClone14.Apart l.keys.temporary query key p →
        NativeUseSearchKeyClone14.Apart l.keys.visited query key p →
        NativeUseSearchRoot14.Outside query l.root p → t.bytes p = s.bytes p := by
  have begun := (NativeUseSearchStart14.run_exact profile start).trans computed
  obtain ⟨middle,ran,source,node,owners,kept⟩ := NativeUseSearchRegister14.stage_exact im room.keys
  obtain ⟨installed,physical,writable,zero⟩ :=
    NativeUseSearchRoot14.run_exact (source := l.source.base) im service room.root node source
      (room.nodeApart middle ran) (room.sourceApart middle ran)
  exact ⟨_,by simp [run,begun,ran,installed],physical,writable,zero,owners,
    fun p writableSource writableNode writableRoot =>
      (NativeUseSearchRoot14.frame writableRoot).trans (kept p writableSource writableNode)⟩

theorem initialize_refines {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {views : NativeUseSearchStart14.Views query}
    {cap : Nat} (profile : Profile query) (start : NativeUseSearchStart14.At s query views)
    (positive : 0 < cap)
    (space : ∀ key, RustSearchMachine.start query profile = some key → Geometry im.program s l key) :
    ∃ t before key, run im.program service s l query profile views = some t ∧
      RustSearchInit.initSearch profile cap (RustSearchStorage.forCap cap) = some before ∧
      before.store = RustSearchInit.rootStore key ∧ before.generated = 0 ∧ before.observations = 0 ∧
      StateAt t l.root.storage l.root.queue [l.source.base] before.store ∧
      NativeUseSearchQueueStore14.Writable (layout64 l.root.storage.queue) l.root.queue ∧
      WordAt t.bytes l.root.counter before.generated ∧
      RustSearchExpand.Ready profile cap before ∧
      RustSearchMachine.meaning query key = RustSearchMachine.semanticStart query profile := by
  obtain ⟨key,computed,_,meaning⟩ := RustSearchMachine.start_correct query profile
  obtain ⟨t,ran,physical,writable,count,_,_⟩ := run_exact im service profile start computed (space key computed)
  let before : RustSearchInit.State query := ⟨RustSearchInit.rootStore key,0,0⟩
  have logical : RustSearchInit.initSearch profile cap (RustSearchStorage.forCap cap) = some before := by
    simp [RustSearchInit.initSearch,positive,computed,RustSearchStorage.visitedInsert,
      RustSearchStorage.visitedLookup,RustSearchStorage.nodeAppend,RustSearchStorage.queuePush,
      RustSearchStorage.forCap,RustSearchInit.rootStore,RustSearchInit.empty,before]
  obtain ⟨_,actual,abstract,_,_,wellFormed,_,_,parents,edges,_,_,_⟩ :=
    RustSearchInit.initialize_contract profile cap (RustSearchStorage.forCap cap)
      positive (RustSearchInit.cap_reserves cap positive)
  have exactState : actual = before := Option.some.inj (abstract.symm.trans logical)
  subst actual
  exact ⟨t,before,key,ran,logical,rfl,rfl,rfl,physical,writable,count,
    ⟨wellFormed,parents,edges,rfl,Nat.le_refl _⟩,meaning⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchInit14
