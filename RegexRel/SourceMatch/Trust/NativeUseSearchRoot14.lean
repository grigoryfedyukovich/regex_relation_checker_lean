module

public import RegexRel.SourceMatch.Trust.NativeUseSearchCommitGrowth14
public import RegexRel.SourceMatch.Trust.NativeUseSearchStart14

/-! Publish the one-element node vector, its absent parent tag, the
    one-element deque, and the zero generated counter. The inline key
    descriptors have already been cloned into the node reservation. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchRoot14

open MirIntervalBytes14 (Byte Heap encode32 readBytes writeBytes)
open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchCommit14 (Layout)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchKey14 (At KeyByte)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchQueueStore14 (layout64)
open NativeUseSearchTableGrow14 (parentLayout)
open NativeUseSearchWitness14 (noneWord parentAddress)
open RustSearchMachine (Key Query)
open RustSearchStorage (Node nodeAt)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Image Program)
open VecHeader14 (Header encodeWord)

structure Layouts where
  storage : Layout
  nodeData : Nat
  queueData : Nat
  counter : Nat

def Layouts.header (l : Layouts) : Header := ⟨1,l.nodeData,1⟩

def Layouts.queue (l : Layouts) : Descriptor := ⟨l.queueData,1,0,1⟩

def Layouts.sentinel (q : Query) (l : Layouts) : Nat :=
  parentAddress (parentLayout q l.storage.table) l.header 0+8

structure Write where
  base : Nat
  bytes : List Byte
  deriving DecidableEq

def Write.word (base n : Nat) : Write := ⟨base,encodeWord n⟩

def Write.run (mem : Heap) (w : Write) : Heap :=
  writeBytes mem w.base w.bytes

def Write.Outside (w : Write) (p : Nat) : Prop :=
  p < w.base ∨ w.base+w.bytes.length ≤ p

def Write.Apart (a b : Write) : Prop :=
  disjoint a.base a.bytes.length b.base b.bytes.length

instance (a b : Write) : Decidable (a.Apart b) := by
  unfold Write.Apart disjoint
  infer_instance

def writes (query : Query) (l : Layouts) : List Write :=
  [⟨l.storage.table,VecHeader14.encode l.header⟩,
   ⟨l.sentinel query,encode32 noneWord⟩,
   .word l.storage.queue 1,.word (l.storage.queue+8) l.queueData,
   .word (l.storage.queue+16) 0,.word (l.storage.queue+24) 1,
   .word l.queueData 0,.word l.counter 0]

def Geometry (query : Query) (l : Layouts) : Prop :=
  0 < l.storage.table ∧ l.storage.table % 8 = 0 ∧ l.storage.table+24 ≤ 2^64 ∧
    l.header.legal ∧ (NativeUseSearchKey14.layout query l.storage.table).fits l.header ∧
    0 < l.queueData ∧ l.queueData % 8 = 0 ∧ l.queueData+8 ≤ 2^64 ∧
    l.storage.queue % 8 = 0 ∧ l.storage.queue+32 ≤ 2^64 ∧
    disjoint l.storage.queue 32 l.queueData 8 ∧ (writes query l).Pairwise Write.Apart

instance (query : Query) (l : Layouts) : Decidable (Geometry query l) := by
  unfold Geometry disjoint
  infer_instance

theorem writes_frame {mem : Heap} {fields : List Write} {p : Nat}
    (outside : ∀ w ∈ fields, w.Outside p) :
    (fields.foldl Write.run mem) p = mem p := by
  induction fields generalizing mem with
  | nil => rfl
  | cons w fields ih =>
    rw [List.foldl_cons,ih (fun field member => outside field (List.mem_cons_of_mem _ member))]
    exact MirIntervalBytes14.write_noninterference _ _ _ _ (outside w (by simp))

theorem writes_read {mem : Heap} {fields : List Write} {w : Write}
    (apart : fields.Pairwise Write.Apart) (seen : w ∈ fields) :
    readBytes (fields.foldl Write.run mem) w.base w.bytes.length = some w.bytes := by
  induction fields generalizing mem with
  | nil => simp at seen
  | cons x rest ih =>
    obtain ⟨separate,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp seen with rfl | later
    · have same : SameBytes (w.run mem) (rest.foldl Write.run (w.run mem)) w.base w.bytes.length := by
        intro p lo hi
        apply writes_frame
        intro field member
        have separated := separate field member
        unfold Write.Apart disjoint at separated
        unfold Write.Outside
        omega
      exact same.read_bytes.trans (MirIntervalBytes14.read_written _ _ _)
    · exact ih tail later

def install (query : Query) (s : State) (l : Layouts) : State :=
  ⟨(writes query l).foldl Write.run s.bytes,s.owners⟩

def Outside (query : Query) (l : Layouts) (p : Nat) : Prop :=
  ∀ w ∈ writes query l, w.Outside p

theorem frame {query : Query} {s : State} {l : Layouts} {p : Nat}
    (outside : Outside query l p) : (install query s l).bytes p = s.bytes p :=
  writes_frame outside

theorem fields {query : Query} {s : State} {l : Layouts} (legal : Geometry query l) :
    VecHeader14.read (install query s l).bytes l.storage.table = some l.header ∧
      NativeUseSearchWitness14.ParentAt (install query s l).bytes
        (parentAddress (parentLayout query l.storage.table) l.header 0) none ∧
      NativeUseSearchQueue14.At (install query s l).bytes (layout64 l.storage.queue) l.queue [0] ∧
      NativeUseSearchQueueStore14.Writable (layout64 l.storage.queue) l.queue ∧
      WordAt (install query s l).bytes l.counter 0 := by
  obtain ⟨positive,aligned,headerBound,shape,_,nonzero,queueAlign,dataBound,qAlign,qBound,disjoint,apart⟩ := legal
  let t := install query s l
  have readHeader : readBytes t.bytes l.storage.table 24 = some (VecHeader14.encode l.header) := by
    have wrote := writes_read (mem := s.bytes)
      (w := ⟨l.storage.table,VecHeader14.encode l.header⟩) apart (by simp [writes])
    simpa only [install,t,VecHeader14.encode_size] using wrote
  have loaded : VecHeader14.read t.bytes l.storage.table = some l.header := by
    unfold VecHeader14.read
    rw [ite_eq_left ⟨positive,aligned,headerBound⟩,readHeader,Option.bind_some,VecHeader14.header_roundtrip _ shape]
  have sentinel : readBytes t.bytes (l.sentinel query) 4 = some (encode32 noneWord) := by
    have wrote := writes_read (mem := s.bytes) (w := ⟨l.sentinel query,encode32 noneWord⟩) apart
      (by simp [writes])
    simpa only [install,t,MirIntervalBytes14.word_size] using wrote
  have stored {base value : Nat} (member : Write.word base value ∈ writes query l)
      (bounded : value < 2^64) : WordAt t.bytes base value :=
    ⟨writes_read apart member,bounded⟩
  have capacity : WordAt t.bytes l.storage.queue 1 := stored (by simp [writes]) (by decide)
  have data : WordAt t.bytes (l.storage.queue+8) l.queueData := stored (by simp [writes]) (by omega)
  have start : WordAt t.bytes (l.storage.queue+16) 0 := stored (by simp [writes]) (by decide)
  have len : WordAt t.bytes (l.storage.queue+24) 1 := stored (by simp [writes]) (by decide)
  have entry : WordAt t.bytes l.queueData 0 := stored (by simp [writes]) (by decide)
  refine ⟨loaded,.root sentinel,⟨data,capacity,start,len,?_,rfl,?_⟩,
    NativeUseSearchQueueStore14.layout64_writable qAlign qBound disjoint,stored (by simp [writes]) (by decide)⟩
  · exact ⟨by simp [Layouts.queue],queueAlign,dataBound,fun _ => by simp [Layouts.queue]⟩
  · intro i id selected
    have index := (List.getElem?_eq_some_iff.mp selected).1
    have first : i = 0 := by simp at index; omega
    subst i
    have equal : id = 0 := (Option.some.inj selected).symm
    subst id
    exact entry

def run (program : Program) (service : KeyServices14.Service) (query : Query) (s : State)
    (l : Layouts) (source : Nat) : Option State := do
  guard (Geometry query l)
  let t := install query s l
  let (new,_) ← NativeUseSearchVisited14.insert program service t query source []
  guard new
  return t

theorem run_exact {rows : List String} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layouts} {source : Nat} {key : Key query}
    (legal : Geometry query l)
    (node : At query s l.nodeData key) (original : At query s source key)
    (keepNode : ∀ p, KeyByte query s l.nodeData p → Outside query l p)
    (keepOriginal : ∀ p, KeyByte query s source p → Outside query l p) :
    run im.program service query s l source = some (install query s l) ∧
      StateAt (install query s l) l.storage l.queue [source] (RustSearchInit.rootStore key) ∧
      NativeUseSearchQueueStore14.Writable (layout64 l.storage.queue) l.queue ∧
      WordAt (install query s l).bytes l.counter 0 := by
  let t := install query s l
  obtain ⟨loaded,parent,ring,writable,counter⟩ := fields (s := s) legal
  have nodeAtRoot : At query t l.nodeData key :=
    NativeUseSearchKey14.key_frame node (fun p live => frame (keepNode p live))
  have sourceAt : At query t source key :=
    NativeUseSearchKey14.key_frame original (fun p live => frame (keepOriginal p live))
  have emptyAt : NativeUseSearchVisited14.VisitedAt t query [] (RustSearchInit.empty query).visited :=
    ⟨⟨[],.nil,List.Perm.refl _⟩⟩
  obtain ⟨inserted,visited⟩ := NativeUseSearchVisited14.insert_fresh im service sourceAt emptyAt (by simp [RustSearchInit.empty])
  refine ⟨by simp [run,legal,inserted,guard,t],⟨⟨?_,?_⟩,ring,visited⟩,writable,counter⟩
  · refine ⟨⟨l.header,loaded,rfl,legal.2.2.2.2.1,?_⟩⟩
    intro id found read
    have inside := (List.getElem?_eq_some_iff.mp read).1
    have root : id = 0 := by simp [RustSearchInit.rootStore] at inside; omega
    subst id
    cases Option.some.inj read
    simpa [NativeUseSearchKey14.address,Layouts.header] using nodeAtRoot
  · have atTable : (parentLayout query l.storage.table).header = l.storage.table := by cases query <;> rfl
    have fits : (parentLayout query l.storage.table).fits l.header := by
      have native := legal.2.2.2.2.1
      cases query <;>
        simpa [NativeUseSearchKey14.layout,NativeUseSearchKey14.stride,parentLayout,
          NativeUseSearchWitness14.Layout.fits,NativeUseSearchWitness14.Layout.single,
          NativeUseSearchWitness14.Layout.product,NativeUseSearchTable14.Table.fits] using native
    refine ⟨⟨l.header,atTable.symm ▸ loaded,rfl,fits,?_⟩⟩
    intro id found read
    have inside := (List.getElem?_eq_some_iff.mp read).1
    have root : id = 0 := by simp [RustSearchInit.rootStore] at inside; omega
    subst id
    cases Option.some.inj read
    exact parent

end RegexRel.SourceMatch.Trust.NativeUseSearchRoot14
