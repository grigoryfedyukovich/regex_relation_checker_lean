module

public import RegexRel.SourceMatch.Trust.NativeUseSearchTableGrow14

/-! The search node append moves the reached key descriptors into the
selected slot and records the current node and candidate character.
Only after the record is complete does the header expose the new ID.
The unwritten padding is outside the initialized field prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchAppend14

open MirIntervalBytes14 (Heap readBytes writeBytes encode32)
open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchKey14 (TableAt At stride layout address KeyByte SubsetByte)
open NativeUseSearchMemory14 (SameBytes Copied relocate)
open NativeUseSearchQueue14 (WordAt)
open NativeUseSearchSubset14 (SubsetAt)
open NativeUseSearchTableGrow14 (parentLayout)
open NativeUseSearchWitness14 (ParentAt parentAddress)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store Node nodeAt)
open VecHeader14 (Header encodeWord)

def next (h : Header) : Header := {h with len := h.len+1}

def keySize : Query → Nat
  | .single _ => 24
  | .product _ _ _ => 48

private theorem fields_fit (query : Query) : keySize query+12 ≤ stride query := by
  cases query <;> simp [keySize,stride]

structure Child where
  source : Nat
  parent : Nat
  scalar : Scalar

def Geometry (query : Query) (table : Nat) (h : Header) (child : Child) : Prop :=
  h.len < h.capacity ∧ (layout query table).fits h ∧ child.parent < h.len ∧
    disjoint table 24 h.data (stride query*h.capacity)

instance (query : Query) (table : Nat) (h : Header) (child : Child) :
    Decidable (Geometry query table h child) := by
  unfold Geometry
  infer_instance

def record (query : Query) (bytes : Heap) (h : Header) (child : Child) : Heap :=
  let dest := address query h h.len
  let fields := relocate bytes bytes child.source dest (keySize query)
  let parent := writeBytes fields (dest+keySize query) (encodeWord child.parent)
  writeBytes parent (dest+keySize query+8) (encode32 (MirInterval14.scalarWord child.scalar))

def install (query : Query) (s : State) (table : Nat) (h : Header) (child : Child) : State :=
  ⟨VecHeader14.write (record query s.bytes h child) table (next h),s.owners⟩

def append (query : Query) (s : State) (table : Nat) (child : Child) : Option (Nat × State) := do
  let h ← VecHeader14.read s.bytes table
  let _ ← NativeUseSearchKey14.read query s child.source
  guard (Geometry query table h child)
  return (h.len,install query s table h child)

def Outside (query : Query) (table : Nat) (h : Header) (p : Nat) : Prop :=
  (p < table ∨ table+24 ≤ p) ∧
    (p < address query h h.len ∨ address query h h.len+stride query ≤ p)

theorem frame {query : Query} {s : State} {table p : Nat} {h : Header} {child : Child}
    (outside : Outside query table h p) :
    (install query s table h child).bytes p = s.bytes p := by
  change VecHeader14.write (record query s.bytes h child) table (next h) p = _
  rw [VecHeader14.write_outside _ _ _ _ outside.1]
  have size := fields_fit query
  have safe := outside.2
  unfold record
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (by simp only [MirIntervalBytes14.word_size]; omega)]
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (by
    change p < address query h h.len+keySize query ∨ address query h h.len+keySize query+8 ≤ p
    omega)]
  exact NativeUseSearchMemory14.relocate_outside (by omega)

theorem header_exact {query : Query} {s : State} {table : Nat} {h : Header} {child : Child}
    (loaded : VecHeader14.read s.bytes table = some h) (room : Geometry query table h child) :
    VecHeader14.read (install query s table h child).bytes table = some (next h) := by
  obtain ⟨positive,aligned,within,legal⟩ := VecHeader14.read_valid _ _ _ loaded
  exact VecHeader14.read_write _ _ _ positive aligned within ⟨Nat.succ_le_of_lt room.1,legal.2⟩

theorem inside {query : Query} {h : Header} {i : Nat} {table : Nat} {child : Child}
    (room : Geometry query table h child) (index : i < h.capacity) :
    disjoint table 24 (address query h i) (stride query) := by
  have separate := room.2.2.2
  cases query <;> simp [disjoint,address,stride] at * <;> omega

theorem old_record {query : Query} {s : State} {table i : Nat} {h : Header} {child : Child}
    (room : Geometry query table h child) (old : i < h.len) :
    SameBytes s.bytes (install query s table h child).bytes (address query h i) (stride query) := by
  have apart := inside room (old.trans room.1)
  intro p lo hi
  apply frame
  cases query <;> simp [Outside,disjoint,address,stride] at * <;> omega

theorem installed_fields {query : Query} {s : State} {table : Nat} {h : Header} {child : Child}
    (room : Geometry query table h child) :
    Copied s.bytes (install query s table h child).bytes child.source (address query h h.len) (keySize query) := by
  let dest := address query h h.len
  have apart := inside room room.1
  have width : keySize query ≤ stride query := (Nat.le_add_right _ _).trans (fields_fit query)
  intro offset valid
  change VecHeader14.write (record query s.bytes h child) table (next h) (dest+offset) = _
  rw [VecHeader14.write_outside _ _ _ _ (by
    change disjoint table 24 dest (stride query) at apart
    unfold disjoint at apart
    omega)]
  unfold record
  rw [MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl (by unfold dest; omega)),
    MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl (by unfold dest; omega))]
  exact NativeUseSearchMemory14.relocate_exact _ _ _ _ _ offset valid

theorem installed_parent {query : Query} {s : State} {table : Nat} {h : Header} {child : Child}
    (loaded : VecHeader14.read s.bytes table = some h) (room : Geometry query table h child) :
    ParentAt (install query s table h child).bytes (parentAddress (parentLayout query table) h h.len)
      (some (child.parent,child.scalar)) := by
  let dest := address query h h.len
  let parent := dest+keySize query
  let original := relocate s.bytes s.bytes child.source dest (keySize query)
  let before := writeBytes original parent (encodeWord child.parent)
  let written := writeBytes before (parent+8) (encode32 (MirInterval14.scalarWord child.scalar))
  let out := install query s table h child
  have slot : parentAddress (parentLayout query table) h h.len = parent := by cases query <;> rfl
  have apart := inside room room.1
  have filed (p : Nat) (lo : parent ≤ p) (hi : p < parent+12) : out.bytes p = written p := by
    change VecHeader14.write written table (next h) p = written p
    apply VecHeader14.write_outside
    have width := fields_fit query
    change disjoint table 24 dest (stride query) at apart
    unfold disjoint at apart
    unfold parent at *
    omega
  have c : SameBytes written out.bytes (parent+8) 4 := fun p lo hi => filed p (by omega) (by omega)
  have i : SameBytes before out.bytes parent 8 := by
    intro p lo hi
    rw [filed p lo (by omega)]
    exact MirIntervalBytes14.write_noninterference _ _ _ _ (Or.inl hi)
  have legal := (VecHeader14.read_valid _ _ _ loaded).2.2.2
  have cap : h.capacity < 2^64 := by have size := legal.2.2.2.1; omega
  have height := room.2.2.1.trans (room.1.trans cap)
  rw [slot]
  exact .child ⟨i.read_bytes.trans (MirIntervalBytes14.read_written _ _ _),height⟩
    (c.read_bytes.trans (MirIntervalBytes14.read_written _ _ _))

private theorem component_copy {s t : State} {source dest width off : Nat} {ids : List Nat}
    (copied : Copied s.bytes t.bytes source dest width) (within : off+24 ≤ width)
    (geometry : 0 < dest+off ∧ (dest+off)%8 = 0 ∧ dest+off+24 ≤ 2^64)
    (held : SubsetAt s (source+off) ids)
    (payloads : ∀ v, VecHeader14.read s.bytes (source+off) = some v → SameBytes s.bytes t.bytes v.data (8*v.len)) :
    SubsetAt t (dest+off) ids := by
  refine NativeUseSearchKey14.subset_transport held (fun v loaded => ?_) payloads
  obtain ⟨nonzero,aligned,bound,_⟩ := VecHeader14.read_valid _ _ _ loaded
  unfold VecHeader14.read at loaded ⊢
  rw [ite_eq_left geometry,copied.read_bytes within]
  rwa [ite_eq_left ⟨nonzero,aligned,bound⟩] at loaded

/-- A key's backing vector bytes stay outside the appended record and
    the vector header. The inline descriptors themselves move with the
    record. -/
def SafePayloads (query : Query) (s : State) (table : Nat) (h : Header) (base : Nat) : Prop :=
  ∀ off, (off = 0 ∨ ∃ kind left right, query = .product kind left right ∧ off = 24) →
    ∀ v, VecHeader14.read s.bytes (base+off) = some v →
    ∀ p, v.data ≤ p → p < v.data+8*v.len → Outside query table h p

theorem new_key {query : Query} {s : State} {table : Nat} {h : Header} {child : Child} {key : Key query}
    (loaded : VecHeader14.read s.bytes table = some h)
    (room : Geometry query table h child) (held : At query s child.source key)
    (payloads : SafePayloads query s table h child.source) :
    At query (install query s table h child) (address query h h.len) key := by
  have copied := installed_fields (s := s) room
  have fit := room.2.1
  have bound := fit.2.2.2.2
  change h.data+stride query*h.capacity ≤ 2^64 at bound
  have live := (VecHeader14.read_valid _ _ _ loaded).2.2.2.2.1
  have aligned := fit.1
  have size := room.1
  cases query with
  | single g =>
    exact component_copy (off := 0) copied (by simp [keySize])
      (by simp [stride] at bound ⊢; omega) held
      (fun v h p lo hi => frame (payloads 0 (Or.inl rfl) v h p lo hi))
  | product kind left right =>
    exact ⟨component_copy (off := 0) copied (by simp [keySize])
      (by simp [stride] at bound ⊢; omega) held.1
      (fun v h p lo hi => frame (payloads 0 (Or.inl rfl) v h p lo hi)),
      component_copy (off := 24) copied (by simp [keySize])
        (by simp [address,stride] at bound ⊢; omega) held.2
        (fun v h p lo hi => frame (payloads 24 (Or.inr ⟨kind,left,right,rfl,rfl⟩) v h p lo hi))⟩

theorem key_readback {query : Query} {s : State} {table : Nat} {h : Header} {child : Child} {key : Key query}
    (loaded : VecHeader14.read s.bytes table = some h)
    (room : Geometry query table h child) (held : At query s child.source key)
    (payloads : SafePayloads query s table h child.source) :
    ∃ out, append query s table child = some (h.len,out) ∧ out.owners = s.owners ∧
      At query out (address query h h.len) key ∧
      ParentAt out.bytes (parentAddress (parentLayout query table) h h.len) (some (child.parent,child.scalar)) ∧
      (∀ p, Outside query table h p → out.bytes p = s.bytes p) := by
  exact ⟨install query s table h child,by simp [append,loaded,NativeUseSearchKey14.read_exact held,room,guard],rfl,
    new_key loaded room held payloads,installed_parent loaded room,fun _ outside => frame outside⟩

theorem old_key {query : Query} {s : State} {table id : Nat} {h : Header} {child : Child} {key : Key query}
    (room : Geometry query table h child) (inside : id < h.len)
    (held : At query s (address query h id) key)
    (payloads : SafePayloads query s table h (address query h id)) :
    At query (install query s table h child) (address query h id) key := by
  have record := old_record (s := s) room inside
  apply NativeUseSearchKey14.key_frame held
  intro p live
  have keep (offset : Nat) (which : offset = 0 ∨ ∃ kind left right, query = .product kind left right ∧ offset = 24)
      (within : SubsetByte s (address query h id+offset) p) :
      (install query s table h child).bytes p = s.bytes p := by
    rcases within with ⟨lo,hi⟩ | ⟨v,loaded,lo,hi⟩
    · apply record p (by omega)
      rcases which with rfl | ⟨kind,left,right,rfl,rfl⟩
      · cases query <;> simp [stride] <;> omega
      · simp [stride]; omega
    · exact frame (payloads offset which v loaded p lo hi)
  cases query with
  | single g => exact keep 0 (Or.inl rfl) live
  | product kind left right =>
    rcases live with found | found
    · exact keep 0 (Or.inl rfl) found
    · exact keep 24 (Or.inr ⟨kind,left,right,rfl,rfl⟩) found

theorem old_parent {query : Query} {s : State} {table id : Nat} {h : Header} {child : Child}
    {incoming : Option (Nat × Scalar)} (room : Geometry query table h child) (inside : id < h.len)
    (held : ParentAt s.bytes (parentAddress (parentLayout query table) h id) incoming) :
    ParentAt (install query s table h child).bytes (parentAddress (parentLayout query table) h id) incoming := by
  let base := parentAddress (parentLayout query table) h id
  have same := old_record (s := s) room inside
  have lower : address query h id ≤ base := by cases query <;> simp [base,parentAddress,parentLayout,
    NativeUseSearchWitness14.Layout.single,NativeUseSearchWitness14.Layout.product,address,stride]
  have upper : base+12 ≤ address query h id+stride query := by
    cases query <;> simp [base,parentAddress,parentLayout,NativeUseSearchWitness14.Layout.single,
      NativeUseSearchWitness14.Layout.product,address,stride]
  have word : SameBytes s.bytes (install query s table h child).bytes base 8 :=
    same.part lower (by omega)
  have scalar : SameBytes s.bytes (install query s table h child).bytes (base+8) 4 :=
    same.part (by omega) (by omega)
  cases held with
  | root c => exact .root (scalar.read_bytes.trans c)
  | child p c => exact .child (word.word p) (scalar.read_bytes.trans c)

structure Extended {query : Query} (s : State) (table : Nat) (store : Store query) : Prop where
  keys : TableAt s table store
  parents : NativeUseSearchWitness14.TableAt s (parentLayout query table) store

theorem table_append {query : Query} {s : State} {table : Nat} {h : Header} {child : Child}
    {store : Store query} {key : Key query}
    (known : Extended s table store) (loaded : VecHeader14.read s.bytes table = some h)
    (room : Geometry query table h child) (held : At query s child.source key)
    (payloads : SafePayloads query s table h child.source)
    (keep : ∀ id < h.len, SafePayloads query s table h (address query h id)) :
    ∃ t, append query s table child = some (store.nodes.length,t) ∧
      Extended t table {store with nodes := store.nodes++[⟨key,some (child.parent,child.scalar)⟩]} ∧
      t.owners = s.owners ∧ (∀ p, Outside query table h p → t.bytes p = s.bytes p) := by
  let out := install query s table h child
  let added : Node query := ⟨key,some (child.parent,child.scalar)⟩
  let grown := {store with nodes := store.nodes++[added]}
  obtain ⟨keyHeader,keyRead,len,_,keys⟩ := known.keys.entries
  cases Option.some.inj (loaded.symm.trans keyRead)
  obtain ⟨parentHeader,parentRead,_,parentsFit,parents⟩ := known.parents.header
  have tableEq : (parentLayout query table).header = table := by cases query <;> rfl
  rw [tableEq] at parentRead
  cases Option.some.inj (loaded.symm.trans parentRead)
  have newHeader := header_exact loaded room
  have size : (next h).len = grown.nodes.length := by simp [next,grown,len]
  have selected {id : Nat} {node : Node query} (found : nodeAt grown id = some node) :
      (id < h.len ∧ nodeAt store id = some node) ∨ (id = h.len ∧ node = added) := by
    by_cases old : id < h.len
    · exact Or.inl ⟨old,by simpa [nodeAt,grown,List.getElem?_append_left (len ▸ old)] using found⟩
    · have bound : id < (next h).len := size.symm ▸ (List.getElem?_eq_some_iff.mp found).1
      have here : id = h.len := by simp [next] at bound; omega
      right
      refine ⟨here,?_⟩
      subst id
      have appended : nodeAt grown h.len = some added := by simp [nodeAt,grown,len]
      exact Option.some.inj (found.symm.trans appended)
  refine ⟨out,?_,⟨⟨⟨next h,newHeader,size,room.2.1,?_⟩⟩,
    ⟨⟨next h,tableEq.symm ▸ newHeader,size,parentsFit,?_⟩⟩⟩,rfl,fun _ safe => frame safe⟩
  · simp [append,loaded,NativeUseSearchKey14.read_exact held,room,guard,len,out]
  · intro id node found
    change At query out (address query h id) node.key
    rcases selected found with ⟨inside,old⟩ | ⟨rfl,rfl⟩
    · exact old_key room inside (keys id node old) (keep id inside)
    · exact new_key loaded room held payloads
  · intro id node found
    change ParentAt out.bytes (parentAddress (parentLayout query table) h id) node.incoming
    rcases selected found with ⟨inside,old⟩ | ⟨rfl,rfl⟩
    · exact old_parent room inside (parents id node old)
    · exact installed_parent loaded room

end RegexRel.SourceMatch.Trust.NativeUseSearchAppend14
