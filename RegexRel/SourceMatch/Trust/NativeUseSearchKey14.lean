module

public import RegexRel.SourceMatch.Trust.NativeUseSearchTable14
public import RegexRel.SourceMatch.Trust.NativeUseSearchMemory14
public import RegexRel.RustSearchStorage

/-! The node vector contains the subset descriptors inline. The single
query reads one descriptor; a product query reads both descriptors of
the same indexed node. Payload words are taken from their backing vectors. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchKey14

open MirIntervalBytes14 (Heap readBytes)
open NativeDomainOwners14 (State)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchSubset14 (SubsetAt subset)
open NativeUseSearchTable14 (Table nodeKey)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store Node nodeAt)

def read (query : Query) (s : State) (base : Nat) : Option (Key query) :=
  match query with
  | .single _ => subset s base
  | .product _ _ _ => do
    let first ← subset s base
    let second ← subset s (base+24)
    return (first,second)

def At : (query : Query) → State → Nat → Key query → Prop
  | .single _, s, base, ids => SubsetAt s base ids
  | .product _ _ _, s, base, (first,second) => SubsetAt s base first ∧ SubsetAt s (base+24) second

theorem read_exact {query : Query} {s : State} {base : Nat} {key : Key query}
    (present : At query s base key) : read query s base = some key := by
  cases query with
  | single nfa => exact NativeUseSearchSubset14.subset_exact present
  | product kind left right =>
    obtain ⟨first,second⟩ := key
    obtain ⟨leftAt,rightAt⟩ := present
    simp [read,NativeUseSearchSubset14.subset_exact leftAt,NativeUseSearchSubset14.subset_exact rightAt]

def stride : Query → Nat
  | .single _ => 40
  | .product _ _ _ => 64

def layout (query : Query) (base : Nat) : Table := ⟨base,stride query,0⟩

def address (query : Query) (h : VecHeader14.Header) (id : Nat) : Nat := h.data+stride query*id

def fromNode (query : Query) (s : State) (table id : Nat) : Option (Key query) := do
  let a ← nodeKey (layout query table) s id
  read query s a

structure TableAt {query : Query} (s : State) (table : Nat) (store : Store query) : Prop where
  entries : ∃ h, VecHeader14.read s.bytes table = some h ∧ h.len = store.nodes.length ∧
    (layout query table).fits h ∧
    ∀ id node, nodeAt store id = some node → At query s (address query h id) node.key

theorem from_node {query : Query} {s : State} {table id : Nat} {store : Store query}
    {node : Node query} (known : TableAt s table store) (found : nodeAt store id = some node) :
    fromNode query s table id = some node.key := by
  obtain ⟨h,readHeader,size,fits,entries⟩ := known.entries
  have inside : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  have selected : nodeKey (layout query table) s id = some (address query h id) := by
    have shape : (Table.mk table (stride query) 0).fits h := fits
    simp [nodeKey,layout,readHeader,shape,inside,address]
  simp [fromNode,selected,read_exact (entries id node found)]

theorem missing_node {query : Query} {s : State} {table id : Nat} {store : Store query}
    (known : TableAt s table store) (missing : nodeAt store id = none) :
    fromNode query s table id = none := by
  obtain ⟨h,readHeader,size,_,_⟩ := known.entries
  have outside : ¬id < h.len := by
    rw [size]
    exact Nat.not_lt_of_ge ((RustSearchStorage.invalid_id_rejected store id).mp missing)
  have rejected : nodeKey (layout query table) s id = none := by
    simp [nodeKey,layout,readHeader,outside]
  simp [fromNode,rejected]

theorem from_node_exact {query : Query} {s : State} {table : Nat} {store : Store query}
    (known : TableAt s table store) (id : Nat) :
    fromNode query s table id = (nodeAt store id).map Node.key := by
  cases found : nodeAt store id with
  | none => exact missing_node known found
  | some node => exact from_node known found

def readComponent (query : Query) (s : State) (table id offset : Nat) : Option (List Nat) := do
  let a ← nodeKey ⟨table,stride query,offset⟩ s id
  subset s a

private theorem component_exact {query : Query} {s : State} {table id offset : Nat}
    {h : VecHeader14.Header} {ids : List Nat}
    (loaded : VecHeader14.read s.bytes table = some h) (inside : id < h.len)
    (fits : (layout query table).fits h) (aligned : offset % 8 = 0) (width : offset+24 ≤ stride query)
    (selected : SubsetAt s (address query h id+offset) ids) :
    readComponent query s table id offset = some ids := by
  have geometry : (Table.mk table (stride query) offset).fits h :=
    ⟨fits.1,fits.2.1,aligned,width,fits.2.2.2.2⟩
  have read := NativeUseSearchSubset14.subset_exact selected
  change subset s (h.data+stride query*id+offset) = some ids at read
  simp [readComponent,nodeKey,loaded,geometry,inside,read]

theorem single_component {g : RustNfaArena.Nfa} {s : State} {table id : Nat}
    {store : Store (.single g)} {node : Node (.single g)}
    (known : TableAt s table store) (found : nodeAt store id = some node) :
    readComponent (.single g) s table id 0 = some node.key := by
  obtain ⟨h,readHeader,size,fits,entries⟩ := known.entries
  have inside : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  exact component_exact readHeader inside fits rfl (by simp [stride]) (entries id node found)

theorem product_components {kind : RustSearchMachine.ProductQuery} {left right : RustNfaArena.Nfa}
    {s : State} {table id : Nat} {store : Store (.product kind left right)}
    {node : Node (.product kind left right)}
    (known : TableAt s table store) (found : nodeAt store id = some node) :
    readComponent (.product kind left right) s table id 0 = some node.key.1 ∧
      readComponent (.product kind left right) s table id 24 = some node.key.2 := by
  obtain ⟨h,readHeader,size,fits,entries⟩ := known.entries
  have inside : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp found).1
  have views : SubsetAt s (address (.product kind left right) h id) node.key.1 ∧
      SubsetAt s (address (.product kind left right) h id+24) node.key.2 := entries id node found
  exact ⟨component_exact readHeader inside fits rfl (by simp [stride]) views.1,
    component_exact readHeader inside fits rfl (by simp [stride]) views.2⟩

/-- Relevant bytes include the descriptor and the initialized payload,
    including the final word. Spare capacity is not read through this view. -/
def SubsetByte (s : State) (base p : Nat) : Prop :=
  (base ≤ p ∧ p < base+24) ∨
    ∃ h, VecHeader14.read s.bytes base = some h ∧ h.data ≤ p ∧ p < h.data+8*h.len

def KeyByte (query : Query) (s : State) (base p : Nat) : Prop :=
  match query with
  | .single _ => SubsetByte s base p
  | .product _ _ _ => SubsetByte s base p ∨ SubsetByte s (base+24) p

theorem subset_frame {s t : State} {base : Nat} {ids : List Nat}
    (present : SubsetAt s base ids)
    (same : ∀ p, SubsetByte s base p → t.bytes p = s.bytes p) :
    SubsetAt t base ids := by
  obtain ⟨h,loaded,aligned,size,entries⟩ := present.words
  have headerSame : SameBytes s.bytes t.bytes base 24 := fun p lo hi =>
    same p (Or.inl ⟨lo,hi⟩)
  refine ⟨⟨h,headerSame.read_header.trans loaded,aligned,size,?_⟩⟩
  intro i id selected
  have inside : i < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  have wordSame : SameBytes s.bytes t.bytes (h.data+8*i) 8 := by
    intro p lo hi
    apply same
    exact Or.inr ⟨h,loaded,by omega,by omega⟩
  obtain ⟨before,bound⟩ := entries i id selected
  exact ⟨wordSame.read_bytes.trans before,bound⟩

theorem subset_transport {s t : State} {old new : Nat} {ids : List Nat}
    (source : SubsetAt s old ids)
    (headerSame : ∀ v, VecHeader14.read s.bytes old = some v → VecHeader14.read t.bytes new = some v)
    (payloadSame : ∀ v, VecHeader14.read s.bytes old = some v →
      SameBytes s.bytes t.bytes v.data (8*v.len)) :
    SubsetAt t new ids := by
  obtain ⟨v,loaded,align,len,words⟩ := source.words
  refine ⟨⟨v,headerSame v loaded,align,len,?_⟩⟩
  intro i id selected
  have inside : i < v.len := len.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  have retained := (payloadSame v loaded).part (field := v.data+8*i) (size := 8) (by omega) (by omega)
  exact ⟨retained.read_bytes.trans (words i id selected).1,(words i id selected).2⟩

theorem key_frame {query : Query} {s t : State} {base : Nat} {key : Key query}
    (present : At query s base key)
    (same : ∀ p, KeyByte query s base p → t.bytes p = s.bytes p) :
    At query t base key := by
  cases query with
  | single nfa => exact subset_frame present same
  | product kind left right =>
    obtain ⟨first,second⟩ := key
    obtain ⟨leftAt,rightAt⟩ := present
    exact ⟨subset_frame leftAt (fun p inLeft => same p (Or.inl inLeft)),
      subset_frame rightAt (fun p inRight => same p (Or.inr inRight))⟩

/-- The vector header and each reached key footprint are sufficient
    to transport the table through a disjoint heap update. -/
def TableByte (query : Query) (s : State) (table p : Nat) : Prop :=
  (table ≤ p ∧ p < table+24) ∨ ∃ h id,
    VecHeader14.read s.bytes table = some h ∧ id < h.len ∧ KeyByte query s (address query h id) p

theorem table_frame {query : Query} {s t : State} {table : Nat} {store : Store query}
    (known : TableAt s table store)
    (same : ∀ p, TableByte query s table p → t.bytes p = s.bytes p) :
    TableAt t table store := by
  obtain ⟨h,loaded,length,fits,entries⟩ := known.entries
  have headerSame : SameBytes s.bytes t.bytes table 24 := fun p lo hi =>
    same p (Or.inl ⟨lo,hi⟩)
  refine ⟨⟨h,headerSame.read_header.trans loaded,length,fits,?_⟩⟩
  intro id node selected
  have inside : id < h.len := length.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  exact key_frame (entries id node selected) (fun p within =>
    same p (Or.inr ⟨h,id,loaded,inside,within⟩))

end RegexRel.SourceMatch.Trust.NativeUseSearchKey14
