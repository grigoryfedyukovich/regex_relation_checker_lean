module

public import RegexRel.SourceMatch.Trust.NativeUseSearchKey14
public import RegexRel.SourceMatch.Trust.NativeUseSearchWitness14

/-! A full node vector can grow in place or take an allocator-supplied
reservation. A move copies the accessible bytes of each record, including
holes, before retiring the old reservation. Key payloads remain independent
of the vector's inline descriptors. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchTableGrow14

open MirIntervalBytes14 (Heap readBytes)
open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchMemory14 (Copied SameBytes relocate clear)
open NativeUseSearchKey14 (TableAt At stride layout address)
open NativeUseSearchSubset14 (SubsetAt)
open NativeUseSearchWitness14 (Layout ParentAt parentAddress)
open RustSearchMachine (Query Key)
open RustSearchStorage (Store Node nodeAt)
open VecHeader14 (Header)

def parentLayout (query : Query) (table : Nat) : Layout :=
  match query with
  | .single _ => Layout.single table
  | .product _ _ _ => Layout.product table

def grown (h : Header) (data capacity : Nat) : Header := ⟨capacity,data,h.len⟩

/-- The reached Vec push asks to grow only after the old capacity is
    exhausted. The allocation reply determines the new address. -/
def Geometry (query : Query) (table : Nat) (h h' : Header) : Prop :=
  h.len = h.capacity ∧ h.capacity < h'.capacity ∧ h'.len = h.len ∧
    h'.legal ∧ (layout query table).fits h' ∧
    disjoint table 24 h.data (stride query*h.capacity) ∧
    disjoint table 24 h'.data (stride query*h'.capacity) ∧
    (h'.data = h.data ∨ disjoint h.data (stride query*h.capacity) h'.data (stride query*h'.capacity))

instance (query : Query) (table : Nat) (h h' : Header) : Decidable (Geometry query table h h') := by
  unfold Geometry NativeUseSearchTable14.Table.fits disjoint NativeUseSearchKey14.layout
  infer_instance

def move (query : Query) (bytes : Heap) (h h' : Header) : Heap :=
  if h'.data = h.data then bytes
  else clear (relocate bytes bytes h.data h'.data (stride query*h.len)) h.data (stride query*h.capacity)

def install (query : Query) (s : State) (table : Nat) (h h' : Header) : State :=
  ⟨VecHeader14.write (move query s.bytes h h') table h',s.owners⟩

def run (query : Query) (s : State) (table data capacity : Nat) : Option State := do
  let old ← VecHeader14.read s.bytes table
  let next := grown old data capacity
  guard (Geometry query table old next)
  return install query s table old next

def Outside (query : Query) (table : Nat) (h h' : Header) (p : Nat) : Prop :=
  (p < table ∨ table+24 ≤ p) ∧
    (p < h.data ∨ h.data+stride query*h.capacity ≤ p) ∧
    (p < h'.data ∨ h'.data+stride query*h'.capacity ≤ p)

theorem frame {query : Query} {s : State} {table p : Nat} {h h' : Header}
    (_oldFit : h.len ≤ h.capacity) (newFit : h.len ≤ h'.capacity)
    (outside : Outside query table h h' p) :
    (install query s table h h').bytes p = s.bytes p := by
  change VecHeader14.write (move query s.bytes h h') table h' p = s.bytes p
  rw [VecHeader14.write_outside _ _ _ _ outside.1]
  by_cases same : h'.data = h.data
  · simp [move,same]
  · rw [move,ite_eq_right same,NativeUseSearchMemory14.clear_outside outside.2.1]
    apply NativeUseSearchMemory14.relocate_outside
    have le := Nat.mul_le_mul_left (stride query) newFit
    rcases outside.2.2 with before | after
    · exact Or.inl before
    · exact Or.inr (by omega)

theorem node_bytes {query : Query} {s : State} {table : Nat} {h h' : Header}
    (geometry : Geometry query table h h') :
    Copied s.bytes (install query s table h h').bytes h.data h'.data (stride query*h.len) := by
  obtain ⟨full,larger,_,_,_,_,nextApart,movement⟩ := geometry
  intro offset inside
  have cap : h.len ≤ h'.capacity := full ▸ (Nat.le_of_lt larger)
  have width := Nat.mul_le_mul_left (stride query) cap
  change VecHeader14.write (move query s.bytes h h') table h' (h'.data+offset) = _
  rw [VecHeader14.write_outside _ _ _ _ (by unfold disjoint at nextApart; omega)]
  by_cases same : h'.data = h.data
  · simp [move,same]
  · have apart := movement.resolve_left same
    rw [move,ite_eq_right same,NativeUseSearchMemory14.clear_outside (by unfold disjoint at apart; omega)]
    exact NativeUseSearchMemory14.relocate_exact _ _ _ _ _ offset inside

theorem header {query : Query} {s : State} {table : Nat} {h h' : Header}
    (loaded : VecHeader14.read s.bytes table = some h) (geometry : Geometry query table h h') :
    VecHeader14.read (install query s table h h').bytes table = some h' := by
  obtain ⟨positive,aligned,bound,_⟩ := VecHeader14.read_valid _ _ _ loaded
  exact VecHeader14.read_write _ _ _ positive aligned bound geometry.2.2.2.1

def PayloadOutside (query : Query) (s : State) (table : Nat) (h h' : Header) : Prop :=
  ∀ id < h.len, ∀ off,
    (off = 0 ∨ ∃ kind left right, query = .product kind left right ∧ off = 24) →
    ∀ v, VecHeader14.read s.bytes (address query h id+off) = some v →
    ∀ p, v.data ≤ p → p < v.data+8*v.len → Outside query table h h' p

theorem subset_relocated {query : Query} {s : State} {table id offset : Nat} {h h' : Header}
    {ids : List Nat} (geometry : Geometry query table h h') (payloads : PayloadOutside query s table h h')
    (record : id < h.len)
    (field : offset = 0 ∨ ∃ kind left right, query = .product kind left right ∧ offset = 24)
    (source : SubsetAt s (address query h id+offset) ids) :
    SubsetAt (install query s table h h') (address query h' id+offset) ids := by
  let t := install query s table h h'
  have bound : stride query*id+offset+24 ≤ stride query*h.len := by
    rcases field with rfl | ⟨kind,l,r,rfl,rfl⟩
    · cases query <;> simp [stride] <;> omega
    · simp [stride]; omega
  have preserved := (node_bytes (s := s) geometry).read_bytes (offset := stride query*id+offset)
    (width := 24) bound
  have oldFit := Nat.le_of_eq geometry.1
  have newFit : h.len ≤ h'.capacity := oldFit.trans geometry.2.1.le
  refine NativeUseSearchKey14.subset_transport source (fun v got => ?_) (fun v got p lo hi => ?_)
  · obtain ⟨positive,aligned,within,_⟩ := VecHeader14.read_valid _ _ _ got
    have ready : 0 < address query h' id+offset ∧
        (address query h' id+offset)%8 = 0 ∧ address query h' id+offset+24 ≤ 2^64 := by
      have nonzero := geometry.2.2.2.1.2.1
      have align := geometry.2.2.2.2.1.1
      have extent := geometry.2.2.2.2.1.2.2.2.2
      have span := Nat.mul_le_mul_left (stride query) newFit
      change h'.data+stride query*h'.capacity ≤ 2^64 at extent
      rcases field with rfl | ⟨kind,l,r,rfl,rfl⟩
      · cases query <;> simp [stride,address] at * <;> omega
      · simp [stride,address] at *; omega
    unfold VecHeader14.read at got ⊢
    rw [ite_eq_left ready]
    rw [ite_eq_left ⟨positive,aligned,within⟩] at got
    simpa only [address,Nat.add_assoc,preserved] using got
  · exact frame oldFit newFit (payloads id record offset field v got p lo hi)

theorem keys_preserved {query : Query} {s : State} {table : Nat} {h h' : Header} {store : Store query}
    (known : TableAt s table store) (loaded : VecHeader14.read s.bytes table = some h)
    (geometry : Geometry query table h h') (payloads : PayloadOutside query s table h h') :
    TableAt (install query s table h h') table store := by
  obtain ⟨v,read,size,_,entries⟩ := known.entries
  cases Option.some.inj (loaded.symm.trans read)
  refine ⟨⟨h',header loaded geometry,geometry.2.2.1.trans size,geometry.2.2.2.2.1,?_⟩⟩
  intro id node selected
  have inside : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  have parts := entries id node selected
  cases query with
  | single g =>
    exact subset_relocated geometry payloads inside (Or.inl rfl) parts
  | product kind left right =>
    exact ⟨subset_relocated geometry payloads inside (Or.inl rfl) parts.1,
      subset_relocated geometry payloads inside (Or.inr ⟨kind,left,right,rfl,rfl⟩) parts.2⟩

theorem parents_preserved {query : Query} {s : State} {table : Nat} {h h' : Header} {store : Store query}
    (known : NativeUseSearchWitness14.TableAt s (parentLayout query table) store)
    (loaded : VecHeader14.read s.bytes table = some h) (geometry : Geometry query table h h') :
    NativeUseSearchWitness14.TableAt (install query s table h h') (parentLayout query table) store := by
  obtain ⟨v,read,size,_,entries⟩ := known.header
  have atTable : (parentLayout query table).header = table := by cases query <;> rfl
  rw [atTable] at read
  cases Option.some.inj (loaded.symm.trans read)
  have copied := node_bytes (s := s) geometry
  have fits : (parentLayout query table).fits h' := by
    have ok := geometry.2.2.2.2.1
    cases query <;> simpa [NativeUseSearchWitness14.Layout.fits,NativeUseSearchTable14.Table.fits,
      parentLayout,NativeUseSearchWitness14.Layout.single,NativeUseSearchWitness14.Layout.product,layout,stride] using ok
  refine ⟨⟨h',atTable.symm ▸ header loaded geometry,geometry.2.2.1.trans size,fits,?_⟩⟩
  intro id node selected
  have inside : id < h.len := size.symm ▸ (List.getElem?_eq_some_iff.mp selected).1
  let off := stride query*id+(parentLayout query table).parentOffset
  have eqOld : parentAddress (parentLayout query table) h id = h.data+off := by cases query <;> simp [off,parentAddress,parentLayout,stride,Nat.add_assoc,Layout.single,Layout.product]
  have eqNew : parentAddress (parentLayout query table) h' id = h'.data+off := by cases query <;> simp [off,parentAddress,parentLayout,stride,Nat.add_assoc,Layout.single,Layout.product]
  have extent : off+12 ≤ stride query*h.len := by
    cases query <;> simp [off,parentLayout,stride,Layout.single,Layout.product] <;> omega
  have old := entries id node selected
  rw [eqOld] at old
  rw [eqNew]
  have c := copied.read_bytes (offset := off+8) (width := 4) (by omega)
  have word := copied.read_bytes (offset := off) (width := 8) (by omega)
  cases incoming : node.incoming with
  | none =>
    rw [incoming] at old
    cases old with
    | root scalar =>
      exact .root (by simpa only [Nat.add_assoc] using c.trans (by simpa only [Nat.add_assoc] using scalar))
  | some pair =>
    obtain ⟨parent, letter⟩ := pair
    rw [incoming] at old
    cases old with
    | child w scalar =>
      exact .child ⟨word.trans w.word,w.within⟩
        (by simpa only [Nat.add_assoc] using c.trans (by simpa only [Nat.add_assoc] using scalar))

end RegexRel.SourceMatch.Trust.NativeUseSearchTableGrow14
