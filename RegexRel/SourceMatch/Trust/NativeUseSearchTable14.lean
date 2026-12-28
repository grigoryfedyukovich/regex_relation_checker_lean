module

public import RegexRel.SourceMatch.Trust.NativeUseSearchSubset14

/-! Selects a SearchNode's subset header from the physical node Vec. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchTable14

open NativeDomainOwners14 (State)
open NativeUseSearchSubset14 (SubsetAt)

structure Table where
  header : Nat
  stride : Nat
  subsetOffset : Nat

def Table.fits (table : Table) (header : VecHeader14.Header) : Prop :=
  header.data % 8 = 0 ∧ table.stride % 8 = 0 ∧ table.subsetOffset % 8 = 0 ∧
    table.subsetOffset + 24 ≤ table.stride ∧ header.data + table.stride*header.capacity ≤ 2^64

instance (table : Table) (header : VecHeader14.Header) : Decidable (table.fits header) := by
  unfold Table.fits
  infer_instance

def nodeKey (table : Table) (s : State) (id : Nat) : Option Nat := do
  let h ← VecHeader14.read s.bytes table.header
  if table.fits h ∧ id < h.len then
    return h.data+table.stride*id+table.subsetOffset
  else none

structure TableAt (s : State) (table : Table) (keys : List (List Nat)) : Prop where
  content : ∃ h, VecHeader14.read s.bytes table.header = some h ∧ h.len = keys.length ∧ table.fits h ∧
    ∀ i ids, keys[i]? = some ids → SubsetAt s (h.data+table.stride*i+table.subsetOffset) ids

theorem node_exact {s : State} {table : Table} {keys : List (List Nat)}
    (ready : TableAt s table keys) {id : Nat} {ids : List Nat} (picked : keys[id]? = some ids) :
    ∃ header, nodeKey table s id = some header ∧ SubsetAt s header ids := by
  obtain ⟨h,read,len,fits,keys⟩ := ready.content
  have inside : id < h.len := len.symm ▸ (List.getElem?_eq_some_iff.mp picked).1
  exact ⟨_,by simp [nodeKey,read,fits,inside],keys id ids picked⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchTable14
