module

public import RegexRel.SourceMatch.Trust.NativeUseSearchWriteCheck14
public import RegexRel.SourceMatch.Trust.NativeUseSearchScanPlan14

/-! Check the local iterator and counter writes against the finite
    footprints of the graph, registered labels and search storage.
    The heap suffix is protected by an ordinary end-address bound. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchReadCheck14

open NativeDomainOwners14 (State)
open NativeLoan14 (Place)
open NativeNormalize14 (registered)
open NativeUseSearchAttempt14 (Layout Protected)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchLayoutCheck14 (Avoids Covered Range avoids_of_separated separated tableRegions)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (Views)
open NativeUseSearchQueue14 (Descriptor WordAt)
open NativeUseSearchWriteCheck14 (iteratorRegions storeRegions)
open RustSearchMachine (Query)
open RustSearchStorage (Store)
open VecHeader14 (Header)

def owned (s : State) (places : List Place) : List Range :=
  places.flatMap (fun place =>
    (registered s.owners place).toList.flatMap (fun r => [⟨place.address,24⟩,⟨r.data,8*r.capacity⟩]))

theorem owned_covered {s : State} {places : List Place} {p : Nat}
    (live : NativeUseSearchFrames14.OwnedByte s places p) : Covered (owned s places) p := by
  obtain ⟨owner,member,r,seen,loHi⟩ := live
  have contained (lo width : Nat) (chosen : (⟨lo,width⟩ : Range) ∈ [⟨owner.address,24⟩,⟨r.data,8*r.capacity⟩])
      (range : lo ≤ p ∧ p < lo+width) : Covered (owned s places) p :=
    ⟨⟨lo,width⟩,List.mem_flatMap.mpr ⟨owner,member,by simpa [seen] using chosen⟩,range⟩
  rcases loHi with first | second
  · exact contained owner.address 24 (by simp) first
  · exact contained r.data (8*r.capacity) (by simp) second

def rowRanges (s : State) (view : NativeUseStep14.NfaView) (h : Header) (id : Nat) : List Range :=
  let row := NativeUseSearchFrames14.rowHeader view h id
  ⟨row,24⟩::((VecHeader14.read s.bytes row).toList.map fun v => ⟨v.data,NativeUseAdvance14.stride*v.len⟩)

def viewRanges (s : State) (v : NativeUseStep14.NfaView) : List Range :=
  ⟨v.stateHeader,24⟩::((NativeUseStep14.stateHeader v s).toList.flatMap fun h =>
    (List.range h.len).flatMap (rowRanges s v h))

theorem view_covered {s : State} {v : NativeUseStep14.NfaView} {p : Nat}
    (live : NativeUseSearchFrames14.GraphByte s v p) : Covered (viewRanges s v) p := by
  rcases live with ⟨lo,hi⟩ | ⟨h,id,loaded,inside,record⟩
  · exact ⟨⟨v.stateHeader,24⟩,by simp [viewRanges],lo,hi⟩
  · have listed (r : Range) (inRow : r ∈ rowRanges s v h id) : r ∈ viewRanges s v := by
      have member : r ∈ (List.range h.len).flatMap (rowRanges s v h) :=
        List.mem_flatMap.mpr ⟨id,List.mem_range.mpr inside,inRow⟩
      simp [viewRanges,loaded,member]
    rcases record with ⟨lo,hi⟩ | ⟨row,decoded,lo,hi⟩
    · exact ⟨⟨NativeUseSearchFrames14.rowHeader v h id,24⟩,listed _ (by simp [rowRanges]),lo,hi⟩
    · exact ⟨⟨row.data,NativeUseAdvance14.stride*row.len⟩,listed _ (by simp [rowRanges,decoded]),lo,hi⟩

def graphs (s : State) : (query : Query) → Views query → List Range
  | .single _, v => viewRanges s v
  | .product _ _ _, (a,b) => viewRanges s a ++ viewRanges s b

theorem graphs_covered {s : State} {query : Query} {views : Views query} {p : Nat}
    (live : NativeUseSearchFrames14.GraphsByte s query views p) : Covered (graphs s query views) p := by
  cases query with
  | single _ => exact view_covered live
  | product _ left right =>
    obtain ⟨a,b⟩ := views
    rcases live with first | second
    · obtain ⟨r,seen,contains⟩ := view_covered first
      exact ⟨r,List.mem_append_left _ seen,contains⟩
    · obtain ⟨r,seen,contains⟩ := view_covered second
      exact ⟨r,List.mem_append_right _ seen,contains⟩

def readRegions (s : State) (l : Layout) (q : Descriptor) (addresses : List Nat) (places : List Place)
    (query : Query) (views : Views query) : List Range :=
  (owned s places ++ graphs s query views) ++ storeRegions s l.storage q addresses query

def pointerWrite (l : Layout) : Range :=
  ⟨NativeUseSearchIterator14.currentAddress l.iterator,8⟩

def counterWrite (l : Layout) : Range := ⟨l.generated,8⟩

def headWords (l : Layout) : List Range := [⟨l.clock.address,8⟩,counterWrite l]

def yieldedApart (s : State) (l : Layout) : Bool :=
  match NativeUseSearchIterator14.next s l.iterator with
  | some (some item) => separated [counterWrite l] (iteratorRegions item.state l.iterator)
  | _ => true

structure Checks (s : State) (l : Layout) (q : Descriptor) (addresses : List Nat) (places : List Place)
    (limit : Nat) (query : Query) (views : Views query) : Prop where
  noAlias : separated [pointerWrite l,counterWrite l] (readRegions s l q addresses places query views) = true
  pointerEnd : (pointerWrite l).base+8 ≤ limit
  counterEnd : l.generated+8 ≤ limit
  oldWords : separated [pointerWrite l] (headWords l) = true
  yielded : yieldedApart s l = true

def check (s : State) (l : Layout) (q : Descriptor) (addresses : List Nat) (places : List Place)
    (limit : Nat) (query : Query) (views : Views query) : Bool :=
  separated [pointerWrite l,counterWrite l] (readRegions s l q addresses places query views) &&
    decide ((pointerWrite l).base+8 ≤ limit) && decide (l.generated+8 ≤ limit) &&
    separated [pointerWrite l] (headWords l) && yieldedApart s l

theorem check_sound {s : State} {l : Layout} {q : Descriptor} {addresses : List Nat} {places : List Place}
    {limit : Nat} {query : Query} {views : Views query}
    (checked : check s l q addresses places limit query views = true) :
    Checks s l q addresses places limit query views := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨noAlias,pointerEnd⟩,counterEnd⟩,oldWords⟩,yielded⟩ := checked
  exact ⟨noAlias,pointerEnd,counterEnd,oldWords,yielded⟩

theorem separate {s : State} {l : Layout} {q : Descriptor} {addresses : List Nat}
    {places : List Place} {limit : Nat} {query : Query} {views : Views query}
    (checks : Checks s l q addresses places limit query views)
    {p : Nat} (needed : Protected s l q addresses places limit query views p) :
    NativeUseSearchIterator14.Outside l.iterator p ∧ NativeUseSearchGenerate14.Outside l.generated p := by
  have came : (limit ≤ p) ∨ Covered (readRegions s l q addresses places query views) p := by
    rcases needed with (label | high | graph | table) | store
    · obtain ⟨r,member,inside⟩ := owned_covered label
      exact Or.inr ⟨r,List.mem_append_left _ (List.mem_append_left _ member),inside⟩
    · exact Or.inl high
    · obtain ⟨r,member,inside⟩ := graphs_covered graph
      exact Or.inr ⟨r,List.mem_append_left _ (List.mem_append_right _ member),inside⟩
    · obtain ⟨r,member,inside⟩ := NativeUseSearchWriteCheck14.store_covered
        (layout := l.storage) (q := q) (addresses := addresses) (Or.inl (Or.inl table))
      exact Or.inr ⟨r,List.mem_append_right _ member,inside⟩
    · obtain ⟨r,member,inside⟩ := NativeUseSearchWriteCheck14.store_covered store
      exact Or.inr ⟨r,List.mem_append_right _ member,inside⟩
  rcases came with high | memory
  · exact ⟨Or.inr (checks.pointerEnd.trans high),Or.inr (checks.counterEnd.trans high)⟩
  · have away := avoids_of_separated checks.noAlias memory
    exact ⟨away (pointerWrite l) (by simp),away (counterWrite l) (by simp)⟩

theorem clock_apart {s : State} {l : Layout} {q : Descriptor} {addresses : List Nat}
    {places : List Place} {limit : Nat} {query : Query} {views : Views query}
    (checks : Checks s l q addresses places limit query views)
    {p : Nat} (lo : l.clock.address ≤ p) (hi : p < l.clock.address+8) :
    NativeUseSearchIterator14.Outside l.iterator p :=
  avoids_of_separated checks.oldWords (⟨⟨l.clock.address,8⟩,by simp [headWords],lo,hi⟩ : Covered (headWords l) p)
    (pointerWrite l) (by simp)

theorem counter_apart {s : State} {l : Layout} {q : Descriptor} {addresses : List Nat}
    {places : List Place} {limit : Nat} {query : Query} {views : Views query}
    (checks : Checks s l q addresses places limit query views)
    {p : Nat} (lo : l.generated ≤ p) (hi : p < l.generated+8) :
    NativeUseSearchIterator14.Outside l.iterator p :=
  avoids_of_separated checks.oldWords (⟨counterWrite l,by simp [headWords],lo,hi⟩ : Covered (headWords l) p)
    (pointerWrite l) (by simp)

theorem iterator_apart {s : State} {l : Layout} {q : Descriptor} {addresses : List Nat}
    {places : List Place} {limit : Nat} {query : Query} {views : Views query}
    (checks : Checks s l q addresses places limit query views)
    {item : NativeUseSearchIterator14.Yield} (next : NativeUseSearchIterator14.next s l.iterator = some (some item))
    {p : Nat} (live : NativeUseSearchIterator14.ByteAt item.state l.iterator p) :
    NativeUseSearchGenerate14.Outside l.generated p := by
  have inside := NativeUseSearchWriteCheck14.iterator_covered live
  have allowed := checks.yielded
  simp only [yieldedApart,next] at allowed
  exact avoids_of_separated allowed inside (counterWrite l) (by simp)

end RegexRel.SourceMatch.Trust.NativeUseSearchReadCheck14
