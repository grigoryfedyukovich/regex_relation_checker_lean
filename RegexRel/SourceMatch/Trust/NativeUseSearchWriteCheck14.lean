module

public import RegexRel.SourceMatch.Trust.NativeUseSearchCommitLayout14
public import RegexRel.SourceMatch.Trust.NativeUseSearchAttempt14

/-! Derive a live candidate's write geometry from finite intervals.
    This joins the computed enqueue check with key publication,
    cloning, and preservation of the native iterator and counter. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchWriteCheck14

open NativeDomainOwners14 (State)
open NativeUseSearchAttempt14 (Layout RuntimeByte Writes)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchKeyClone14 (Apart Bounded Room)
open NativeUseSearchLayoutCheck14
  (Avoids Covered Range avoids_of_separated keyCells keyRegions ringRegions separated successorWrites tableRegions)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchNext14 (GraphsAt Views)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchRegister14 (Layouts child)
open RustSearchMachine (Key Query)
open SourceRelation.Checked.CapturedKeys14 (Image Program)
open VecHeader14 (Header)

def keyWrites (layout : NativeUseSearchKeyClone14.Layout) : (query : Query) → Key query → List Range
  | .single _, ids => [⟨layout.base,24⟩,⟨layout.firstData,8*ids.length⟩]
  | .product _ _ _, (a,b) =>
    [⟨layout.base,24⟩,⟨layout.firstData,8*a.length⟩,
      ⟨layout.base+24,24⟩,⟨layout.secondData,8*b.length⟩]

theorem avoids_key {query : Query} {key : Key query} {layout : NativeUseSearchKeyClone14.Layout} {p : Nat}
    (away : Avoids (keyWrites layout query key) p) : Apart layout query key p := by
  cases query with
  | single _ => exact ⟨away ⟨layout.base,24⟩ (by simp [keyWrites]),
      away ⟨layout.firstData,8*key.length⟩ (by simp [keyWrites])⟩
  | product _ _ _ =>
    obtain ⟨a,b⟩ := key
    exact ⟨⟨away ⟨layout.base,24⟩ (by simp [keyWrites]),
      away ⟨layout.firstData,8*a.length⟩ (by simp [keyWrites])⟩,
      ⟨away ⟨layout.base+24,24⟩ (by simp [keyWrites]),
      away ⟨layout.secondData,8*b.length⟩ (by simp [keyWrites])⟩⟩

def storeRegions (s : State) (layout : NativeUseSearchCommit14.Layout) (q : Descriptor)
    (addresses : List Nat) (query : Query) : List Range :=
  ((tableRegions query s layout.table ++ ringRegions layout.queue q) ++ keyCells query s addresses) ++
    [⟨layout.stateLimit,8⟩]

theorem store_covered {s : State} {layout : NativeUseSearchCommit14.Layout} {q : Descriptor}
    {addresses : List Nat} {query : Query} {p : Nat}
    (live : NativeUseSearchRegister14.Protected s layout q addresses query p) :
    Covered (storeRegions s layout q addresses query) p := by
  rcases live with state | ⟨lo,hi⟩
  · have relevant : Covered ((tableRegions query s layout.table ++ ringRegions layout.queue q) ++
        keyCells query s addresses) p := by
      rcases state with key | parent | ring | ⟨base,member,key⟩
      · obtain ⟨r,seen,inside⟩ := NativeUseSearchLayoutCheck14.table_covered (Or.inl key)
        exact ⟨r,List.mem_append_left _ (List.mem_append_left _ seen),inside⟩
      · obtain ⟨r,seen,inside⟩ := NativeUseSearchLayoutCheck14.table_covered (Or.inr parent)
        exact ⟨r,List.mem_append_left _ (List.mem_append_left _ seen),inside⟩
      · obtain ⟨r,seen,inside⟩ := NativeUseSearchLayoutCheck14.ring_covered.mp ring
        exact ⟨r,List.mem_append_left _ (List.mem_append_right _ seen),inside⟩
      · obtain ⟨r,seen,inside⟩ := NativeUseSearchLayoutCheck14.cell_covered member key
        exact ⟨r,List.mem_append_right _ seen,inside⟩
    obtain ⟨r,seen,inside⟩ := relevant
    exact ⟨r,List.mem_append_left _ seen,inside⟩
  · exact ⟨⟨layout.stateLimit,8⟩,List.mem_append_right _ (by simp),lo,hi⟩

def chars (s : State) (base : Nat) : List Range :=
  ((do
    let current ← NativeReceiverBytesLayout14.readWord s.bytes (NativeUseSearchIterator14.currentAddress base)
    let stop ← NativeReceiverBytesLayout14.readWord s.bytes (NativeUseSearchIterator14.endAddress base)
    return ⟨current,stop-current⟩) : Option Range).toList

def iteratorRegions (s : State) (base : Nat) : List Range := ⟨base,32⟩::chars s base

theorem iterator_covered {s : State} {base p : Nat} (live : NativeUseSearchIterator14.ByteAt s base p) :
    Covered (iteratorRegions s base) p := by
  rcases live with ⟨lo,hi⟩ | ⟨lo,hi⟩ | ⟨current,stop,ptr,limit,lo,hi⟩
  · refine ⟨⟨base,32⟩,by simp [iteratorRegions],?_⟩
    change base ≤ p ∧ p < base+32
    unfold NativeUseSearchIterator14.currentAddress at lo hi
    omega
  · refine ⟨⟨base,32⟩,by simp [iteratorRegions],?_⟩
    change base ≤ p ∧ p < base+32
    unfold NativeUseSearchIterator14.endAddress at lo hi
    omega
  · refine ⟨⟨current,stop-current⟩,by simp [iteratorRegions,chars,ptr.loaded,limit.loaded],?_⟩
    change current ≤ p ∧ p < current+(stop-current)
    omega

def runtimeRegions (s : State) (l : Layout) : List Range :=
  iteratorRegions s l.iterator ++ [⟨l.generated,8⟩]

theorem runtime_covered {s : State} {l : Layout} {p : Nat} (live : RuntimeByte s l p) :
    Covered (runtimeRegions s l) p := by
  rcases live with cursor | ⟨lo,hi⟩
  · obtain ⟨r,seen,inside⟩ := iterator_covered cursor
    exact ⟨r,List.mem_append_left _ seen,inside⟩
  · exact ⟨⟨l.generated,8⟩,List.mem_append_right _ (by simp),lo,hi⟩

theorem bounded {query : Query} {s : State} {places : List NativeLoan14.Place}
    {views : Views query} {key : Key query}
    (graphs : GraphsAt s places query views) (valid : RustSearchMachine.Valid query key) :
    Bounded query key := by
  have side {g : RustNfaArena.Nfa} {v : NativeUseStep14.NfaView} {ids : List Nat}
      (graph : NativeUseStep14.GraphAt s places v g) (canonical : RustNfaSubset.Canonical g.states.length ids) :
      ∀ id ∈ ids, id < 2^64 := by
    obtain ⟨h,header,size⟩ := graph.header
    have legal := (VecHeader14.read_valid s.bytes v.stateHeader h header).2.2.2
    intro id member
    have inside := canonical.2 id member
    have short := legal.1
    have cap := legal.2.2.2.1
    omega
  cases query with
  | single _ => exact side graphs valid
  | product _ _ _ =>
    obtain ⟨a,b⟩ := key
    obtain ⟨first,second⟩ := views
    exact ⟨side graphs.1 valid.1,side graphs.2 valid.2⟩

def noCloneAlias {query : Query} (s : State) (allocation : Layouts) (key : Key query) : Bool :=
  match NativeUseSearchKeyClone14.publish s allocation.temporary query key with
  | none => false
  | some t => separated (keyWrites allocation.visited query key) (keyRegions query t allocation.temporary.base)

structure Checks {query : Query} (program : Program) (s : State) (l : Layout) (q : Descriptor)
    (h : Header) (addresses : List Nat) (allocation : Layouts) (before : RustSearchInit.State query)
    (parent limit : Nat) (letter : Scalar) (key : Key query) : Prop where
  bounded : Bounded query key
  original : Room allocation.temporary query key
  clone : Room allocation.visited query key
  noAlias : noCloneAlias s allocation key = true
  storeFrame : separated (keyWrites allocation.temporary query key ++ keyWrites allocation.visited query key)
    (storeRegions s l.storage q addresses query) = true
  runtime : separated
    ((keyWrites allocation.temporary query key ++ keyWrites allocation.visited query key) ++
      successorWrites allocation.successor query l.storage.table l.storage.queue h q)
    (runtimeRegions s l) = true
  successor : match NativeUseSearchRegister14.stage program query s allocation key with
    | none => False
    | some t => (key ∉ before.store.visited → before.store.nodes.length < limit →
        NativeUseSearchLayoutCheck14.check query t l.storage.table l.storage.queue allocation.successor h q
          (child allocation parent letter) = true) ∧
      NativeUseSearchCommitLayout14.retain query t l.storage.table l.storage.queue allocation.successor h q
        (addresses++[allocation.visited.base]) = true

theorem writes {rows : List String} (im : Image rows)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header}
    {addresses : List Nat} {allocation : Layouts} {before : RustSearchInit.State query}
    {parent limit : Nat} {letter : Scalar} {key : Key query}
    (physical : StateAt s l.storage q addresses before.store)
    (loaded : VecHeader14.read s.bytes l.storage.table = some h)
    (checked : Checks im.program s l q h addresses allocation before parent limit letter key) :
    Writes im.program s l q h addresses allocation before parent limit letter key := by
  have originalApart {t : State} (ran : NativeUseSearchKeyClone14.publish s allocation.temporary query key = some t)
      (p : Nat) (needed : NativeUseSearchKey14.KeyByte query t allocation.temporary.base p) :
      Apart allocation.visited query key p := by
    have separated := checked.noAlias
    simp only [noCloneAlias,ran] at separated
    exact avoids_key (avoids_of_separated separated (NativeUseSearchLayoutCheck14.key_covered needed))
  have room : NativeUseSearchRegister14.WriteRoom s allocation key :=
    ⟨checked.bounded,checked.original,checked.clone,fun _ => originalApart⟩
  have separated (p : Nat) (needed : NativeUseSearchRegister14.Protected s l.storage q addresses query p) :
      Apart allocation.temporary query key p ∧ Apart allocation.visited query key p := by
    have away := avoids_of_separated checked.storeFrame (store_covered needed)
    exact ⟨avoids_key away.left,avoids_key away.right⟩
  obtain ⟨t,ran,_,_,_,kept⟩ := NativeUseSearchRegister14.stage_exact im room
  have same (p : Nat) (needed : NativeUseSearchRegister14.Protected s l.storage q addresses query p) :
      t.bytes p = s.bytes p := (separated p needed).elim (kept p)
  have stable := NativeUseSearchRegister14.state_frame physical (fun p needed => same p (Or.inl needed))
  have header : SameBytes s.bytes t.bytes l.storage.table 24 :=
    fun p lo hi => same p (Or.inl (Or.inl (Or.inl ⟨lo,hi⟩)))
  have later := checked.successor
  simp only [ran] at later
  refine ⟨room,separated,?_,?_,?_⟩
  · intro actual executed keyAt unseen below
    cases Option.some.inj (ran.symm.trans executed)
    exact NativeUseSearchLayoutCheck14.ready (header.read_header.trans loaded) stable.nodes keyAt stable.ring
      (NativeUseSearchLayoutCheck14.check_sound (later.1 unseen below))
  · intro actual executed a member p needed
    cases Option.some.inj (ran.symm.trans executed)
    exact NativeUseSearchCommitLayout14.retained later.2 a member p needed
  · intro p live
    have away := avoids_of_separated checked.runtime (runtime_covered live)
    exact ⟨avoids_key away.left.left,avoids_key away.left.right,
      NativeUseSearchLayoutCheck14.avoids_successor away.right⟩

end RegexRel.SourceMatch.Trust.NativeUseSearchWriteCheck14
