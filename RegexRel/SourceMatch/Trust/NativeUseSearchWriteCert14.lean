module

public import RegexRel.SourceMatch.Trust.NativeUseSearchWriteCheck14

/-! The executable candidate check selects the write obligations
    for the observed visited-key branch. A fresh entry below the
    cap checks the native node and deque plans. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseSearchWriteCert14

open NativeDomainOwners14 (State)
open NativeNormalize14 (disjoint)
open NativeUseSearchAttempt14 (Layout)
open NativeUseSearchCommitGrowth14 (StateAt)
open NativeUseSearchKeyClone14 (Bounded Room left right)
open NativeUseSearchKeyStore14 (Legal)
open NativeUseSearchLayoutCheck14 (avoids_of_separated separated successorWrites)
open NativeUseSearchMemory14 (SameBytes)
open NativeUseSearchQueue14 (Descriptor)
open NativeUseSearchRegister14 (Layouts child)
open NativeUseSearchWriteCheck14 (Checks avoids_key keyWrites noCloneAlias runtimeRegions storeRegions)
open RustSearchMachine (Key Query)
open SourceRelation.Checked
open SourceRelation.Checked.CapturedKeys14 (Image Program)
open VecHeader14 (Header)

def room (l : NativeUseSearchKeyClone14.Layout) : (query : Query) → Key query → Bool
  | .single _, ids => decide (Legal l.base (left l ids.length))
  | .product _ _ _, (a,b) => decide (Legal l.base (left l a.length)) &&
      decide (Legal (l.base+24) (right l b.length)) &&
      decide (disjoint l.firstData (8*a.length) (l.base+24) 24) &&
      decide (disjoint l.secondData (8*b.length) l.base 24) &&
      decide (disjoint l.firstData (8*a.length) l.secondData (8*b.length))

theorem room_sound {query : Query} {l : NativeUseSearchKeyClone14.Layout} {key : Key query}
    (checked : room l query key = true) : Room l query key := by
  cases query with
  | single _ =>
    change Legal l.base (left l key.length)
    exact of_decide_eq_true checked
  | product _ _ _ =>
    obtain ⟨a,b⟩ := key
    simp only [room,Bool.and_eq_true,decide_eq_true_eq] at checked
    exact ⟨checked.1.1.1.1,checked.1.1.1.2,checked.1.1.2,checked.1.2,checked.2⟩

def continuation {query : Query} (program : Program) (service : KeyServices14.Service) (s : State)
    (l : Layout) (q : Descriptor) (h : Header) (addresses : List Nat) (allocation : Layouts)
    (parent limit : Nat) (letter : Scalar) (key : Key query) : Bool :=
  match NativeUseSearchRegister14.stage program query s allocation key with
  | none => false
  | some t =>
    NativeUseSearchCommitLayout14.retain query t l.storage.table l.storage.queue allocation.successor h q
      (addresses++[allocation.visited.base]) &&
    match NativeUseSearchVisited14.lookup program service t query allocation.visited.base addresses with
    | none => false
    | some seen =>
      if !seen && decide (h.len < limit) then
        NativeUseSearchLayoutCheck14.check query t l.storage.table l.storage.queue allocation.successor h q
          (child allocation parent letter)
      else true

def check {query : Query} (program : Program) (service : KeyServices14.Service) (s : State)
    (l : Layout) (q : Descriptor) (h : Header) (addresses : List Nat) (allocation : Layouts)
    (parent limit : Nat) (letter : Scalar) (key : Key query) : Bool :=
  room allocation.temporary query key && room allocation.visited query key && noCloneAlias s allocation key &&
    separated (keyWrites allocation.temporary query key ++ keyWrites allocation.visited query key)
      (storeRegions s l.storage q addresses query) &&
    separated
      ((keyWrites allocation.temporary query key ++ keyWrites allocation.visited query key) ++
        successorWrites allocation.successor query l.storage.table l.storage.queue h q)
      (runtimeRegions s l) &&
    continuation program service s l q h addresses allocation parent limit letter key

theorem sound {rows} (im : Image rows) (service : KeyServices14.Service)
    {query : Query} {s : State} {l : Layout} {q : Descriptor} {h : Header}
    {addresses : List Nat} {allocation : Layouts} {before : RustSearchInit.State query}
    {parent limit : Nat} {letter : Scalar} {key : Key query}
    (physical : StateAt s l.storage q addresses before.store)
    (loaded : VecHeader14.read s.bytes l.storage.table = some h)
    (bound : Bounded query key)
    (checked : check im.program service s l q h addresses allocation parent limit letter key = true) :
    Checks im.program s l q h addresses allocation before parent limit letter key := by
  simp only [check,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨original,cloned⟩,separate⟩,stored⟩,running⟩,next⟩ := checked
  have source := room_sound original
  have copy := room_sound cloned
  refine ⟨bound,source,copy,separate,stored,running,?_⟩
  let room : NativeUseSearchRegister14.WriteRoom s allocation key :=
    ⟨bound,source,copy,fun t ran p live => by
      have apart := separate
      simp only [noCloneAlias,ran] at apart
      exact avoids_key (avoids_of_separated apart (NativeUseSearchLayoutCheck14.key_covered live))⟩
  obtain ⟨t,ran,_,copied,_,frame⟩ := NativeUseSearchRegister14.stage_exact im room
  simp only [ran,continuation,Bool.and_eq_true] at next ⊢
  have stable (p : Nat) (part : NativeUseSearchRegister14.StateByte s l.storage q addresses query p) :
      t.bytes p = s.bytes p := by
    have away := avoids_of_separated stored (NativeUseSearchWriteCheck14.store_covered (Or.inl part))
    exact frame p (avoids_key away.left) (avoids_key away.right)
  have kept := NativeUseSearchRegister14.state_frame physical stable
  have lookup := NativeUseSearchVisited14.contains_exact im service copied kept.visited
  obtain ⟨header,start,len,_,_⟩ := physical.nodes.keys.entries
  have count : h.len = before.store.nodes.length :=
    (congrArg Header.len (Option.some.inj (loaded.symm.trans start))).trans len
  refine ⟨?_,next.1⟩
  intro unseen space
  have absent : RustSearchStorage.visitedLookup before.store key = false :=
    Bool.eq_false_iff.mpr (fun found => unseen ((RustSearchStorage.visited_lookup_exact _ _).mp found))
  have fresh : h.len < limit := count.symm ▸ space
  simpa [lookup,absent,fresh] using next.2

end RegexRel.SourceMatch.Trust.NativeUseSearchWriteCert14
