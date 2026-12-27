module

public import RegexRel.SourceMatch.Trust.NativeLiveUnion14
public import RegexRel.SourceMatch.Trust.NativeRangeBorrow14

/-! Parser range call through the return to bb68. Issue _89 from _9 and
write it before calling from_interval. Then initialize _91 and invoke
the union using the same reference. The deferred-loan presentation serves
as a proof device for the full execution, including failed pool search. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeEarlyClass14

open NativeClassUpdate14
open NativeClassLocals14 (install)
open NativeClassEntry14 (Owned Loop)
open NativeLiveUnion14 (withLeft invoke)
open NativeClassGuard14 (checkedRun Tracking Guarded)
open NativeDomainOwners14 (State)
open NativeRangeOwner14 (StoragePair)
open NativeLoan14 (Place Pointer borrow locate)
open NativeNormalize14 (Memory registered)
open NativeFrame14 (Stack Region)
open NativeSetCall14 (Value)
open MirIntervalBytes14 (Heap)

variable {cap : Nat} {f : Region} {s : Stack Value} {u after : State}
  {p q : Place} {kept : List Place} {pool : List Candidate}
  {layout : StoragePair} {lo hi : Scalar}

theorem id_bound {bytes m places r} (heap : NativeHeapGuard14.Valid bytes m places)
    (member : r ∈ places) : r.id < m.nextId := by
  obtain ⟨_,_,reg,_⟩ := heap.live r member
  obtain ⟨_,found,_⟩ := NativeHeapGuard14.locate_registered reg
  obtain ⟨atAddr,eq⟩ := NativeLoan14.locate_sound found
  rw [← eq]
  exact NativeRegistry14.id_lt_nextId heap.registry atAddr

theorem early_ready (loop : Loop cap f s u.bytes u.owners p kept) :
    ∃ ptr live, borrow u.owners p.address p .shared = some (ptr,live) := by
  obtain ⟨a,found,free⟩ := loop.owner
  obtain ⟨r,_,reg,_⟩ := loop.heap.live p (by simp)
  have payload : a.payload = some r := by simpa [registered,found] using reg
  simp [borrow,found,free,payload]

theorem returned (loop : Loop cap f s u.bytes u.owners p kept)
    (made : NativeRangeOwner14.run u layout (p :: kept) lo hi = some (.returned after q)) :
    Loop cap f s after.bytes after.owners p (q :: kept) ∧ Owned after.owners q ∧ q ∉ kept := by
  obtain ⟨r,found,_,id⟩ := NativeRangeOwner14.destination made
  have fresh : q ∉ p :: kept := by
    intro mem
    have := id_bound loop.heap mem
    omega
  exact ⟨loop.frame (NativeRangeOwner14.heap loop.heap made) fresh
      (NativeRangeOwner14.kept_slot made (by simp)) (NativeRangeOwner14.future made),
    ⟨_,found,rfl⟩,fun mem => fresh (List.mem_cons_of_mem _ mem)⟩

theorem initial (loop : Loop cap f s u.bytes u.owners p kept)
    (made : NativeRangeOwner14.run u layout (p :: kept) lo hi = some (.returned after q)) :
    ∃ i : Initial .range cap f (install .range f s q) after.bytes after.owners,
      i.old = p ∧ i.item = q ∧ Tracking i kept := by
  obtain ⟨h,own,fresh⟩ := returned loop made
  exact NativeClassEntry14.derive h own fresh .range

def prepare (cap : Nat) (f : Region) (s : Stack Value) (u : State) (kept : List Place)
    (layout : StoragePair) (lo hi : Scalar) : Option (Stack Value × State) := do
  let .owned p ← (s (f.base+9)).value | none
  let (ptr,live) ← borrow u.owners p.address p .shared
  let held := withLeft .range f s ptr
  let .returned after q ← NativeRangeOwner14.run ⟨u.bytes,live⟩ layout (p :: kept) lo hi | none
  let next ← NativeFrame14.init cap f held 91 (.owned q)
  return (next,after)

theorem init_held {m : Memory} (idle : NativeClassLocals14.Idle cap f s m p)
    (ptr : Pointer) (q : Place) :
    NativeFrame14.init cap f (withLeft .range f s ptr) 91 (.owned q) =
      some (withLeft .range f (install .range f s q) ptr) := by
  have slots := idle.slots
  have vacant : s (f.base+91) = .vacant := idle.source .range
  rw [NativeFrame14.init,NativeFrame14.locate_of_within idle.fits (by omega)]
  simp [withLeft,NativeFrame14.setCell,Kind.site,vacant,NativeFrame14.Cell.value,install,Kind.itemOwner]
  funext j
  by_cases hit : j = f.base+91
  · subst j
    simp [NativeFrame14.setCell]
  · simp [NativeFrame14.setCell,hit]

theorem prepared (loop : Loop cap f s u.bytes u.owners p kept)
    (made : NativeRangeOwner14.run u layout (p :: kept) lo hi = some (.returned after q)) :
    ∃ ptr live, borrow after.owners p.address p .shared = some (ptr,live) ∧
      prepare cap f s u kept layout lo hi =
        some (withLeft .range f (install .range f s q) ptr,⟨after.bytes,live⟩) := by
  obtain ⟨ptr,early,loan⟩ := early_ready loop
  obtain ⟨live,run,late⟩ := NativeRangeBorrow14.handoff (by simp) loan made
  refine ⟨ptr,live,late,?_⟩
  have owner : (s (f.base+9)).value = some (.owned p) := by rw [loop.idle.owner]; rfl
  simp only [prepare,owner,loan,run,init_held loop.idle,Bind.bind,Option.bind_some]
  rfl

def run (cap : Nat) (f : Region) (s : Stack Value) (u : State) (kept : List Place)
    (layout : StoragePair) (lo hi : Scalar) (pool : List Candidate) : Option Result := do
  let (next,live) ← prepare cap f s u kept layout lo hi
  invoke .range cap f next kept pool live.bytes live.owners

theorem run_eq (loop : Loop cap f s u.bytes u.owners p kept)
    (made : NativeRangeOwner14.run u layout (p :: kept) lo hi = some (.returned after q))
    (pool : List Candidate) :
    run cap f s u kept layout lo hi pool =
      checkedRun .range cap f (install .range f s q) kept pool after.bytes after.owners := by
  obtain ⟨ptr,live,late,ready⟩ := prepared loop made
  obtain ⟨i,old,_,_⟩ := initial loop made
  rw [← old] at late
  rw [run,ready]
  exact NativeLiveUnion14.invoke_eq i late kept pool

theorem no_return (loop : Loop cap f s u.bytes u.owners p kept)
    (failed : ∀ a q, NativeRangeOwner14.run u layout (p :: kept) lo hi ≠ some (.returned a q)) :
    prepare cap f s u kept layout lo hi = none := by
  obtain ⟨ptr,early,loan⟩ := early_ready loop
  obtain ⟨a,found,_,stored⟩ := NativeBorrowAcross14.borrow_slot loan
  have owner : (s (f.base+9)).value = some (.owned p) := by rw [loop.idle.owner]; rfl
  have eq := NativeRangeBorrow14.run_patch (s := u) (NativeLoan14.locate_sound found).1
    layout (p :: kept) lo hi
  unfold NativeBorrowAcross14.patch at eq
  rw [← stored] at eq
  simp only [prepare,owner,loan,Bind.bind,Option.bind_some]
  change (NativeRangeOwner14.run ⟨u.bytes,early⟩ layout (p :: kept) lo hi).bind _ = none
  rw [eq]
  cases h : NativeRangeOwner14.run u layout (p :: kept) lo hi with
  | none => rfl
  | some o => cases o with
    | returned a q => exact (failed a q h).elim
    | panicked => rfl

end RegexRel.SourceMatch.Trust.NativeEarlyClass14
