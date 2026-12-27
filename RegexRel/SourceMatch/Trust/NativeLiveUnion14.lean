module

public import RegexRel.SourceMatch.Trust.NativeClassEntry14
public import RegexRel.SourceMatch.Trust.NativeBorrowAcross14
public import RegexRel.SourceMatch.Trust.NativeUnionLoop14

/-! Split the class union at an already issued left reference. Both the
reserved spans and the free candidate search are computed on the memory
where the loan is live. The byte loop is executed on the registered slots. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeLiveUnion14
open NativeClassUpdate14
open NativeClassGuard14 (checkedRun fittingPool)
open NativeFrame14 (Stack Region setCell)
open NativeSetCall14 (Value)
open NativeDomain14 (Slot fetch apart)
open NativeLoan14 (Place Pointer borrow push store)
open NativeNormalize14 (Memory registered view)
open MirIntervalBytes14 (Heap)

variable {m t : Memory} {p : Place} {l : Pointer} {bytes : Heap} {kept : List Place}
  {pool : List Candidate} {k : Kind} {cap : Nat} {f : Region} {s : Stack Value}

theorem loan_view (loan : borrow m p.address p .shared = some (l,t)) :
    t.nextId = m.nextId ∧ registered t = registered m ∧
      ∀ j, (t.atAddress j).isNone = (m.atAddress j).isNone := by
  obtain ⟨a,found,_,rfl⟩ := NativeBorrowAcross14.borrow_slot loan
  have present := (NativeLoan14.locate_sound found).1
  refine ⟨rfl,?_,?_⟩
  · funext q
    by_cases hit : q.address = p.address
    · simp [registered,NativeLoan14.locate,store,hit,present,NativeLoan14.place,push]
      split <;> rfl
    · simp [registered,NativeLoan14.locate,store,hit]
  · intro j
    by_cases hit : j = p.address <;> simp [store,hit,present]

theorem loan_pool (loan : borrow m p.address p .shared = some (l,t))
    (kept : List Place) (pool : List Candidate) :
    fittingPool t kept pool = fittingPool m kept pool := by
  obtain ⟨id,reg,_⟩ := loan_view loan
  unfold fittingPool
  congr 1
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [NativeHeapGuard14.fitsCheck_iff,NativeHeapGuard14.Fits,reg,NativeHeapGuard14.fresh,id]

theorem loan_select (loan : borrow m p.address p .shared = some (l,t))
    (pool : List Candidate) (b : Heap) (u v : Slot) (n : Nat) :
    select pool b t u v n = select pool b m u v n := by
  obtain ⟨id,_,empty⟩ := loan_view loan
  have test : (fun c : Candidate => decide (c.available b t u v n)) =
      (fun c : Candidate => decide (c.available b m u v n)) := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Candidate.available,id,empty]
  unfold select
  rw [test]

def withLeft (k : Kind) (f : Region) (s : Stack Value) (l : Pointer) : Stack Value :=
  setCell s (f.base+k.site.left) (.initialized (.shared l))

def merge (k : Kind) (cap : Nat) (f : Region) (s : Stack Value)
    (p q : Place) (l : Pointer) (a b : Slot) (c : Candidate)
    (bytes : Heap) (t : Memory) : Option Result := do
  let (r, both) ← borrow t q.address q .shared
  let d := c.slot both.nextId
  let (dst, live) ← NativeLoan14.allocate both c.header d.region
  let (_, returned, _) ← NativeSetCall14.call k.site cap f
    (setCell s (f.base+k.site.right) (.initialized (.shared r)))
    (reservations k f dst) bytes live
  let merged ← NativeUnionLoop14.union bytes a b d
  finishCall k cap f returned p q a.region b.region l r merged live

theorem merge_eq (loan : borrow m p.address p .shared = some (l,t))
    (k : Kind) (cap : Nat) (f : Region) (s : Stack Value) (q : Place)
    (a b : Slot) (c : Candidate) (bytes : Heap) :
    merge k cap f (withLeft k f s l) p q l a b c bytes t =
    execute k cap f s p q a b c bytes m := by
  simp only [merge,execute,NativeUnionLoop14.union_eq,loan,withLeft,borrowedStack]
  rfl

def invoke (k : Kind) (cap : Nat) (f : Region) (s : Stack Value)
    (kept : List Place) (pool : List Candidate) (bytes : Heap) (t : Memory) : Option Result := do
  let .owned p ← (s (f.base+9)).value | none
  let .owned q ← (s (f.base+k.itemOwner)).value | none
  let .shared l ← (s (f.base+k.site.left)).value | none
  let sr ← registered t p
  let rr ← registered t q
  let a : Slot := ⟨sr,view p⟩
  let b : Slot := ⟨rr,view q⟩
  if apart a b then
    let xs ← fetch bytes a
    let ys ← fetch bytes b
    let c ← select (fittingPool t kept pool) bytes t a b (xs.length+ys.length)
    merge k cap f s p q l a b c bytes t
  else none

theorem invoke_eq (i : Initial k cap f s bytes m)
    (loan : borrow m i.old.address i.old .shared = some (l,t))
    (kept : List Place) (pool : List Candidate) :
    invoke k cap f (withLeft k f s l) kept pool bytes t =
      checkedRun k cap f s kept pool bytes m := by
  have neq : 9 ≠ k.site.left ∧ k.itemOwner ≠ k.site.left := by cases k <;> decide
  have left : (withLeft k f s l (f.base+9)).value = some (.owned i.old) := by
    simp [withLeft,setCell,neq.1,i.oldLocal,Initial.old,NativeFrame14.Cell.value]
  have right : (withLeft k f s l (f.base+k.itemOwner)).value = some (.owned i.item) := by
    simp [withLeft,setCell,neq.2,i.itemLocal,Initial.item,NativeFrame14.Cell.value]
  have ptr : (withLeft k f s l (f.base+k.site.left)).value = some (.shared l) := by
    simp [withLeft,setCell,NativeFrame14.Cell.value]
  have old : (s (f.base+9)).value = some (.owned i.old) := by rw [i.oldLocal]; rfl
  have item : (s (f.base+k.itemOwner)).value = some (.owned i.item) := by rw [i.itemLocal]; rfl
  simp only [invoke,checkedRun,run,ite_eq_left i.frame,left,right,ptr,old,item,
    (loan_view loan).2.1,loan_pool loan,loan_select loan,merge_eq loan,Option.bind_some,
    Bind.bind]

end RegexRel.SourceMatch.Trust.NativeLiveUnion14
