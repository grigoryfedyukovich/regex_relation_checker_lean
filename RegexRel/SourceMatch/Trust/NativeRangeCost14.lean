module

public import RegexRel.SourceMatch.Trust.NativeEarlyClass14
public import RegexRel.SourceMatch.Trust.NativeClassPool14
public import RegexRel.SourceMatch.Trust.NativeClassCost14
public import RegexRel.SourceMatch.Trust.NativeRangeSuffix14

/-! Charge the range union while the receiver loan is live. The allocation
candidate is constructed from the two observed lengths. The charge is
issued before the candidate search, allocation, or merge. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeRangeCost14

open NativeClassUpdate14 (Initial Result Candidate)
open NativeClassLocals14 (install)
open NativeClassEntry14 (Loop)
open NativeClassCost14 (physical operands oldState itemState exactPool paidRun)
open NativeDomainOwners14 (State)
open NativeLiveUnion14 (withLeft invoke)
open NativeFrame14 (Region Stack)
open NativeSetCall14 (Value)
open NativeLoan14 (Place Pointer borrow)
open NativeNormalize14 (Memory registered)
open MirIntervalBytes14 (Heap)
open MirPaid14 (Meter Exec)
open NativeSuffix14 (nextIndex endAddress)
open MirCharsetConstruct14 (endpoints)

variable {m t : Memory} {bytes : Heap} {p q : Place} {ptr : Pointer}
  {cap : Nat} {f : Region} {s : Stack Value} {u after : State} {kept : List Place}
  {lo hi : Scalar} {index : Nat}

def operand (lo hi : Scalar) : MirPaidClassUnion14.State := ⟨[endpoints lo hi],1⟩

def dest (index : Nat) (old right : MirPaidClassUnion14.State) : Candidate :=
  NativeClassPool14.candidate (nextIndex (NativeRangeSuffix14.mark index))
    (old.words.length + right.words.length)

def bound (index : Nat) (old : MirPaidClassUnion14.State) : Nat :=
  endAddress (nextIndex (NativeRangeSuffix14.mark index)) (old.words.length + 1)

theorem same_reads (loan : borrow m p.address p .shared = some (ptr,t)) :
    physical bytes t = physical bytes m := by
  funext r
  simp only [physical,NativeNormalize14.read,(NativeLiveUnion14.loan_view loan).2.1]

theorem same_operands (i : Initial .range cap f s bytes m)
    (loan : borrow m i.old.address i.old .shared = some (ptr,t)) :
    operands .range f (withLeft .range f s ptr) bytes t = some (oldState i,itemState i) := by
  rw [← NativeClassCost14.operands_eq i]
  simp only [operands,withLeft,NativeFrame14.setCell,NativeClassUpdate14.Kind.site,
    NativeClassUpdate14.Kind.itemOwner,same_reads loan]
  simp

def charge (meter : Meter) (cursor cap : Nat) (f : Region) (s : Stack Value)
    (kept : List Place) (index : Nat) (u : State) : Exec Result :=
  match operands .range f s u.bytes u.owners with
  | none => MirPaid14.lift none
  | some (a,b) =>
    let slots := (NativeClassCost14.request .range a b).slots
    if 2^63 ≤ 8 * slots then MirPaid14.lift none
    else Journal.issue meter.fails meter.parents (NativeClassCost14.cut cursor .range 2 a b) fun _ =>
      MirPaid14.lift (invoke .range cap f s kept
        (exactPool slots [dest index a b]) u.bytes u.owners)

theorem charge_eq (i : Initial .range cap f s bytes m)
    (loan : borrow m i.old.address i.old .shared = some (ptr,t))
    (meter : Meter) (cursor index : Nat) (kept : List Place) :
    charge meter cursor cap f (withLeft .range f s ptr) kept index ⟨bytes,t⟩ =
      paidRun meter cursor .range 2 cap f s kept [dest index (oldState i) (itemState i)] bytes m := by
  simp only [charge,same_operands i loan,paidRun,NativeClassCost14.operands_eq i,
    NativeLiveUnion14.invoke_eq i loan]

def run (meter : Meter) (cursor cap : Nat) (f : Region) (s : Stack Value)
    (u : State) (kept : List Place) (index : Nat) (lo hi : Scalar) : Exec Result :=
  match NativeEarlyClass14.prepare cap f s u kept (NativeRangeSuffix14.layout index) lo hi with
  | none => MirPaid14.lift none
  | some (next,live) => charge meter cursor cap f next kept index live

theorem run_eq (loop : Loop cap f s u.bytes u.owners p kept)
    (made : NativeRangeOwner14.run u (NativeRangeSuffix14.layout index) (p :: kept) lo hi =
      some (.returned after q))
    (i : Initial .range cap f (install .range f s q) after.bytes after.owners)
    (old : i.old = p) (meter : Meter) (cursor : Nat) :
    run meter cursor cap f s u kept index lo hi =
      paidRun meter cursor .range 2 cap f (install .range f s q) kept
        [dest index (oldState i) (itemState i)] after.bytes after.owners := by
  obtain ⟨ptr,live,loan,ready⟩ := NativeEarlyClass14.prepared loop made
  rw [← old] at loan
  rw [run,ready]
  exact charge_eq i loan meter cursor index kept

theorem range_read {layout : NativeRangeOwner14.StoragePair}
    (made : NativeRangeOwner14.run u layout (p :: kept) lo hi = some (.returned after q))
    (i : Initial .range cap f (install .range f s q) after.bytes after.owners)
    (item : i.item = q) (reg : registered after.owners q =
      some ⟨u.owners.nextId+1,0,layout.dest.data,1,true⟩) :
    itemState i = operand lo hi := by
  have words := (NativeClassEntry14.initial_reads (i := i)).2
  rw [item] at words
  have value := (NativeRangeOwner14.returned_value made).1
  rw [State.read_words,words,Option.map_some] at value
  have eq : i.rightWords = [endpoints lo hi] := by
    apply NativeClassCost14.words_eq
    rw [Option.some.inj value]
    simp [RustCharsetPrimitives.range,RustCharsetNormalize.normalizeIntervals,
      RustCharsetNormalize.sortIntervals,RustCharsetNormalize.pushMerged,
      MirCharsetConstruct14.intervalValue]
  have ph := NativeClassCost14.item_physical i
  rw [item,NativeClassCost14.physical_eq reg words,eq] at ph
  exact (Option.some.inj ph).symm

theorem keep_read {layout : NativeRangeOwner14.StoragePair} {old : MirPaidClassUnion14.State}
    (made : NativeRangeOwner14.run u layout (p :: kept) lo hi = some (.returned after q))
    (read : physical u.bytes u.owners p = some old)
    (i : Initial .range cap f (install .range f s q) after.bytes after.owners)
    (left : i.old = p) : oldState i = old := by
  have ph := NativeClassCost14.old_physical i
  have frame := NativeHeapGuard14.registered_frame (p := p)
    (NativeRangeOwner14.kept_slot made (by simp))
  have words := (NativeClassEntry14.initial_reads (i := i)).1
  rw [left] at words ph
  have keptRead := NativeRangeOwner14.kept_read made (p := p) (by simp)
  rw [State.read_words,State.read_words,words,Option.map_some] at keptRead
  obtain ⟨xs,r,e⟩ := Option.map_eq_some_iff.mp keptRead.symm
  have eq := NativeClassCost14.words_eq e
  rw [physical,frame,words,← eq] at ph
  rw [physical,r] at read
  exact Option.some.inj (ph.symm.trans read)

end RegexRel.SourceMatch.Trust.NativeRangeCost14
