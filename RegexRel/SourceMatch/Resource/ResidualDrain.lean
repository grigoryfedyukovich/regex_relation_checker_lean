module

public import RegexRel.SourceMatch.Resource.ResidualLayout

/-! The normal Antimirov flatten path owns both memo tables from the
walk through the sort. The survivor table moves into the consuming
iterator and can coexist with the entire Vec allocation inside collect.
Once collection returns, the survivor backing is released. The model
allows the normal exact-size reservation and a four-slot minimum for
a nonempty Reg vector. This is a contract on the library's allocation
request and consuming iterator, independent of allocation success. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.ResidualDrain

open MatchRelD1MirResidualLayouts (regStride usizeStride tailedStride)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalForm)
open MatchRelD3MemoWalk (TermKey)
open ResidentScratch (Budget grouped)
open ResidualLifetime.DagVisitor (Buffers)
open ResidualLayout (inputBytes tableBytes visitorResident VisitorLayout)
open ResidualBudget (scratchSlots)
open RouteStorage (visitPlan)

def pinnedSchedule (mir : ByteArray) :=
  PublicPin.checkImage mir [BuiltinPin.pin24065]

theorem schedule_bound {files : ProcessPin.Files} {p : MatchRelA1MirDecode.Lookup}
    (pin : ProcessPin.load files = some p) :
    pinnedSchedule files.builtin.publicFiles.nfa.mir = true := by
  obtain ⟨source,utf8,details⟩ := BuiltinPin.library_bound (ProcessPin.builtin_bound pin)
  exact PublicPin.image_iff.mpr ⟨source,utf8,by
    intro b member
    simp only [List.mem_singleton] at member
    subst b
    apply details
    apply List.mem_append.mpr
    exact Or.inr (by simp only [BuiltinPin.pinBodies,List.mem_cons]; tauto)⟩

def collectCapacity (n : Nat) : Nat := if n = 0 then 0 else max 4 n

def floorPadding : Nat := inputBytes 3

theorem capacity_fits (n : Nat) : n ≤ collectCapacity n := by
  unfold collectCapacity
  split
  · next zero => simp [zero]
  · exact le_max_right _ _

theorem capacity_padding (n : Nat) : inputBytes (collectCapacity n) ≤ inputBytes n + floorPadding := by
  have slots : collectCapacity n ≤ n+3 := by
    unfold collectCapacity
    split
    · omega
    · exact max_le (by omega) (Nat.le_add_right _ _)
  simpa only [inputBytes,Nat.mul_add,floorPadding] using Nat.mul_le_mul_left regStride slots

def memoBytes (b : Buffers) :=
  tableBytes usizeStride b.epsilon + tableBytes tailedStride b.tailed

/-- The last collect cut is before destruction of the consuming iterator.
The sort cut keeps the two memo tables and charges only heap backing.
Returning from flatten transfers the vector to its caller. -/
inductive Cut where
  | collecting
  | sorting
  | wrapped
  | dropTailed
  | returning
  deriving DecidableEq, Repr

def liveBytes (b : Buffers) (n capacity : Nat) : Cut → Nat
  | .collecting => visitorResident b + inputBytes capacity
  | .sorting => memoBytes b + inputBytes capacity + ResidualWorkspace.heapBytes n
  | .wrapped => memoBytes b + inputBytes capacity
  | .dropTailed => tableBytes usizeStride b.epsilon + inputBytes capacity
  | .returning => inputBytes capacity

theorem end_resident {s t : MatchRelD3MirDag.State} {a b : Buffers} {n peak : Nat}
    (measured : VisitorLayout s a t b n peak) : visitorResident b ≤ peak := by
  induction measured with
  | nil => exact le_rfl
  | epsilon | tailed | survivor => exact Nat.le_add_right ..
  | thenDo _ _ _ right => exact right.trans (le_max_right _ _)

theorem scratch_heap_le (n : Nat) :
    ResidualWorkspace.heapBytes n ≤ inputBytes (scratchSlots n) := by
  unfold ResidualWorkspace.heapBytes
  split
  · next room =>
    have selected := Nat.not_le_of_gt room.2
    unfold ResidualWorkspace.request at selected
    simp [inputBytes,scratchSlots,Nat.not_le_of_gt room.1,ResidualWorkspace.request,
      RustStableEntryWorkspace.selected,selected]
  · exact Nat.zero_le _

theorem live_bound (b : Buffers) {n capacity peak : Nat}
    (backing : capacity ≤ collectCapacity n) (prior : visitorResident b ≤ peak) (cut : Cut) :
    liveBytes b n capacity cut ≤ peak + ResidualBudget.pairBytes n + floorPadding := by
  have vector := (Nat.mul_le_mul_left regStride backing).trans (capacity_padding n)
  have scratch := scratch_heap_le n
  simp only [inputBytes,ResidualBudget.pairBytes] at vector scratch ⊢
  unfold liveBytes
  unfold memoBytes visitorResident at *
  cases cut <;> dsimp only [inputBytes] <;> omega

/-- The supplied iterator consumes each owner exactly once. At every
intermediate cut the prefix and the pending owners partition the set's
enumeration. A capacity between the count and its normal upper envelope
allows both exact and minimum-capacity collection paths. -/
def prefixOK (entries : List Reg) (capacity k : Nat) :=
  decide (k ≤ entries.length ∧ entries.length ≤ capacity ∧ capacity ≤ collectCapacity entries.length)

theorem prefix_checked {entries : List Reg} {capacity k : Nat} (valid : prefixOK entries capacity k = true) :
    (entries.take k ++ entries.drop k) = entries ∧
    (entries.take k).length = k ∧ (entries.drop k).length = entries.length-k ∧
    (entries.take k).length ≤ capacity := by
  obtain ⟨inRange,needed,_⟩ := of_decide_eq_true valid
  obtain ⟨owners,written,pending⟩ := ResidualBudget.drain_at entries k inRange
  exact ⟨owners,written,pending,by rw [written]; exact inRange.trans needed⟩

noncomputable def fixed (l : ResidualBudget.Rates) (hash : TermKey → UInt64)
    (key : NormalForm) (c : Scalar) (t : Residual.Tables NormalForm TermKey Plan)
    (output : RustOwnedEagerFallback.State Reg) : Nat :=
  ResidualBudget.resolverDemand l hash key c t +
    l.word * RouteStorage.owned (visitPlan (grouped hash c key t.memo)) +
    output.numeric.arrays.1.length * l.runDescriptor +
    output.numeric.arrays.2.length * l.depthDescriptor + l.fixed

def Fits (l : ResidualBudget.Rates) (b : Budget) (hash : TermKey → UInt64)
    (key : NormalForm) (c : Scalar) (t : Residual.Tables NormalForm TermKey Plan)
    (entries : List Reg) {before : Nat}
    (complete : ResidualBudget.Completion l b hash key c t entries before) (heap : Nat) : Prop :=
  ∃ buffers n peak, VisitorLayout MatchRelD3MirDag.empty ResidualLifetime.DagVisitor.zero
    (visitPlan (grouped hash c key t.memo)) buffers n peak ∧
    fixed l hash key c t complete.output + peak ≤ heap ∧
    ∀ capacity, entries.length ≤ capacity → capacity ≤ collectCapacity entries.length →
      (∀ cut, fixed l hash key c t complete.output + liveBytes buffers entries.length capacity cut ≤ heap) ∧
      inputBytes capacity < 2^63 ∧
      (∀ k ≤ entries.length, prefixOK entries capacity k = true) ∧
      (∀ k < entries.length, ∃ owner,
        entries.drop k = owner :: entries.drop (k+1) ∧ entries.take (k+1) = entries.take k ++ [owner])

theorem completion {l : ResidualBudget.Rates} {b : Budget} {hash : TermKey → UInt64}
    {key : NormalForm} {c : Scalar} {t : Residual.Tables NormalForm TermKey Plan}
    {entries : List Reg} {before heap : Nat}
    (complete : ResidualBudget.Completion l b hash key c t entries before)
    (room : before + floorPadding ≤ heap) (signed : heap < 2^63) :
    Fits l b hash key c t entries complete heap := by
  obtain ⟨last,n,peak,walk,attempted,bound,_⟩ := complete.allocation
  have empty : RouteStorage.count MatchRelD3MirDag.empty = 0 := by
    simp [RouteStorage.count,MatchRelD3MirDag.empty]
  obtain ⟨replayed,trace,smaller,_,_⟩ := ResidualLayout.visitor_replay walk ⟨.empty,.empty,.empty⟩
    (by simpa only [empty,Nat.zero_add] using attempted)
  have exactBound : fixed l hash key c t complete.output + peak +
      ResidualBudget.pairBytes entries.length ≤ before := by
    unfold fixed ResidualBudget.finishDemand at *
    rw [complete.proven.frame.1,complete.proven.frame.2.1] at bound
    simp only [ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList,
      List.length_map,List.length_replicate] at bound
    unfold ResidualBudget.pairBytes
    omega
  refine ⟨last,n,replayed,trace,by omega,?_⟩
  intro capacity used backed
  have live (cut : Cut) :=
    live_bound last backed ((end_resident trace).trans smaller) cut
  refine ⟨fun cut => by have := live cut; omega, ?_,?_,?_⟩
  · have width := live .returning
    simp only [liveBytes] at width
    omega
  · intro k during
    exact decide_eq_true ⟨during,used,backed⟩
  · exact fun _ within => ResidualBudget.drain_next entries _ within

end RegexRel.SourceMatch.Resource.ResidualDrain
