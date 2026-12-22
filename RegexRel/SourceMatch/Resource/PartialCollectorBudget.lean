module

public import RegexRel.SourceMatch.Resource.PartialMissBudget

/-! The exact minimum-capacity overlap for the normal consuming collector.
The survivor table remains charged until the consuming iterator is dropped. -/

@[expose] public section
namespace RegexRel.SourceMatch.Resource.PartialCollectorBudget

open MatchRelD1MirResidualLayouts (regStride)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalForm)
open MatchRelD3MemoWalk (TermKey)
open ResidentScratch (Budget grouped)
open ResidualLifetime.DagVisitor (Buffers)
open ResidualLayout (inputBytes visitorResident)
open ResidualBudget (scratchSlots)
open ResidualDrain (collectCapacity scratch_heap_le liveBytes memoBytes prefixOK Cut fixed)

private theorem live_bound (b : Buffers) {n capacity peak : Nat}
    (backing : capacity ≤ collectCapacity n) (prior : visitorResident b ≤ peak) (cut : Cut) :
    liveBytes b n capacity cut ≤ peak + ResidualBudget.pairBytes n + PartialMissBudget.padding n := by
  have exactPad : inputBytes (collectCapacity n) = inputBytes n + PartialMissBudget.padding n := by
    rw [PartialMissBudget.padding, ← show inputBytes (n + (collectCapacity n - n)) =
      inputBytes n + inputBytes (collectCapacity n - n) by simp only [inputBytes,Nat.mul_add]]
    congr 1
    have fit := ResidualDrain.capacity_fits n
    omega
  have vector := (Nat.mul_le_mul_left regStride backing).trans_eq exactPad
  have scratch := scratch_heap_le n
  simp only [inputBytes,ResidualBudget.pairBytes] at vector scratch ⊢
  unfold liveBytes
  unfold memoBytes visitorResident at *
  cases cut <;> dsimp only [inputBytes] <;> omega

theorem completion {l : ResidualBudget.Rates} {b : Budget} {hash : TermKey → UInt64}
    {key : NormalForm} {c : Scalar} {t : Residual.Tables NormalForm TermKey Plan}
    {entries : List Reg} {before heap : Nat}
    (complete : ResidualBudget.Completion l b hash key c t entries before)
    (room : before + PartialMissBudget.padding entries.length ≤ heap) (signed : heap < 2^63) :
    ResidualDrain.Fits l b hash key c t entries complete heap := by
  obtain ⟨last,n,peak,walk,attempted,bound,_⟩ := complete.allocation
  have empty : RouteStorage.count MatchRelD3MirDag.empty = 0 := by
    simp [RouteStorage.count,MatchRelD3MirDag.empty]
  obtain ⟨replayed,trace,smaller,_,_⟩ := ResidualLayout.visitor_replay walk ⟨.empty,.empty,.empty⟩
    (by simpa only [empty,Nat.zero_add] using attempted)
  have exactBound : fixed l hash key c t complete.output + peak +
      ResidualBudget.pairBytes entries.length ≤ before := by
    unfold ResidualDrain.fixed ResidualBudget.finishDemand at *
    rw [complete.proven.frame.1,complete.proven.frame.2.1] at bound
    simp only [ResidualBudget.inputBuffer,RustOwnedStorage.Buffer.ofList,
      List.length_map,List.length_replicate] at bound
    unfold ResidualBudget.pairBytes
    omega
  refine ⟨last,n,replayed,trace,by omega,?_⟩
  intro capacity used backed
  have live (cut : Cut) :=
    live_bound last backed ((ResidualDrain.end_resident trace).trans smaller) cut
  refine ⟨fun cut => by have := live cut; omega, ?_,?_,?_⟩
  · have width := live .returning
    simp only [liveBytes] at width
    omega
  · intro k during
    exact decide_eq_true ⟨during,used,backed⟩
  · exact fun _ within => ResidualBudget.drain_next entries _ within


end RegexRel.SourceMatch.Resource.PartialCollectorBudget
