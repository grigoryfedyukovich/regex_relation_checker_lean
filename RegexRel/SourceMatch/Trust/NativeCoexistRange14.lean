module

public import RegexRel.SourceMatch.Trust.NativeCoexistUnion14
public import RegexRel.SourceMatch.Trust.NativeCoexistSort14
public import RegexRel.SourceMatch.Trust.NativeClassRange14
public import RegexRel.SourceMatch.Trust.NativeClassOutcome14

/-! A range member prepares its private endpoint and interval owners in
the vector suffix. Both the denied union gate and the completed cleanup
retain the receiver prefix. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistRange14

open NativeCoexist14 (Keeps Lower)
open NativeCoexistFrames14 (lower_allocated lower_borrowed lower_freed clear_keeps)
open NativeCoexistUnion14 (lift_output charged)
open NativeNormalize14 (registered view)
open NativeDomainOwners14 (State Storage)
open NativeSuffix14 (header data nextIndex endAddress)
open NativeClassEndpoints14 (markAfter)

theorem mark_forward (mark : Nat) (capacity : Nat) :
    mark ≤ endAddress (nextIndex mark) capacity := by
  have above := NativeSuffix14.nextIndex_above mark
  unfold endAddress data
  omega

theorem endpoints {limit frontier f locals lo hi a b bytes m p kept out}
    (lower : Lower limit m) (enclosed : limit ≤ frontier)
    (ran : NativeClassEndpoints14.prepare frontier f locals lo hi a b bytes m p kept = some out) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeClassEndpoints14.prepare at ran
  obtain ⟨⟨_,mid,one⟩,preparedLeft,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_,_⟩,preparedRight,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  obtain ⟨left,placed⟩ := NativeCoexistUnion14.prepared_item lower enclosed preparedLeft
  obtain ⟨right,after⟩ := NativeCoexistUnion14.prepared_item placed
    (enclosed.trans (mark_forward frontier 1)) preparedRight
  exact ⟨left.trans right,after⟩

theorem prepared {limit cap f s} {u : State} {kept index lo hi next after}
    (lower : Lower limit u.owners) (starts : limit ≤ header index)
    (ran : NativeEarlyClass14.prepare cap f s u kept (NativeRangeSuffix14.layout index) lo hi =
      some (next,after)) :
    Keeps limit u.bytes after.bytes ∧ Lower limit after.owners := by
  unfold NativeEarlyClass14.prepare at ran
  obtain ⟨v,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases v with
  | shared => contradiction
  | owned p =>
    obtain ⟨⟨ptr,live⟩,borrowed,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨out,intervalRun,ran⟩ := Option.bind_eq_some_iff.mp ran
    cases out with
    | panicked => contradiction
    | returned state q =>
      obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp ran
      cases same
      exact interval (s := ⟨u.bytes,live⟩) (lower_borrowed lower borrowed) starts intervalRun

private theorem range_charge {limit meter cursor cap f s kept index} {u : State} {out}
    (lower : Lower limit u.owners) (starts : limit ≤ header index)
    (ran : (NativeRangeCost14.charge meter cursor cap f s kept index u).output = .ok (some out)) :
    Keeps limit u.bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeRangeCost14.charge at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · cases ran
    · have mark : limit ≤ NativeRangeSuffix14.mark index := by
        rw [NativeRangeSuffix14.mark_eq]
        omega
      exact NativeCoexistUnion14.invoked lower (fun c mem => by
        have member := (List.mem_filter.mp mem).1
        cases List.mem_singleton.mp member
        exact NativeCoexistUnion14.candidate mark) (lift_output (charged ran))

private theorem range_cost {limit meter cursor cap f s kept index} {u : State} {lo hi out}
    (lower : Lower limit u.owners) (starts : limit ≤ header index)
    (ran : (NativeRangeCost14.run meter cursor cap f s u kept index lo hi).output = .ok (some out)) :
    Keeps limit u.bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeRangeCost14.run at ran
  split at ran
  · cases ran
  · rename_i next after made
    obtain ⟨before,placed⟩ := prepared lower starts made
    obtain ⟨frame,post⟩ := range_charge placed starts ran
    exact ⟨before.trans frame,post⟩

private theorem drop {limit cap f localId next} {out : NativeClassUpdate14.Result} {locals after remaining}
    (lower : Lower limit out.memory)
    (ran : NativeClassCleanup14.drop cap f localId next out locals = some (after,remaining)) :
    Keeps limit out.bytes after.bytes ∧ Lower limit after.memory := by
  unfold NativeClassCleanup14.drop at ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,reg,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,freed,same⟩ := Option.bind_eq_some_iff.mp ran
  cases same
  exact ⟨clear_keeps lower reg,lower_freed lower freed⟩

private theorem cleanup {limit cap f} {out : NativeClassUpdate14.Result} {locals after remaining}
    (lower : Lower limit out.memory)
    (ran : NativeClassCleanup14.range cap f out locals = some (after,remaining)) :
    Keeps limit out.bytes after.bytes ∧ Lower limit after.memory := by
  unfold NativeClassCleanup14.range at ran
  split at ran
  · obtain ⟨⟨_,_⟩,one,two⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨first,mid⟩ := drop lower one
    obtain ⟨last,post⟩ := drop mid two
    exact ⟨first.trans last,post⟩
  · contradiction

theorem endpoint_forward (frontier : Nat) :
    frontier ≤ markAfter (markAfter frontier) :=
  (mark_forward frontier 1).trans (mark_forward (markAfter frontier) 1)

theorem index_forward (frontier : Nat) :
    frontier ≤ header (NativeRangeFinish14.index frontier) :=
  (endpoint_forward frontier).trans (NativeSuffix14.nextIndex_above _)

theorem range {limit frontier meter cursor cap f s locals lo hi a b} {u : State} {p kept out remaining}
    (lower : Lower limit u.owners) (enclosed : limit ≤ frontier)
    (ran : (NativeClassRange14.run meter cursor cap f s locals frontier lo hi a b u p kept).output =
      .ok (some (out,remaining))) :
    Keeps limit u.bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeClassRange14.run at ran
  split at ran
  · cases ran
  · rename_i installed placed
    split at ran
    · cases ran
    · obtain ⟨before,placedOwners⟩ := endpoints lower enclosed placed
      have bound := enclosed.trans (index_forward frontier)
      unfold NativeRangeFinish14.paid at ran
      obtain ⟨_,chargedRun,cancelled⟩ := NativeClassOutcome14.normal ran
      obtain ⟨after,paidOwners⟩ := range_cost placedOwners bound chargedRun
      obtain ⟨cleaned,post⟩ := cleanup paidOwners (lift_output cancelled)
      exact ⟨(before.trans after).trans cleaned,post⟩

end RegexRel.SourceMatch.Trust.NativeCoexistRange14
