module

public import RegexRel.SourceMatch.Trust.NativeCoexistUnionCore14
public import RegexRel.SourceMatch.Trust.NativeClassRequests14

/-! The unit-member operand is stored before the union can be refused. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeCoexistUnion14

open NativeCoexist14 (Keeps Lower)
open NativeSuffix14 (header data nextIndex)

theorem lift_output {x : Option α} {a : α}
    (ran : (MirPaid14.lift x).output = .ok (some a)) : x = some a :=
  Except.ok.inj ran

theorem charged {fails stack op k} {a : α}
    (ran : (Journal.issue fails stack op k).output = .ok (some a)) :
    (k ()).output = .ok (some a) := by
  unfold Journal.issue at ran
  split at ran
  · contradiction
  · exact ran

theorem paid {limit meter cursor k endpoints cap f s survivors pool bytes m out}
    (lower : Lower limit m) (poolAbove : ∀ c ∈ pool, Above limit c)
    (ran : (NativeClassCost14.paidRun meter cursor k endpoints cap f s survivors pool bytes m).output =
      .ok (some out)) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeClassCost14.paidRun at ran
  split at ran
  · cases ran
  · dsimp only at ran
    split at ran
    · cases ran
    · exact checked lower
        (fun c mem => poolAbove c (List.mem_filter.mp mem).1) (lift_output (charged ran))

theorem prepared_item {limit frontier tok words bytes m p kept q out after}
    (lower : Lower limit m) (enclosed : limit ≤ frontier)
    (ran : NativeClassRequests14.prepare frontier tok words bytes m p kept = some (q,out,after)) :
    Keeps limit bytes out ∧ Lower limit after := by
  exact NativeCoexistFrames14.suffix_publish lower enclosed (NativeSuffix14.nextIndex_above frontier) ran

theorem item {limit frontier meter cursor cap f s tok words bytes m p kept out}
    (lower : Lower limit m) (enclosed : limit ≤ frontier)
    (ran : (NativeClassRequests14.run meter cursor cap f s frontier tok words bytes m p kept).output =
      .ok (some out)) :
    Keeps limit bytes out.bytes ∧ Lower limit out.memory := by
  unfold NativeClassRequests14.run at ran
  split at ran
  · cases ran
  · rename_i q mid after prepared
    obtain ⟨before,placed⟩ := prepared_item lower enclosed prepared
    dsimp only at ran
    split at ran
    · cases ran
    · have above (items : List MirNormalization14.WordInterval) :
        limit ≤ NativeClassRequests14.itemMark frontier tok items := by
        have i := enclosed.trans (NativeSuffix14.nextIndex_above frontier)
        unfold NativeClassRequests14.itemMark NativeSuffix14.endAddress data
        omega
      obtain ⟨frame,post⟩ := paid placed (fun c mem => by
        cases List.mem_singleton.mp mem
        exact candidate (above _)) ran
      exact ⟨before.trans frame,post⟩

end RegexRel.SourceMatch.Trust.NativeCoexistUnion14
