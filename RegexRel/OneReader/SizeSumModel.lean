import RegexRel.OneReader.SizeSumProof

namespace RegexRel.OneReader.SizeRec
open SourceMatch.Size
open RustAstAdapter (Expr)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- The compensated cap condition is the actual caller-domain invariant:
on an empty slice sum_states itself returns the initial total without a
check, whereas the old independent model checks it. -/
theorem sumSpec_model (cost : ChildCost) (encodeChild : Expr → Val)
    (cap depth total : Nat) (room : total ≤ cap) (parts : List Expr)
    (children : ∀ e ∈ parts, cost (encodeChild e) = countStates cap (depth+1) e) :
    sumSpec cost cap total (parts.map encodeChild) =
      sumStates cap (depth+1) total parts := by
  induction parts generalizing total with
  | nil =>
    simp [sumSpec,sumStates,finish,room]
  | cons e es ih =>
    have child := children e (by simp)
    have tails : ∀ x ∈ es, cost (encodeChild x) = countStates cap (depth+1) x := by
      intro x hx
      exact children x (by simp [hx])
    cases h : countStates cap (depth+1) e with
    | error err =>
      simp [sumSpec,sumStates,child,h,Except.bind,bind]
    | ok n =>
      by_cases fits : total+n ≤ cap
      · simp [sumSpec,sumStates,child,h,finish,fits,Except.bind,bind]
        exact ih (total+n) fits tails
      · simp [sumSpec,sumStates,child,h,finish,fits,Except.bind,bind]

/-- Model composition for the complete sum body, conditional only on the
separate compiled count_states child bridge. The caller's initial total
condition is exposed, not silently assumed by the runtime specification. -/
theorem sum_linked {img : Array String} (checked : sumCheck img = true)
    (call : Dispatch) (cost : ChildCost) (encodeChild : Expr → Val)
    (parts : List Expr) (own cap depth : Nat) (room : own ≤ cap)
    (capFit : cap < word) (depthFit : depth+1 < word)
    (calls : SumCalls call cost (parts.map encodeChild) cap depth)
    (children : ∀ e ∈ parts, cost (encodeChild e) = countStates cap (depth+1) e) :
    ∃ fuel, ∀ k, runSum img (fuel+k) call (parts.map encodeChild) own cap depth =
      some (outcome (sumStates cap (depth+1) own parts)) := by
  obtain ⟨n,h⟩ := sum_exact checked call cost (parts.map encodeChild) own cap depth capFit depthFit calls
  refine ⟨n,fun k => ?_⟩
  rw [h k,sumSpec_model cost encodeChild cap depth own room parts children]

end RegexRel.OneReader.SizeRec
