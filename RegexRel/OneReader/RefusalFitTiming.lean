import RegexRel.OneReader.RefusalFitStore
import RegexRel.OneReader.Refresh
import RegexRel.OneReader.ReportHelpers
import Batteries.Tactic.OpenPrivate

/-! The actual timing methods run on borrowed timings in the synchronous
caller stack. The refresh updates only the borrowed owner and its locals. -/
namespace RegexRel.OneReader.RefusalFit

open private Refresh.phase Refresh.copyPhase Refresh.copyPartial Refresh.checkedAdd
  Refresh.check Refresh.readLocal Refresh.wordAddSafe from RegexRel.OneReader.Refresh
open private ReportHelpers.callee ReportHelpers.slot ReportHelpers.arg from RegexRel.OneReader.ReportHelpers
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def timingOutput (s : Store) (root a b c d e f : Nat) : Store :=
  let t := ((s.set 6 (.nat a)).set 7 (.nat b)).set 8 (.node "" [.nat (a+b),.bool false])
  let u := ((t.set 5 (.nat (a+b))).set 9 (.nat c)).set 10 (.node "" [.nat (a+b+c),.bool false])
  let x := ((u.set 4 (.nat (a+b+c))).set 11 (.nat d)).set 12 (.node "" [.nat (a+b+c+d),.bool false])
  let y := ((x.set 3 (.nat (a+b+c+d))).set 13 (.nat e)).set 14 (.node "" [.nat (a+b+c+d+e),.bool false])
  let z := ((y.set 2 (.nat (a+b+c+d+e))).set 15 (.nat f)).set 16 (.node "" [.nat (a+b+c+d+e+f),.bool false])
  z.set root (Refresh.timings a b c d e f (.nat (a+b+c+d+e+f)))

theorem refresh_body {w : World} {s : Store} {root bound : Nat} {prior : Val}
    (a b c d e f fuel : Nat) (privateCells : 16 < bound) (argument : s 1 = .ref root [])
    (live : s root = Refresh.timings a b c d e f prior) (outside : bound ≤ root)
    (fit : a+b+c+d+e+f < 2^128) :
    ∃ t, run w Refresh.code (fuel+6) 0 s = some t ∧ t 0 = s 0 ∧
      privateUpdate bound (s.set root (Refresh.timings a b c d e f (.nat (a+b+c+d+e+f)))) t := by
  have used (i : Nat) (below : i ≤ 16) : root ≠ i := by omega
  rw [Refresh.limit_eq] at fit
  have ab : a+b < 340282366920938463463374607431768211456 := by omega
  have abc : a+b+c < 340282366920938463463374607431768211456 := by omega
  have abcd : a+b+c+d < 340282366920938463463374607431768211456 := by omega
  have abcde : a+b+c+d+e < 340282366920938463463374607431768211456 := by omega
  have exactRun : run w Refresh.code (fuel+6) 0 s = some (timingOutput s root a b c d e f) := by
    iterate 5
      refusalStep [Refresh.code,Refresh.phase,Refresh.copyPhase,Refresh.copyPartial,Refresh.checkedAdd,Refresh.check,Refresh.readLocal,
        argument,used,live,Refresh.timings,Refresh.wordAddSafe,ab,abc,abcd,abcde,fit]
    refusalRet [Refresh.code,Refresh.phase,timingOutput,argument,used,live,Refresh.timings]
  refine ⟨_,exactRun,?_,?_⟩
  · simp [timingOutput,Store.set,show 0 ≠ root by omega]
  · intro i hi
    have clear (k : Nat) (kt : k ≤ 16) : i ≠ k := by omega
    simp [timingOutput,Store.set,clear]

theorem default_timing_body {w : World} (s : Store) (fuel : Nat) {bound : Nat}
    (wide : 7 < bound)
    (e3 : ∀ t, w.call "<u128 as Default>::default" [] t = some (.nat 0,t)) :
    ∃ out, run w ReportHelpers.defaultBody.code (fuel+8) 0 s = some out ∧
      out 0 = Refresh.timings 0 0 0 0 0 0 (.nat 0) ∧ privateUpdate bound s out := by
  let t := (((((((s.set 1 (.nat 0)).set 2 (.nat 0)).set 3 (.nat 0)).set 4 (.nat 0)).set 5
    (.nat 0)).set 6 (.nat 0)).set 7 (.nat 0)).set 0 (Refresh.timings 0 0 0 0 0 0 (.nat 0))
  refine ⟨t,?_,rfl,?_⟩
  · iterate 7
      refusalStep [ReportHelpers.defaultBody,ReportHelpers.callee,ReportHelpers.slot,ReportHelpers.arg,e3]
    refusalRet [ReportHelpers.defaultBody,ReportHelpers.callee,ReportHelpers.slot,ReportHelpers.arg,t,Refresh.timings]
  · intro i hi
    have clear (k : Nat) (small : k ≤ 7) : i ≠ k := by omega
    simp [t,Store.set,clear]

end RegexRel.OneReader.RefusalFit
