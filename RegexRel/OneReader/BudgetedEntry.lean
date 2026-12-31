import RegexRel.OneReader.RemainingBudget
import RegexRel.OneReader.BaseReport

/-! The report path keeps the five public Settings fields. This adapter
supplies the native CI field to Config clone and projects the returned worker
configuration back to the report path's representation. -/
namespace RegexRel.OneReader.BudgetedEntry

open MatchRelG3RawNfa (NativeConfig)
open SourceMatch

local notation "u128Limit" => (340282366920938463463374607431768211456 : Nat)

private def supplyCi (ci : Int32) : Val → Option Val
  | .node "Config" [a,cap,deadline,repeatLimit,dot] =>
    some (.node "Config" [a,cap,deadline,repeatLimit,dot,.int ci.toInt])
  | _ => none

private def forgetCi : Val → Option Val
  | .node "Config" [a,cap,deadline,repeatLimit,dot,.int _] =>
    some (.node "Config" [a,cap,deadline,repeatLimit,dot])
  | _ => none

private theorem supplyCi_exact (cfg : NativeConfig) :
    supplyCi cfg.ciExit (BaseReport.configValue cfg.settings) = some (RemainingBudget.configValue cfg) := by
  cases h : cfg.alphabet <;> simp [supplyCi, BaseReport.configValue, BaseReport.alphabetValue,
    NativeConfig.settings, NativeConfig.policy, NativeConfig.values, RegexConfig.sourceProfile,
    MatchJSON.settings, RemainingBudget.configValue, h]

private theorem forgetCi_exact (cfg : NativeConfig) :
    forgetCi (RemainingBudget.configValue cfg) = some (BaseReport.configValue cfg.settings) := by
  cases h : cfg.alphabet <;> simp [forgetCi, BaseReport.configValue, BaseReport.alphabetValue,
    NativeConfig.settings, NativeConfig.policy, NativeConfig.values, RegexConfig.sourceProfile,
    MatchJSON.settings, RemainingBudget.configValue, h]

def callback (image : Array String) (ci : Int32) (cfg elapsed : Val) : Option (Option Val) := do
  let native ← supplyCi ci cfg
  let answer ← RemainingBudget.callback image native elapsed
  match answer with
  | none => return none
  | some worker => return some (← forgetCi worker)

theorem exact {image : Array String} (ok : RemainingBudget.admitted image = true)
    (cfg : NativeConfig) (ms : Nat) (valid : ms < u128Limit) :
    callback image cfg.ciExit (BaseReport.configValue cfg.settings) (.nat ms) =
      some ((Guarded.remaining cfg ms).map (fun worker => BaseReport.configValue worker.settings)) := by
  simp only [callback, supplyCi_exact]
  change ((RemainingBudget.callback image (RemainingBudget.configValue cfg) (.nat ms)).bind
    fun answer => match answer with
      | none => some none
      | some worker => (forgetCi worker).bind (fun v => some (some v))) = _
  rw [RemainingBudget.callback_exact ok cfg ms valid]
  cases Guarded.remaining cfg ms <;> simp [forgetCi_exact]

def withBudget (image : Array String) (ci : Int32) (calls : MatchRoute.Calls) : MatchRoute.Calls :=
  {calls with remaining := fun cfg elapsed => (callback image ci cfg elapsed).join}

def install (image : Array String) (ci : Int32) (calls : MatchRoute.Calls) : Option MatchRoute.Calls :=
  if RemainingBudget.admitted image then some (withBudget image ci calls) else none

/-- Supplies the `remaining` premise at the existing report entry's Settings interface. -/
theorem remaining_exact {image : Array String} (ok : RemainingBudget.admitted image = true)
    (calls : MatchRoute.Calls) (cfg : NativeConfig) (ms : Nat) (valid : ms < u128Limit)
    (clock : calls.buildTime = .nat ms) :
    let linked := withBudget image cfg.ciExit calls
    linked.remaining (BaseReport.configValue cfg.settings) linked.buildTime =
      (Guarded.remaining cfg ms).map (fun worker => BaseReport.configValue worker.settings) := by
  simp [withBudget, clock, exact ok cfg ms valid]

theorem installed {image : Array String} (ok : RemainingBudget.admitted image = true)
    (calls : MatchRoute.Calls) (cfg : NativeConfig) :
    install image cfg.ciExit calls = some (withBudget image cfg.ciExit calls) := by
  simp [install, ok]

end RegexRel.OneReader.BudgetedEntry
