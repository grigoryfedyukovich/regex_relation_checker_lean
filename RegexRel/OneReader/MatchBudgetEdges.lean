import RegexRel.OneReader.WorkerGraphBudget
import RegexRel.OneReader.ParserAtomNextRemainingConfig
import RegexRel.OneReader.ParserAtomNextReportCall
import RegexRel.OneReader.MatchSizeBuilderEdges

/-! The actual Match caller's post-builder budget edge reads both live
locals, checks the captured budget child, and branches on the real Rust
Option discriminator. An interpreter refusal cannot become Rust None. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set,ne]

/-- Check the actual live caller Config and Duration, then execute the
captured remaining_budget child (full native or five-field projection). -/
def checkedBudgetRaw (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (config elapsed : Val) : Option (Option Val) := do
  guard (ValueEquality.same config (form.packet cfg))
  match form with
  | .report => BudgetedEntry.callback img cfg.ciExit config elapsed
  | .native => RemainingBudget.callback img config elapsed

theorem checkedBudgetRaw_exact {img : Array String} (gate : RemainingBudget.admitted img = true)
    (cfg : NativeConfig) (form : ConfigForm) (ms : Nat) (width : ms < 2^128) :
    checkedBudgetRaw img cfg form (form.packet cfg) (.nat ms) =
      some ((Guarded.remaining cfg ms).map (fun w => form.packet w)) := by
  have same : ValueEquality.same (form.packet cfg) (form.packet cfg) = true := (ValueEquality.same_iff ..).mpr rfl
  simp only [checkedBudgetRaw,same,guard,ite_true,bind,pure,Option.bind_some]
  cases form with
  | report => exact BudgetedEntry.exact gate cfg ms width
  | native =>
    change RemainingBudget.callback img (ParserGroup.fullParserConfig cfg) (.nat ms) =
      some ((Guarded.remaining cfg ms).map ParserGroup.fullParserConfig)
    rw [← remainingConfig_full,RemainingBudget.callback_exact gate cfg ms width]
    cases Guarded.remaining cfg ms <;> simp [remainingConfig_full]

theorem checkedBudgetRaw_badPacket (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (config elapsed : Val) (bad : config ≠ form.packet cfg) :
    checkedBudgetRaw img cfg form config elapsed = none := by
  have denied : ValueEquality.same config (form.packet cfg) = false := by
    cases h : ValueEquality.same config (form.packet cfg)
    · rfl
    · exact False.elim (bad ((ValueEquality.same_iff ..).mp h))
  simp [checkedBudgetRaw,guard,denied]

/-- Refuse malformed reference/call shapes instead of delegating to the
former opaque first-party service. A missing capture is an interpreter
refusal, not an honest returned None from remaining_budget. -/
def installBudget (w : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm) : World :=
  {w with call := fun name args s =>
    if name == "remaining_budget" then
      match args with
      | [.ref 70 [],elapsed] => (checkedBudgetRaw img cfg form (s 70) elapsed).map
          (fun result => (MatchRoute.packRemaining result,s))
      | _ => none
    else w.call name args s}

def budgetAfter (s : Store) (result : Option Val) : Store :=
  s.set 49 (MatchRoute.packRemaining result)

def budgetBranchStore (s : Store) (result : Option Val) : Store :=
  s.set 50 (.nat (if result.isSome then 1 else 0))

/-- bb19 executes the actual child with live config and elapsed local `_39`. -/
theorem budget_edge {w : World} {img : Array String} {cfg : NativeConfig} {s : Store}
    (form : ConfigForm) (ms : Nat) (confRef : s 3 = .ref 70 [])
    (conf : s 70 = form.packet cfg) (elapsed : s 39 = .nat ms)
    (gate : RemainingBudget.admitted img = true) (width : ms < 2^128) :
    advance (installBudget w img cfg form) MatchRoute.coreCode[19] s =
      some (21,budgetAfter s ((Guarded.remaining cfg ms).map (fun worker => form.packet worker))) := by
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,installBudget,confRef,conf,elapsed,checkedBudgetRaw_exact gate cfg form ms width,budgetAfter]

/-- bb21 branches only on the actual returned Rust Option discriminator. -/
theorem budget_branch {w : World} {img : Array String} {cfg : NativeConfig} {s : Store}
    (form : ConfigForm) (answer : Option Val) (returned : s 49 = MatchRoute.packRemaining answer)
    (someTag : w.tagNumber "Some" = 1) (noneTag : w.tagNumber "None" = 0) :
    advance (installBudget w img cfg form) MatchRoute.coreCode[21] s =
      some (if answer.isSome then 22 else 23,budgetBranchStore s answer) := by
  cases answer <;> simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,truth,installBudget,returned,MatchRoute.packRemaining,budgetBranchStore,someTag,noneTag]

/-- bb18 reads the independent build timer `_36`, while retaining the
previous parse elapsed observation `_22`. -/
def buildElapsedFrame (s : Store) : Store := s.set 40 (.ref 36 [])
def buildElapsedAfter (s : Store) (elapsed : Val) : Store := (buildElapsedFrame s).set 39 elapsed

theorem buildElapsed_edge {w : World} {img : Array String} {cfg : NativeConfig} {s : Store}
    (form : ConfigForm) (elapsed : Val)
    (clock : w.call "Instant::elapsed" [.ref 36 []] (buildElapsedFrame s) = some (elapsed,buildElapsedFrame s)) :
    advance (installBudget w img cfg form) MatchRoute.coreCode[18] s =
      some (19,buildElapsedAfter s elapsed) := by
  simp [advance,MatchRoute.coreCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,installBudget,buildElapsedFrame,buildElapsedAfter] at clock ⊢
  rw [clock]
  rfl

theorem buildElapsed_keeps_parseTime (s : Store) (elapsed : Val) : buildElapsedAfter s elapsed 22 = s 22 := by
  simp [buildElapsedAfter,buildElapsedFrame]

theorem budget_keeps_publicConfig (s : Store) (answer : Option Val) : budgetAfter s answer 70 = s 70 := by
  simp [budgetAfter]

theorem budget_keeps_graph (s : Store) (answer : Option Val) : budgetAfter s answer 37 = s 37 := by
  simp [budgetAfter]

end RegexRel.OneReader.MatchSizeBuilderCalls
