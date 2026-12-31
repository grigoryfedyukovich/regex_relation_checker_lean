import RegexRel.OneReader.ValueCallOverlay
import RegexRel.OneReader.MatchBudgetEdges
import Batteries.Tactic.OpenPrivate

/-! The budget gate and the five-field public adapter both select the
actual nine-block remaining_budget body. Config cloning and arithmetic
use the same checked world as the existing service. -/
namespace RegexRel.OneReader.MatchSizeBuilderCalls
open ValueMemory (Frame CallRegistry RegistryFit Memory)
open ParserOuter
open MatchRelG3RawNfa (NativeConfig)
open private RemainingBudget.world RemainingBudget.entered RemainingBudget.unpack from RegexRel.OneReader.RemainingBudget
open private BudgetedEntry.supplyCi BudgetedEntry.forgetCi from RegexRel.OneReader.BudgetedEntry
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

def budgetFrameWorld : Array String → World := RemainingBudget.world

def budgetNativePacket (cfg : NativeConfig) (form : ConfigForm) (value : Val) : Option Val :=
  match form with
  | .native => some value
  | .report => BudgetedEntry.supplyCi cfg.ciExit value

def budgetFrameResult (form : ConfigForm) (value : Val) : Option (Option Val) := do
  let answer ← RemainingBudget.unpack value
  match form,answer with
  | .native,_ => some answer
  | .report,none => some none
  | .report,some worker => return some (← BudgetedEntry.forgetCi worker)

theorem checkedBudgetRaw_frame (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (config elapsed : Val) :
    checkedBudgetRaw img cfg form config elapsed = (do
      guard (ValueEquality.same config (form.packet cfg))
      let native ← budgetNativePacket cfg form config
      guard (RemainingBudget.admitted img)
      let code ← compileTyped RemainingBudget.localType RemainingBudget.capture.text
      let final ← run (budgetFrameWorld img) code code.length 0
        (RemainingBudget.entered (fun _ => .released) native elapsed)
      budgetFrameResult form (final 0)) := by
  cases form <;> simp [checkedBudgetRaw,budgetNativePacket,BudgetedEntry.callback,RemainingBudget.callback,
    RemainingBudget.invoke,ReportHelpers.observe,budgetFrameWorld,budgetFrameResult,
    Bind.bind,guard,pure,failure,Option.bind_assoc,Option.bind_map,Function.comp_def]
  all_goals split <;> simp_all [Option.bind_assoc,Option.bind_map,Function.comp_def]
  all_goals try (congr 1; funext _)
  all_goals split <;> simp_all [Option.bind_assoc,Option.bind_map,Function.comp_def]
  all_goals try simp only [Option.bind_assoc]
  all_goals congr 1
  all_goals funext _
  all_goals congr 1
  all_goals funext _
  all_goals congr 1
  all_goals funext answer
  all_goals cases answer <;> rfl

def selectBudgetFrame (img : Array String) (cfg : NativeConfig) (form : ConfigForm) (callee : Nat)
    (name : String) (args : List Val) (s : Store) : Option Frame :=
  match name,args with
  | "remaining_budget",[.ref 70 [],elapsed] => do
    guard (ValueEquality.same (s 70) (form.packet cfg))
    let native ← budgetNativePacket cfg form (s 70)
    guard (RemainingBudget.admitted img)
    let code ← compileTyped RemainingBudget.localType RemainingBudget.capture.text
    let start := RemainingBudget.entered (fun _ => .released) native elapsed
    return ⟨callee,code,code.length,0,start,fun out =>
      (budgetFrameResult form (out 0)).map (fun answer => (MatchRoute.packRemaining answer,s))⟩
  | _,_ => none

theorem selectBudgetFrame_call (base : World) (world : Nat → World) (img : Array String)
    (cfg : NativeConfig) (form : ConfigForm) (callee : Nat) (same : world callee = budgetFrameWorld img)
    (name : String) (args : List Val) (s : Store) (f : Frame)
    (selected : selectBudgetFrame img cfg form callee name args s = some f) :
    (name == "remaining_budget") = true ∧ (installBudget base img cfg form).call name args s = f.invoke world := by
  unfold selectBudgetFrame at selected
  split at selected
  next elapsed =>
    by_cases packet : ValueEquality.same (s 70) (form.packet cfg) = true
    · simp only [packet,guard,ite_true,Bind.bind,Option.bind_some] at selected
      cases h : budgetNativePacket cfg form (s 70) with
      | none => simp [h] at selected
      | some native =>
        by_cases gate : RemainingBudget.admitted img = true
        · simp only [h,gate,guard,ite_true,Option.bind_some] at selected
          cases code : compileTyped RemainingBudget.localType RemainingBudget.capture.text with
          | none => simp [code] at selected
          | some g =>
            simp [code] at selected
            subst f
            refine ⟨rfl,?_⟩
            simp [installBudget,checkedBudgetRaw_frame,packet,guard,h,gate,code,Frame.invoke,same,Bind.bind]

        · simp [h,gate,guard] at selected
    · simp [packet,guard] at selected
  next _ _ _ => contradiction

theorem budgetFrame_fallback (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (name : String) (args : List Val) (s : Store) (outside : (name == "remaining_budget") = false) :
    (installBudget base img cfg form).call name args s = base.call name args s := by
  simp [installBudget,show name ≠ "remaining_budget" by simpa using outside]

variable {State Ref : Type}
def budgetRegistry (r : CallRegistry State) (baseId callee : Nat) (img : Array String)
    (cfg : NativeConfig) (form : ConfigForm) : CallRegistry State :=
  r.overlay baseId (installBudget (r.world baseId) img cfg form)
    (· == "remaining_budget") (selectBudgetFrame img cfg form callee)

theorem budgetRegistry_fit {m : Memory State Ref} {r : CallRegistry State}
    (fit : RegistryFit m r) (baseId callee : Nat) (img : Array String)
    (cfg : NativeConfig) (form : ConfigForm) (same : r.world callee = budgetFrameWorld img) :
    RegistryFit m (budgetRegistry r baseId callee img cfg form) :=
  fit.overlay _ _ _ _ (fun name args s f _ sel =>
    (selectBudgetFrame_call (r.world baseId) r.world img cfg form callee same name args s f sel).2)
    (budgetFrame_fallback (r.world baseId) img cfg form)

end RegexRel.OneReader.MatchSizeBuilderCalls
