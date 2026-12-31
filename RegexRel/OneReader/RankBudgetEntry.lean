import RegexRel.OneReader.RankBudget
import RegexRel.OneReader.ValueBudgetFrame
import Batteries.Tactic.OpenPrivate

/-! The caller owns the actual Config at 70 (Match) or 994 (relation).
Both forms execute the same captured budget body and its own clone tree. -/
namespace RegexRel.OneReader.ClosedRegistry.Budget
open MatchSizeBuilderCalls ParserOuter ValueMemory
open MatchRelG3RawNfa (NativeConfig)
open private RemainingBudget.entered RemainingBudget.admitted_parts from RegexRel.OneReader.RemainingBudget
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def name := "remaining_budget"

def frame (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (config elapsed : Val) (s : Store) : Option Frame := do
  guard (gate img)
  guard (ValueEquality.same config (form.packet cfg))
  let native ← budgetNativePacket cfg form config
  return ⟨2,RemainingBudget.code,RemainingBudget.code.length,0,
    RemainingBudget.entered (fun _ => .released) native elapsed,
    fun t => (budgetFrameResult form (t 0)).map (fun result => (MatchRoute.packRemaining result,s))⟩

def select (img : Array String) (cfg : NativeConfig) (form : ConfigForm) (relation : Bool)
    (vs : List Val) (s : Store) : Option Frame :=
  if relation then
    match vs with
    | [.ref 994 [],elapsed] => frame img cfg form (s 994) elapsed s
    | _ => none
  else
    match vs with
    | [.ref 70 [],elapsed] => frame img cfg form (s 70) elapsed s
    | _ => none

theorem frame_checked {img cfg form config elapsed s f}
    (sel : frame img cfg form config elapsed s = some f) :
    directFrameAllowed name RemainingBudget.capture = true ∧
      typedAuditGate RemainingBudget.capture img f.code = true ∧ f.pc = 0 := by
  by_cases ok : gate img = true
  · have typed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2
    simp only [frame,ok,guard,↓reduceIte,Bind.bind,Option.bind_eq_some_iff,Pure.pure] at sel
    obtain ⟨_,_,_,_,_,_,eq⟩ := sel
    cases Option.some.inj eq
    exact ⟨by decide,typed,rfl⟩
  · simp [frame,ok,guard,failure] at sel

theorem select_checked {img cfg form rel vs s f}
    (sel : select img cfg form rel vs s = some f) :
    directFrameAllowed name RemainingBudget.capture = true ∧
      typedAuditGate RemainingBudget.capture img f.code = true ∧ f.pc = 0 := by
  unfold select at sel
  split at sel <;> split at sel <;> first | contradiction | exact frame_checked sel

def execute (img : Array String) (f : Frame) :=
  f.invoke (fun _ => (layout img).world 2)

theorem exact_frame (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (config elapsed : Val) (s : Store) (ok : gate img = true) :
    (frame img cfg form config elapsed s).bind (execute img) =
      (checkedBudgetRaw img cfg form config elapsed).map (fun result => (MatchRoute.packRemaining result,s)) := by
  have accept := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
  have compiled := (RemainingBudget.admitted_parts accept).1
  have service : (layout img).world 2 = budgetFrameWorld img := root img ok
  rw [checkedBudgetRaw_frame]
  by_cases equal : ValueEquality.same config (form.packet cfg) = true
  · simp only [frame,guard,ok,accept,equal,↓reduceIte,compiled,Bind.bind,Pure.pure,Option.bind_some,
      Option.bind_assoc,Option.bind_map,execute,Frame.invoke,service,Function.comp_def]
    cases budgetNativePacket cfg form config with
    | none => rfl
    | some native =>
      simp only [Option.bind_some]
      cases run (budgetFrameWorld img) RemainingBudget.code RemainingBudget.code.length 0
        (RemainingBudget.entered (fun _ => .released) native elapsed) <;> rfl
  · simp [frame,guard,ok,equal]

end RegexRel.OneReader.ClosedRegistry.Budget
