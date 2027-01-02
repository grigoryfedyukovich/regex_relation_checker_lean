import RegexRel.OneReader.RankParseError
import RegexRel.OneReader.RankCliCore

/-! A concrete clock and promotion table, the single live parser call
and the error-leaf gates suffice for the complete input-error route.
The table cannot answer first-party requests. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
open ClosedCli ClosedRegistry ParserOuter
open ValueMemory (E4V Memory BoxAccess plain plainBox allowed)
open MatchRelA4Unsupported (FrontendError)
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

def prefixTable := MatchParserRefusal.clock ClosedCallbacks.inertWorld 0

def earlyCall (cfg : Setup) (d : Nat) (seed : Store) (p x : String)
    (json verbose : Bool) (rule : Val) : ClosedRegistry.Invocation :=
  (frameCall cfg (d+1) seed (.membership p x) json verbose rule).rooted prefixTable

theorem early_services (cfg : Setup) (d : Nat) (seed : Store) (p x : String)
    (json verbose : Bool) (rule : Val) :
    let a := earlyCall cfg d seed p x json verbose rule
    Early.Services a.evaluator a.core.initial := by
  let u := frameCall cfg (d+1) seed (.membership p x) json verbose rule
  have ext : Portal.membership.core.policy.outside "Instant::now" = true := by decide
  intro a
  refine ⟨rfl,rfl,?_⟩
  exact u.outside_eq prefixTable "Instant::now" [] a.core.initial ext

theorem selected_of_parser (cfg : Setup) (d : Nat) (seed : Store) (p x : String)
    (json verbose : Bool) (rule : Val) (e : FrontendError) (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true)
    (fuel : 8 ≤ cfg.fuel) :
    let a := earlyCall cfg d seed p x json verbose rule
    Early.Refused a.evaluator a.core.initial p e →
      ∃ child, selectedCore a.setup (d+2) seed (.membership p x) json verbose rule = some child ∧
        child 0 = Diagnostic.inputError e ∧ child 73 = a.core.initial 73 ∧
        child 74 = a.core.initial 74 ∧ child 94 = a.core.initial 94 ∧ child 95 = a.core.initial 95 := by
  intro a parser
  let input := a.command.caller a.seed a.config
  have result : Early.Ended a.evaluator ((cfg.fuel-8)+8) 0 a.core.initial e a.core.initial :=
    Early.core a.setup d (cfg.fuel-8) input p (.str x) a.config MatchCheckedEntry.backend e
      ordinary leaf checked (early_services cfg d seed p x json verbose rule) parser
  rw [Nat.sub_add_cancel fuel] at result
  obtain ⟨child,ran,rest⟩ := result
  exact ⟨child,selected_core_of_core_run ran,rest⟩

theorem diagnostic_of_parser (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (diag : RelationCliDiagnostic.check cli = true) (d : Nat) (seed : Store) (p x : String)
    (json verbose : Bool) (rule : Val) (e : FrontendError) (ordinary : e.kind ≠ .unsupported)
    (leaf : ErrorLeaf.gate cfg.img = true) (checked : errorLeafGate cfg.img = true)
    (fuel : 8 ≤ cfg.fuel) (typed : Portal.membership.checked cfg.img = true) :
    let a := earlyCall cfg d seed p x json verbose rule
    let cmd := Dispatch.Command.membership p x
    let suffix := fun _ : Bool => Diagnostic.suffix cli
    let initial := seed.set promotionOwner backend
    let arg := Dispatch.argument (header json verbose rule) cmd
    let machine := execution a.setup cli suffix (d+2) seed cmd json verbose rule
    Early.Refused a.evaluator a.core.initial p e →
    ∃ child,
      let after := OrdinarySelection.callerReturn (dispatchCaller seed cmd json verbose rule) child
        (registryCommand cmd)
      let out := Diagnostic.finalError (after.set 102 (Diagnostic.inputError e)) e
      selectedCore a.setup (d+2) seed cmd json verbose rule = some child ∧
      child 0 = Diagnostic.inputError e ∧ child 73 = a.core.initial 73 ∧
      child 74 = a.core.initial 74 ∧ child 94 = a.core.initial 94 ∧ child 95 = a.core.initial 95 ∧
      machine.run false = some out ∧
      machine.Trace plain plainBox json initial (initial.set 1 arg) out ∧
      (install a.setup cli suffix (d+2)).CloneFreeDirectory (d+3) (machine.job json initial) ∧
      ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
        ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box json initial x y →
          m.view y = out ∧ allowed [] (m.history y) = true ∧
          (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  intro a cmd suffix initial arg machine parsed
  obtain ⟨child,selected,err,c,r,w,v⟩ :=
    selected_of_parser cfg d seed p x json verbose rule e ordinary leaf checked fuel parsed
  exact ⟨child,selected,err,c,r,w,v,diagnostic_of_selected_core a.setup g diag (d+2) seed cmd
    json verbose rule e (Bool.and_eq_true_iff.mp typed).2 selected err⟩

end RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
