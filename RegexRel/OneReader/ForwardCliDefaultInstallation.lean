import RegexRel.OneReader.ForwardCliDefaultDiagnostic
import RegexRel.OneReader.NoClonesOrdinaryRunner

/-! Install the default runner with concrete checked startup and promotion.
Public answers are computed by the same live selector and ranked machine
used by the clone-free directory. The diagnostic is derived from that
answer in the same 137-block execution. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
open ClosedCli ClosedRegistry
open ValueMemory (CallRecord E4V Frame Memory BoxAccess plain plainBox runCalls runCalls_exact allowed)
open RelationCli (runnerBody runnerCode)
open MatchRelA4Unsupported (FrontendError)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

/-- A public analysis call enters the checked frame selected from its own
live operands. Its return and journal are computed at the requested depth. -/
def analysis (cfg : ClosedRegistry.Setup) (depth : Nat) : Dispatch.Service :=
  fun n args caller => (OrdinarySelection.pick cfg config n args caller).bind fun (f,c) =>
    f.invoke (fun _ => (withAccessor cfg.machine cfg.img).eval depth c)

def services (cfg : ClosedRegistry.Setup) (cli : Array String) (suffix : Bool → World) (depth : Nat) : Bool → World :=
  fun mode => combined cli cfg.img (analysis cfg depth) (suffix mode)

def install (cfg : ClosedRegistry.Setup) (cli : Array String) (suffix : Bool → World) (depth : Nat) :
    Installation (SelectionContext ClosedRegistry.Place) :=
  OrdinarySelection.installation cfg config (services cfg cli suffix depth)

def execution (cfg : ClosedRegistry.Setup) (cli : Array String) (suffix : Bool → World) (depth : Nat)
    (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) :
    ClosedCli.Execution (Context (SelectionContext ClosedRegistry.Place)) :=
  (install cfg cli suffix depth).execution cli (prepare cli) seed (Dispatch.argument (header json verbose rule) cmd) depth

theorem realizes (cfg : ClosedRegistry.Setup) (cli : Array String) (suffix : Bool → World)
    (depth : Nat) (mode : Bool) (initial : Store) :
    (install cfg cli suffix depth).RealizesPublic depth mode initial := by
  intro call reached isPublic
  cases ran : runCalls (services cfg cli suffix depth mode) runnerCode 137 0 initial with
  | none => simp [Installation.reached,install,OrdinarySelection.installation,ran] at reached
  | some logged =>
    rcases logged with ⟨out,records⟩
    have recorded : call ∈ records := by
      simpa only [Installation.reached,install,OrdinarySelection.installation,ran,
        Option.map_some,Option.getD_some] using reached
    have exact_ := runCalls_exact ran call recorded
    have returned : analysis cfg depth call.name call.args call.caller = some (call.result,call.returned) := by
      simpa only [CallRecord.Exact,services,combined_public isPublic] using exact_
    obtain ⟨⟨f,c⟩,picked,done⟩ := Option.bind_eq_some_iff.mp returned
    exact ⟨f,c,picked,done⟩

theorem call_eq (cfg : ClosedRegistry.Setup) (cli : Array String) (suffix : Bool → World)
    (depth : Nat) (mode : Bool) {n args caller} (atSite : n ∈ ValueMemory.callNames runnerCode) :
    ((install cfg cli suffix depth).machine.eval (depth+1) (.root mode)).call n args caller =
      (services cfg cli suffix depth mode).call n args caller := by
  cases allowedName : publicName n with
  | false => exact (install cfg cli suffix depth).ordinary_call (depth+1) mode atSite allowedName
  | true =>
    rw [(install cfg cli suffix depth).public_result depth mode allowedName]
    change analysis cfg depth n args caller = (combined cli cfg.img (analysis cfg depth) (suffix mode)).call n args caller
    exact (combined_public allowedName).symm

/-- Both success and refusal are determined by the concrete root services
and the selected analysis in the same store. -/
theorem eval_exact (cfg : ClosedRegistry.Setup) (cli : Array String) (suffix : Bool → World)
    (depth : Nat) (mode : Bool) (initial : Store) :
    run ((install cfg cli suffix depth).machine.eval (depth+1) (.root mode)) runnerCode 137 0 initial =
      run (services cfg cli suffix depth mode) runnerCode 137 0 initial := by
  let a := install cfg cli suffix depth
  let w := services cfg cli suffix depth mode
  let installed := a.machine.eval (depth+1) (.root mode)
  change run installed runnerCode 137 0 initial = run w runnerCode 137 0 initial
  cases reference : run w runnerCode 137 0 initial with
  | some final =>
    exact a.run_of_reference reference (realizes cfg cli suffix depth mode initial)
  | none =>
    cases found : run installed runnerCode 137 0 initial with
    | none => rfl
    | some final =>
      obtain ⟨calls,recorded,answers⟩ := ValueMemory.runCalls_exists found
      have ops := a.root_ops (depth+1) mode
      have back : ClosedRegistry.SameOps installed w := ⟨ops.1.symm,ops.2.symm⟩
      have returned : run w runnerCode 137 0 initial = some final := by
        apply back.replay recorded
        intro r member
        have site := ValueMemory.runCalls_name_in_code recorded member
        change w.call r.name r.args r.caller = some (r.result,r.returned)
        rw [← call_eq cfg cli suffix depth mode site]
        exact answers r member
      rw [reference] at returned
      contradiction

theorem run_exact (cfg : ClosedRegistry.Setup) {cli : Array String} (g : Gates cli cfg.img)
    (suffix : Bool → World) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) :
    (execution cfg cli suffix depth seed cmd json verbose rule).run false =
      runDefault cli cfg.img (analysis cfg depth) suffix seed cmd json verbose rule := by
  simp only [execution,Installation.execution,ClosedCli.Execution.run,runDefault,
    runScoped_eq g.runner (scope cmd json verbose rule) (prepared g seed)]
  exact eval_exact cfg cli suffix depth json (entered seed cmd json verbose rule)

/-- Any successful continuation keeps the same startup and live analysis
when the runner is installed. Its reached directory is clone-free. -/
theorem from_reference (cfg : ClosedRegistry.Setup) {cli : Array String} (g : Gates cli cfg.img)
    (suffix : Bool → World) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) {out : Store}
    (ran : runDefault cli cfg.img (analysis cfg depth) suffix seed cmd json verbose rule = some out) :
    let initial := seed.set promotionOwner backend
    let arg := Dispatch.argument (header json verbose rule) cmd
    let machine := execution cfg cli suffix depth seed cmd json verbose rule
    machine.run false = some out ∧
    machine.Trace plain plainBox json initial (initial.set 1 arg) out ∧
    (install cfg cli suffix depth).CloneFreeDirectory (depth+1) (machine.job json initial) ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box json initial x y →
        m.view y = out ∧ allowed [] (m.history y) = true ∧
        (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  let initial := seed.set promotionOwner backend
  let arg := Dispatch.argument (header json verbose rule) cmd
  let machine := execution cfg cli suffix depth seed cmd json verbose rule
  have installed := (install cfg cli suffix depth).installed_trace g.runner
    (scope cmd json verbose rule) (prepared g seed) ran (realizes cfg cli suffix depth json (initial.set 1 arg))
  have runMachine : machine.run false = some out := installed.1
  have noClones := (OrdinarySelection.run_directory cfg config (services cfg cli suffix depth)
    g.runner (scope cmd json verbose rule) (prepared g seed) runMachine).2
  exact ⟨runMachine,installed.2.1,noClones,installed.2.2⟩

/-- A checked diagnostic returned by the installed analysis takes the
original diagnostic arm, including its actual message and final drops. -/
theorem diagnostic (cfg : ClosedRegistry.Setup) {cli : Array String} (g : Gates cli cfg.img)
    (diag : RelationCliDiagnostic.check cli = true) (depth : Nat) (seed : Store)
    (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) (e : FrontendError) {after : Store}
    (reply : analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd)
      (Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd) = some (Diagnostic.inputError e,after)) :
    let initial := seed.set promotionOwner backend
    let arg := Dispatch.argument (header json verbose rule) cmd
    let machine := execution cfg cli (fun _ => Diagnostic.suffix cli) depth seed cmd json verbose rule
    let out := Diagnostic.finalError (after.set 102 (Diagnostic.inputError e)) e
    machine.run false = some out ∧
    machine.Trace plain plainBox json initial (initial.set 1 arg) out ∧
    (install cfg cli (fun _ => Diagnostic.suffix cli) depth).CloneFreeDirectory (depth+1) (machine.job json initial) ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box json initial x y →
        m.view y = out ∧ allowed [] (m.history y) = true ∧
        (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) :=
  from_reference cfg g (fun _ => Diagnostic.suffix cli) depth seed cmd json verbose rule
    (Diagnostic.run_exact g diag (analysis cfg depth) seed cmd json verbose rule e reply)

end RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
