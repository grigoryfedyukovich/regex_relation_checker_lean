import RegexRel.OneReader.ForwardCliDefaultJson
import RegexRel.OneReader.ForwardCliDefaultHandoff
import RegexRel.OneReader.ClosedCommand

/-! A default Forward dispatch selects its checked core on the actual
startup store. The installed reply projects the executed child's value
and journals through the same selected frame. -/
namespace RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
open ClosedCli ClosedRegistry
open ValueMemory (typedAuditGate E4V Memory BoxAccess plain plainBox allowed)
open MatchRelA4Unsupported (FrontendError)
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def registryCommand : Dispatch.Command → ClosedRegistry.Command
  | .empty p => .empty p
  | .membership p s => .membership p s
  | .overlap l r => .overlap l r
  | .inclusion l r => .inclusion l r
  | .equivalence l r => .equivalence l r

def dispatchCaller (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) : Store :=
  Dispatch.beforeCall (finalStartup seed cmd json verbose rule) cmd

def liveBinding (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) :
    SelectionReceiver :=
  ⟨dispatchCaller seed cmd json verbose rule,Dispatch.cliReceiver,"regexrel::RelationBackend",
    inner,by cases cmd <;> rfl⟩

private theorem decoded (cmd : Dispatch.Command) :
    OrdinarySelection.decode (Dispatch.name cmd) (Dispatch.operands cmd) =
      some (registryCommand cmd,Dispatch.cliReceiver) := by
  cases cmd <;> rfl

private theorem bound_receiver (seed : Store) (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) :
    OrdinarySelection.bindReceiver (dispatchCaller seed cmd json verbose rule) Dispatch.cliReceiver =
      some (liveBinding seed cmd json verbose rule) := by
  let binding := liveBinding seed cmd json verbose rule
  have resolved : SelectionReceiver.resolve (dispatchCaller seed cmd json verbose rule) Dispatch.cliReceiver =
      some binding := SelectionReceiver.resolve_live binding.live
  have concrete : receiver (dispatchCaller seed cmd json verbose rule) binding.inner =
      some (some "regexrel::RelationBackend",backend) := by
    cases cmd <;> rfl
  simp only [OrdinarySelection.bindReceiver,Bind.bind,resolved,Option.bind_some,concrete]
  rfl

/-- The checked packet chooses a single core frame for each of the five
commands. Its owner and config both come from the actual startup store. -/
theorem pick_default_packet (cfg : Setup) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val)
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true) :
    OrdinarySelection.pick cfg config (Dispatch.name cmd) (Dispatch.operands cmd)
      (dispatchCaller seed cmd json verbose rule) =
    some (OrdinarySelection.frame cfg (dispatchCaller seed cmd json verbose rule) (registryCommand cmd),
      .core (liveBinding seed cmd json verbose rule) (registryCommand cmd).portal.core) := by
  have configRead : dispatchCaller seed cmd json verbose rule 2 = config := by
    cases cmd <;> rfl
  simp [OrdinarySelection.pick,decoded,bound_receiver,guard,ValueEquality.same_iff,configRead,body]

/-- Execute the checked core selected by the default runner, before
projecting its result and four journals back to the CLI. -/
def selectedCore (cfg : Setup) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) : Option Store :=
  let frame := OrdinarySelection.frame cfg (dispatchCaller seed cmd json verbose rule) (registryCommand cmd)
  let context := SelectionContext.core (liveBinding seed cmd json verbose rule) (registryCommand cmd).portal.core
  run ((withAccessor cfg.machine cfg.img).eval depth context) frame.code frame.fuel frame.pc frame.initial

theorem analysis_eq_selected_core (cfg : Setup) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val)
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true) :
    analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd) (dispatchCaller seed cmd json verbose rule) =
    (selectedCore cfg depth seed cmd json verbose rule).map
      (fun child => (child 0,OrdinarySelection.callerReturn
        (dispatchCaller seed cmd json verbose rule) child (registryCommand cmd))) := by
  simp only [analysis,Bind.bind,pick_default_packet cfg seed cmd json verbose rule body,Option.bind_some,
    ValueMemory.Frame.invoke]
  change (selectedCore cfg depth seed cmd json verbose rule).bind _ = _
  cases selectedCore cfg depth seed cmd json verbose rule <;> rfl

theorem analysis_of_selected_core {cfg : Setup} {depth : Nat} {seed : Store} {cmd : Dispatch.Command}
    {json verbose : Bool} {rule : Val} {child : Store}
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true)
    (ran : selectedCore cfg depth seed cmd json verbose rule = some child) :
    analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd) (dispatchCaller seed cmd json verbose rule) =
      some (child 0,OrdinarySelection.callerReturn
        (dispatchCaller seed cmd json verbose rule) child (registryCommand cmd)) := by
  rw [analysis_eq_selected_core cfg depth seed cmd json verbose rule body,ran]
  rfl

theorem selected_core_of_core_run {cfg : Setup} {depth : Nat} {seed : Store} {cmd : Dispatch.Command}
    {json verbose : Bool} {rule : Val} {child : Store}
    (ran : let frame := OrdinarySelection.frame cfg (dispatchCaller seed cmd json verbose rule) (registryCommand cmd)
      run (cfg.machine.eval depth (registryCommand cmd).portal.core) frame.code frame.fuel frame.pc frame.initial =
        some child) :
    selectedCore cfg (depth+1) seed cmd json verbose rule = some child :=
  (withAccessor_ext cfg.machine cfg.img (liveBinding seed cmd json verbose rule) depth
    (registryCommand cmd).portal.core).run ran

/-- Match's local journals use slots 73, 95, 74 and 94. The relation
cores use the same slots as the runner. Both projections are exact. -/
theorem selected_journals (caller child : Store) (cmd : Dispatch.Command) :
    let after := OrdinarySelection.callerReturn caller child (registryCommand cmd)
    let read := (registryCommand cmd).portal.observe child
    after 990 = read.callerDrops ∧ after 991 = read.validationDrops ∧
      after 992 = read.reportDrops ∧ after 993 = read.worker := by
  cases cmd <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The bounded switch reaches block 83 with the selected child's result
in slot 102 and the four returned journals in the live runner store. -/
theorem dispatch_of_selected_core {cfg : Setup} {depth : Nat} {seed : Store} {cmd : Dispatch.Command}
    {json verbose : Bool} {rule : Val} {child : Store}
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true)
    (ran : selectedCore cfg depth seed cmd json verbose rule = some child) :
    ClosedCli.runTo (Dispatch.world (analysis cfg depth)) RelationCli.runnerCode 83 4 67
      (finalStartup seed cmd json verbose rule) =
    some ((OrdinarySelection.callerReturn (dispatchCaller seed cmd json verbose rule) child
      (registryCommand cmd)).set 102 (child 0)) := by
  rw [dispatch_exact]
  change (analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd)
    (dispatchCaller seed cmd json verbose rule)).map _ = _
  rw [analysis_of_selected_core body ran]
  rfl

/-- Continue the installed default runner from the actual child result.
The startup gates and selected core run supply the entire dispatch prefix. -/
theorem run_suffix_of_selected_core (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (suffix : Bool → World) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) {child : Store}
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true)
    (ran : selectedCore cfg depth seed cmd json verbose rule = some child) :
    let after := OrdinarySelection.callerReturn (dispatchCaller seed cmd json verbose rule) child (registryCommand cmd)
    ∃ fuel, 106 ≤ fuel ∧
      (execution cfg cli suffix depth seed cmd json verbose rule).run false =
        run (services cfg cli suffix depth json) RelationCli.runnerCode fuel 83 (after.set 102 (child 0)) := by
  rw [run_exact cfg g]
  exact runDefault_suffix g (analysis cfg depth) suffix seed cmd json verbose rule (analysis_of_selected_core body ran)

private theorem typed_of_reply {cfg : Setup} {depth : Nat} {seed : Store} {cmd : Dispatch.Command}
    {json verbose : Bool} {rule : Val} {value : Val} {after : Store}
    (reply : analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd) (dispatchCaller seed cmd json verbose rule) =
      some (value,after)) :
    typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true := by
  have configRead : dispatchCaller seed cmd json verbose rule 2 = config := by
    cases cmd <;> rfl
  by_contra failed
  simp [analysis,OrdinarySelection.pick,decoded,bound_receiver,guard,
    ValueEquality.same_iff,configRead,failed] at reply

/-- A successful installed runner yields the actual core execution and
its exact public call record, including the projected caller store. -/
theorem selected_core_of_runner (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (suffix : Bool → World) (depth : Nat) (seed : Store) (cmd : Dispatch.Command)
    (json verbose : Bool) (rule : Val) {out : Store}
    (ran : (execution cfg cli suffix depth seed cmd json verbose rule).run false = some out) :
    ∃ child, typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true ∧
      selectedCore cfg depth seed cmd json verbose rule = some child ∧
      publicTrace ((install cfg cli suffix depth).machine.eval (depth+1) (.root json)) 137 0
        (entered seed cmd json verbose rule) =
      some (out,[packetRecord (finalStartup seed cmd json verbose rule) cmd (child 0)
        (OrdinarySelection.callerReturn (dispatchCaller seed cmd json verbose rule) child (registryCommand cmd))]) := by
  obtain ⟨value,after,reply,logged⟩ := recorded cfg g suffix depth seed cmd json verbose rule ran
  change analysis cfg depth (Dispatch.name cmd) (Dispatch.operands cmd)
    (dispatchCaller seed cmd json verbose rule) = some (value,after) at reply
  have body := typed_of_reply reply
  rw [analysis_eq_selected_core cfg depth seed cmd json verbose rule body] at reply
  obtain ⟨child,core,returned⟩ := Option.map_eq_some_iff.mp reply
  obtain ⟨valueEq,afterEq⟩ := Prod.mk.inj returned
  rw [←valueEq,←afterEq] at logged
  exact ⟨child,body,core,logged⟩

theorem diagnostic_of_selected_core (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (diag : RelationCliDiagnostic.check cli = true) (depth : Nat) (seed : Store)
    (cmd : Dispatch.Command) (json verbose : Bool) (rule : Val) (error : FrontendError) {child : Store}
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true)
    (ran : selectedCore cfg depth seed cmd json verbose rule = some child)
    (result : child 0 = Diagnostic.inputError error) :
    let after := OrdinarySelection.callerReturn (dispatchCaller seed cmd json verbose rule) child (registryCommand cmd)
    let initial := seed.set promotionOwner backend
    let arg := Dispatch.argument (header json verbose rule) cmd
    let suffix := fun _ : Bool => Diagnostic.suffix cli
    let machine := execution cfg cli suffix depth seed cmd json verbose rule
    let out := Diagnostic.finalError (after.set 102 (Diagnostic.inputError error)) error
    machine.run false = some out ∧
    machine.Trace plain plainBox json initial (initial.set 1 arg) out ∧
    (install cfg cli suffix depth).CloneFreeDirectory (depth+1) (machine.job json initial) ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box json initial x y →
        m.view y = out ∧ allowed [] (m.history y) = true ∧
        (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  have reply := analysis_of_selected_core body ran
  rw [result] at reply
  exact diagnostic cfg g diag depth seed cmd json verbose rule error reply

theorem json_of_selected_core (cfg : Setup) {cli : Array String} (g : Gates cli cfg.img)
    (checked : Output.Checks cli cfg.img) (svc : RelationCliJson.Services) (depth : Nat) (seed : Store)
    (cmd : Dispatch.Command) (verbose : Bool) (rule : MatchCLI.Rule) (verdict : MatchCLI.Status)
    (r : RelationCliJson.Shell) (a b c d e old prior : Nat) (draft mid final : String)
    (serde : Output.SerializerInput svc r a b c d e old prior draft mid final)
    (status : r.status = RelationCliPolicy.statusPacket verdict) {child : Store}
    (body : typedAuditGate (registryCommand cmd).portal.capture cfg.img (registryCommand cmd).portal.code = true)
    (ran : selectedCore cfg depth seed cmd true verbose (RelationCliPolicy.rulePacket rule) = some child)
    (result : child 0 = RelationCliJson.ok (r.packet (RelationCliJson.beforeTime a b c d e old prior))) :
    let packet := RelationCliPolicy.rulePacket rule
    let after := OrdinarySelection.callerReturn (dispatchCaller seed cmd true verbose packet) child (registryCommand cmd)
    let reached := after.set 102 (RelationCliJson.ok (r.packet (RelationCliJson.beforeTime a b c d e old prior)))
    let initial := seed.set promotionOwner backend
    let arg := Dispatch.argument (header true verbose packet) cmd
    let suffix := Output.services cli cfg.img svc
    let machine := execution cfg cli suffix depth seed cmd true verbose packet
    let out := Output.finalOutput reached svc r a b c d e old prior draft mid final rule verdict
    machine.run false = some out ∧
    machine.Trace plain plainBox true initial (initial.set 1 arg) out ∧
    (install cfg cli suffix depth).CloneFreeDirectory (depth+1) (machine.job true initial) ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = initial.set 1 arg → machine.Trace m box true initial x y →
        m.view y = out ∧ allowed [] (m.history y) = true ∧
        (∀ q t i, m.occupies y q i → m.occupies y t i → q = t) := by
  have reply := analysis_of_selected_core body ran
  rw [result] at reply
  exact Output.installed_report cfg g checked svc depth seed cmd verbose rule verdict
    r a b c d e old prior draft mid final serde status reply

end RegexRel.OneReader.ForwardCli.DefaultStartup.Installed
