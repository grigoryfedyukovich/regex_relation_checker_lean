import RegexRel.OneReader.NoClonesRunnerTrace
import RegexRel.OneReader.ForwardCliSites
import RegexRel.OneReader.ClosedPublic
import RegexRel.OneReader.ValueEquality

/-! Install the actual five Forward CLI packets directly beneath the
137-block runner. The root services and nested analysis services remain
the runner's E3 parameters. The selection accessor is an executed checked
child with a receiver bound by the public call's actual arguments. -/
namespace RegexRel.OneReader.ForwardCli.OrdinarySelection
open ClosedCli ClosedRegistry
open ValueMemory (CallRecord E4V Memory BoxAccess Frame plain plainBox runCalls allowed)
open RelationCli (runnerBody runnerCode)
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def decode : String → List Val → Option (ClosedRegistry.Command × Val)
  | "analyze_match_with_backend",[.str pattern,.str input,.ref 2 [],recv] =>
    some (.membership pattern input,recv)
  | "analyze_empty_with_backend",[.str pattern,.ref 2 [],recv] =>
    some (.empty pattern,recv)
  | "analyze_binary_with_backend",[.node "Overlap" [],.str left,.str right,.ref 2 [],recv] =>
    some (.overlap left right,recv)
  | "analyze_binary_with_backend",[.node "Includes" [],.str left,.str right,.ref 2 [],recv] =>
    some (.inclusion left right,recv)
  | "analyze_binary_with_backend",[.node "Equivalent" [],.str left,.str right,.ref 2 [],recv] =>
    some (.equivalence left right,recv)
  | _,_ => none

def bindReceiver (caller : Store) (operand : Val) : Option SelectionReceiver := do
  let binding ← SelectionReceiver.resolve caller operand
  guard (binding.tag == "regexrel::RelationBackend")
  let (some trait,.node "AutomataBackend" []) ← receiver caller binding.inner | none
  guard (trait == "analysis::RelationBackend" || trait == "regexrel::RelationBackend")
  return binding

def childSeed (caller : Store) : ClosedRegistry.Command → Store
  | .membership .. =>
    (((caller.set 73 (caller 990)).set 74 (caller 992)).set 95 (caller 991)).set 94 (.node "NoWorker" [])
  | _ => caller

def callerReturn (outer inner : Store) : ClosedRegistry.Command → Store
  | .membership .. =>
    (((outer.set 990 (inner 73)).set 992 (inner 74)).set 993 (inner 94)).set 991 (inner 95)
  | _ => relationPass outer inner

def frame (cfg : Setup) (caller : Store) (c : ClosedRegistry.Command) : Frame :=
  let core := c.core cfg (childSeed caller c) (caller 2)
  ⟨0,core.code,core.fuel,core.pc,core.initial,fun after => some (after 0,callerReturn caller after c)⟩

def pick (cfg : Setup) (config : Val) (name : String) (args : List Val) (caller : Store) :
    Option (Frame × SelectionContext ClosedRegistry.Place) := do
  let (c,operand) ← decode name args
  let binding ← bindReceiver caller operand
  guard (ValueEquality.same (caller 2) config)
  guard (ValueMemory.typedAuditGate c.portal.capture cfg.img c.portal.code)
  return (frame cfg caller c,.core binding c.portal.core)

def installation (cfg : Setup) (config : Val) (services : Bool → World) :
    Installation (SelectionContext ClosedRegistry.Place) where
  reference := services
  inner := withAccessor cfg.machine cfg.img
  publicFrame := fun _ => pick cfg config

theorem checked_frames (cfg : Setup) (config : Val) (services : Bool → World) :
    (installation cfg config services).CheckedPublicFrames cfg.img := by
  intro mode name args caller f c selected
  change pick cfg config name args caller = some (f,c) at selected
  simp only [pick,Bind.bind,Option.bind_eq_some_iff] at selected
  obtain ⟨⟨cmd,operand⟩,_,bound,_,_,_,_,checked,returned⟩ := selected
  cases Option.some.inj returned
  have typed : ValueMemory.typedAuditGate cmd.portal.capture cfg.img cmd.portal.code = true := by
    by_cases gate : ValueMemory.typedAuditGate cmd.portal.capture cfg.img cmd.portal.code = true
    · exact gate
    · simp [guard,gate] at checked
  have admitted : Admitted cmd.portal.name cmd.portal.capture := .inl ⟨cmd.portal,rfl,rfl⟩
  exact ⟨trivial,cmd.portal.capture,ValueMemory.typedAuditGate_capture typed,
    checked_capture_excludes_clones admitted,.inr (ValueMemory.parserTypedAuditGate_of_ordinary typed)⟩

private theorem decoded_receiver {name args cmd operand} (packet : decode name args = some (cmd,operand)) :
    args.getLast? = some operand := by
  unfold decode at packet
  split at packet <;> cases packet <;> rfl

private theorem exact_receiver {caller operand binding}
    (selected : bindReceiver caller operand = some binding) :
    binding.caller = caller ∧ binding.operand = operand := by
  simp only [bindReceiver,Bind.bind,Option.bind_eq_some_iff] at selected
  obtain ⟨found,resolves,_,_,after⟩ := selected
  obtain ⟨_,_,after⟩ := after
  have eq : found = binding := by
    split at after
    · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp after
      exact Option.some.inj ret
    · cases after
  rw [←eq]
  unfold SelectionReceiver.resolve at resolves
  split at resolves
  · cases Option.some.inj resolves
    exact ⟨rfl,rfl⟩
  · cases resolves

/-- The bound owner originates in the runner's actual slot 97 at the
executed dispatch terminator. Selection uses that record's live store. -/
theorem evaluated_owner {cfg config w fuel pc initial out records} {r : CallRecord} {f ctx}
    (ran : runCalls w runnerCode fuel pc initial = some (out,records))
    (member : r ∈ records) (isPublic : publicName r.name = true)
    (picked : pick cfg config r.name r.args r.caller = some (f,ctx)) :
    ∃ site binding next, publicSite r.pc = some site ∧ runnerCode[r.pc]? = some site.code ∧
      ctx = .core binding next ∧ binding.caller = r.caller ∧ binding.operand = r.caller 97 := by
  obtain ⟨site,pcEq,_,checked,_,_,leading,operands⟩ := evaluated_public ran member isPublic
  simp only [pick,Bind.bind,Option.bind_eq_some_iff] at picked
  obtain ⟨⟨cmd,operand⟩,packet,bound,selected,_,_,_,_,returned⟩ := picked
  have last := decoded_receiver packet
  rw [operands,List.getLast?_append] at last
  have recvEq : r.caller 97 = operand := Option.some.inj (by simpa using last)
  obtain ⟨caller,operandEq⟩ := exact_receiver selected
  cases Option.some.inj returned
  exact ⟨site,bound,cmd.portal.core,pcEq,checked,rfl,caller,operandEq.trans recvEq.symm⟩

theorem run_directory (cfg : Setup) (config : Val) (services : Bool → World)
    {cli prepare seed arg depth mode initial out}
    (gate : runnerBody.check cli = true) (scope : ClosedCli.mode arg = some mode)
    (ready : prepare seed = some initial)
    (ran : ((installation cfg config services).execution cli prepare seed arg depth).run false = some out) :
    let installed := (installation cfg config services).execution cli prepare seed arg depth
    installed.Trace plain plainBox mode initial (initial.set 1 arg) out ∧
    (installation cfg config services).CloneFreeDirectory (depth+1) (installed.job mode initial) :=
  ⟨(((installation cfg config services).execution cli prepare seed arg depth).plain gate scope ready out).mp ran,
    (installation cfg config services).clone_free_directory cfg rfl (checked_frames cfg config services)
      (mode := mode) rfl⟩

/-- Every selected nested body belongs to a checked capture with entry
distinct from the two orientation clones and the three outer clones. -/
theorem selected_body_excludes_clone (cfg : Setup) (config : Val) (services : Bool → World)
    {cli prepare seed arg depth mode initial d entered c}
    (reached : (d,entered) ∈ (installation cfg config services).machine.directory (depth+1)
      (((installation cfg config services).execution cli prepare seed arg depth).job mode initial))
    (nested : entered.ctx = .inner c) :
    ∃ cap : LinkedBodies.Capture, cap.check cfg.img = true ∧ (∀ role : CloneRole, cap.first ≠ role.line) ∧
      (compile cap.text = some entered.code ∨ ValueMemory.parserTypedAuditGate cap cfg.img entered.code = true) := by
  obtain ⟨cap,admitted,avoids,code⟩ := (installation cfg config services).directory_checked_entry cfg
    rfl (checked_frames cfg config services) (mode := mode) rfl reached nested
  exact ⟨cap,admitted,fun role eq => avoids (eq.symm ▸ cloneRole_listed role),code⟩

theorem physical_directory (cfg : Setup) (config : Val) (services : Bool → World)
    {cli prepare seed arg depth mode initial} {State Ref : Type} {m : Memory State Ref}
    {box : BoxAccess m} (mem : E4V m) (gate : runnerBody.check cli = true)
    (scope : ClosedCli.mode arg = some mode) (ready : prepare seed = some initial)
    {x y : State} (start : m.view x = initial.set 1 arg)
    (trace : ((installation cfg config services).execution cli prepare seed arg depth).Trace m box mode initial x y) :
    let installed := (installation cfg config services).execution cli prepare seed arg depth
    installed.run false = some (m.view y) ∧
    installed.Trace plain plainBox mode initial (initial.set 1 arg) (m.view y) ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) ∧
    (installation cfg config services).CloneFreeDirectory (depth+1) (installed.job mode initial) := by
  obtain ⟨ran,plainTrace,history,disjoint⟩ :=
    ((installation cfg config services).execution cli prepare seed arg depth).physical mem gate scope ready start trace
  exact ⟨ran,plainTrace,history,disjoint,(run_directory cfg config services gate scope ready ran).2⟩

end RegexRel.OneReader.ForwardCli.OrdinarySelection
