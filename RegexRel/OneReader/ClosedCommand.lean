import RegexRel.OneReader.ClosedPublic

/-! An entry trace determines a successful core execution and preserves all
five observed values. This is interpreter agreement. Semantic agreement
with the historical metered worlds is a separate obligation. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Result where
  result : Val
  callerDrops : Val
  reportDrops : Val
  worker : Val
  validationDrops : Val
  deriving Repr

def Portal.observe (s : Store) : Portal → Result
  | .membership => ⟨s 0,s 73,s 74,s 94,s 95⟩
  | _ => ⟨s 0,s 990,s 992,s 993,s 991⟩

theorem Command.returned_observe (u : Command) (s : Store) (config : Val) (inner : Store) :
    u.portal.observe (u.returned s config inner) = u.portal.observe inner := by
  cases u <;> rfl

variable {State Ref : Type}

structure Invocation where
  setup : Setup
  depth : Nat
  seed : Store
  config : Val
  command : Command

namespace Invocation
variable (a : Invocation)
def top := a.command.entry a.seed a.config
def core := a.command.core a.setup a.seed a.config
def checked := a.command.portal.checked a.setup.img
def evalCore := a.setup.execute a.depth a.core
def observe (t : Store) := a.command.portal.observe t
noncomputable def layout := a.setup.machine.compile (a.depth+1) a.top

def Trace (m : Memory State Ref) (box : BoxAccess m) (x y : State) : Prop :=
  RunTrace m box (a.layout.world 0)
    (BoundCallsWithCallbacks m box (a.layout.registry m) (a.layout.wrappers m) (a.depth+1) 0)
    a.top.code 2 0 x y

theorem complete :
    CompleteWithCallbacks (a.layout.registry plain) (a.layout.wrappers plain) a.layout.rank :=
  a.layout.complete

theorem fits (m : Memory State Ref) :
    RegistryFit m (a.layout.registry m) ∧ CallbackFit m (a.layout.registry m) (a.layout.wrappers m) :=
  ⟨a.layout.registry_fit m,a.layout.callback_fit m⟩

theorem frame {i n vs s f} (sel : a.layout.selected i n vs s = some f) :
    a.layout.rank f.callee < a.layout.rank i ∧
    ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap a.setup.img f.code = true ∧ f.pc = 0 :=
  Setup.selected_checked sel

theorem physical {m : Memory State Ref} {box : BoxAccess m} (mem : E4V m)
    (gate : a.checked = true) {x y : State} (start : m.view x = a.top.initial)
    (trace : a.Trace m box x y) :
    (∃ t, a.evalCore = some t ∧ a.observe (m.view y) = a.observe t ∧
      m.view y = a.command.returned a.seed a.config t) ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  have ran := a.layout.project mem trace
  rw [start] at ran
  change run ((a.setup.machine.compile (a.depth+1) a.top).world 0)
    a.top.code a.top.fuel a.top.pc a.top.initial = some (m.view y) at ran
  rw [a.setup.machine.compile_exact] at ran
  change a.setup.execute (a.depth+1) (a.command.entry a.seed a.config) = some (m.view y) at ran
  rw [a.setup.public_exact a.seed a.config a.command gate] at ran
  obtain ⟨inner,ok,ret⟩ := Option.map_eq_some_iff.mp ran
  have endpoints := RunTrace.memory_endpoints mem trace
  refine ⟨⟨inner,ok,?_,ret.symm⟩,endpoints.2.1,endpoints.2.2.2⟩
  rw [←ret]
  exact a.command.returned_observe _ _ _

theorem plain_iff (gate : a.checked = true) (out : Store) :
    a.Trace plain plainBox a.top.initial out ↔
      ∃ t, a.evalCore = some t ∧ a.command.returned a.seed a.config t = out := by
  have eq := a.setup.machine.run_iff_trace (a.depth+1) a.top out
  change (a.setup.execute (a.depth+1) (a.command.entry a.seed a.config) = some out ↔
    a.Trace plain plainBox a.top.initial out) at eq
  rw [a.setup.public_exact a.seed a.config a.command gate,Option.map_eq_some_iff] at eq
  exact eq.symm

theorem plain_exists (gate : a.checked = true) :
    (∃ out, a.Trace plain plainBox a.top.initial out) ↔ a.evalCore.isSome = true := by
  simp only [a.plain_iff gate,Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,inner,h,_⟩
    exact ⟨inner,h⟩
  · rintro ⟨inner,h⟩
    exact ⟨_,inner,h,rfl⟩

end Invocation
end RegexRel.OneReader.ClosedRegistry
