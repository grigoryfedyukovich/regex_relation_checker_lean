import RegexRel.OneReader.ClosedCliSlices
import RegexRel.OneReader.ClosedCliTrace
import RegexRel.OneReader.ClosedDirectoryExact

/-! The scoped CLI uses the same recursive call interpreter as its callees.
No externally populated list of contexts, frame bindings or callback rules
is needed for the trace. A concrete implementation must still establish
the operational behavior of its startup, dispatch and output services. -/
namespace RegexRel.OneReader.ClosedCli
open RelationCli (runnerBody runnerCode)
open ValueMemory ClosedRegistry
variable {C : Type}

structure Execution (C : Type) where
  machine : ClosedRegistry.Machine C
  context : Bool → C
  cli : Array String
  prepare : Store → Option Store
  seed : Store
  arg : Val
  depth : Nat
  fuel : Nat

namespace Execution
variable (a : Execution C)

def job (json : Bool) (frame : Store) : ClosedRegistry.Job C :=
  ⟨a.context json,runnerCode,a.fuel,0,frame.set 1 a.arg⟩

def run (localFile : Bool) :=
  runScoped a.cli (fun json => a.machine.eval a.depth (a.context json))
    a.prepare localFile a.fuel a.seed a.arg

noncomputable def layout (json : Bool) (frame : Store) :=
  a.machine.compile a.depth (a.job json frame)

def Trace {State Ref : Type} (m : Memory State Ref) (box : BoxAccess m)
    (json : Bool) (frame : Store) (x y : State) : Prop :=
  let reg := a.layout json frame
  RunTrace m box (reg.world 0)
    (BoundCallsWithCallbacks m box (reg.registry m) (reg.wrappers m) a.depth 0)
    runnerCode a.fuel 0 x y

theorem refused_local : a.run true = none := runScoped_refuses_local
theorem refused_scope (absent : mode a.arg = none) : a.run false = none := runScoped_refuses_scope absent
theorem refused_pin (bad : runnerBody.check a.cli = false) : a.run false = none := runScoped_refuses_image bad

theorem plain {json frame} (gate : runnerBody.check a.cli = true)
    (scope : mode a.arg = some json) (start : a.prepare a.seed = some frame) (out : Store) :
    a.run false = some out ↔
    a.Trace ValueMemory.plain plainBox json frame (frame.set 1 a.arg) out := by
  unfold run
  rw [runScoped_eq gate scope start]
  exact a.machine.run_iff_trace a.depth (a.job json frame) out

theorem physical {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}
    (mem : E4V m) {json frame} (gate : runnerBody.check a.cli = true)
    (scope : mode a.arg = some json) (ready : a.prepare a.seed = some frame)
    {x y : State} (start : m.view x = frame.set 1 a.arg)
    (tr : a.Trace m box json frame x y) :
    a.run false = some (m.view y) ∧
    a.Trace ValueMemory.plain plainBox json frame (frame.set 1 a.arg) (m.view y) ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  have ran := (a.layout json frame).project mem tr
  rw [start] at ran
  change OneReader.run ((a.machine.compile a.depth (a.job json frame)).world 0)
    (a.job json frame).code (a.job json frame).fuel (a.job json frame).pc
    (a.job json frame).initial = some (m.view y) at ran
  rw [a.machine.compile_exact] at ran
  have ok : a.run false = some (m.view y) := by
    unfold run
    rw [runScoped_eq gate scope ready]
    exact ran
  have ends := RunTrace.memory_endpoints mem tr
  exact ⟨ok,(a.plain gate scope ready _).mp ok,ends.2.1,ends.2.2.2⟩

end Execution
end RegexRel.OneReader.ClosedCli
