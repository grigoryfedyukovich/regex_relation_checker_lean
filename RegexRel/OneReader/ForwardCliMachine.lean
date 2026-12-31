import RegexRel.OneReader.ClosedCliInstalled
import RegexRel.OneReader.ForwardCliSites

/-! Install the public analysis calls of the ordinary CLI below its
runner. Other root operations use the runner's concrete service world.
The nested interpreter is exactly the machine installed at the public
call, and never consults the reference world's public answers. -/
namespace RegexRel.OneReader.ForwardCli
open ClosedCli ClosedRegistry ClosedCallbacks ValueMemory
open RelationCli (runnerBody runnerCode)
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000


def rootPolicy : Policy := ⟨publicName,fun _ => false,(callNames runnerCode).contains⟩

inductive Context (C : Type) where
  | root (json : Bool)
  | inner (c : C)

structure Installation (C : Type) where
  reference : Bool → World
  inner : ClosedRegistry.Machine C
  publicFrame : Bool → String → List Val → Store → Option (Frame × C)

namespace Installation
variable {C : Type} (a : Installation C)

def rootBase (json : Bool) : World :=
  let w := a.reference json
  {w with call := fun n args s => if publicName n then none else w.call n args s}

def machine : ClosedRegistry.Machine (Context C) where
  base
    | .root json => a.rootBase json
    | .inner c => a.inner.base c
  policy
    | .root _ => rootPolicy
    | .inner c => a.inner.policy c
  pick
    | .root json => fun n args s => (a.publicFrame json n args s).map fun (f,c) => (f,.inner c)
    | .inner c => fun n args s => (a.inner.pick c n args s).map fun (f,child) => (f,.inner child)
  library
    | .root _ => fun _ _ _ => .refuse
    | .inner c => a.inner.library c

private theorem inner_base (c : C) : a.machine.base (.inner c) = a.inner.base c := rfl

private theorem inner_policy (c : C) : a.machine.policy (.inner c) = a.inner.policy c := rfl

private theorem inner_pick (c : C) (n : String) (vs : List Val) (s : Store) :
    a.machine.pick (.inner c) n vs s = (a.inner.pick c n vs s).map (fun (f,next) => (f,.inner next)) := rfl

private theorem root_base (json : Bool) : a.machine.base (.root json) = a.rootBase json := rfl

private theorem root_policy (json : Bool) : a.machine.policy (.root json) = rootPolicy := rfl

private theorem root_pick (json : Bool) (n : String) (vs : List Val) (s : Store) :
    a.machine.pick (.root json) n vs s = (a.publicFrame json n vs s).map (fun (f,c) => (f,.inner c)) := rfl

theorem eval_inner (depth : Nat) (c : C) :
    a.machine.eval depth (.inner c) = a.inner.eval depth c := by
  induction depth generalizing c with
  | zero => rfl
  | succ d ih =>
    have calls : a.machine.invoke (a.machine.eval d) (.inner c) = a.inner.invoke (a.inner.eval d) c := by
      funext n args s
      simp only [ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,inner_policy,inner_pick]
      by_cases active : (a.inner.policy c).child n = true
      · simp only [active,↓reduceIte]
        cases a.inner.pick c n args s with
        | none => rfl
        | some chosen =>
          rcases chosen with ⟨f,next⟩
          simp only [Option.map_some,Option.bind_some,ih]
      · simp only [active,Bool.false_eq_true,ite_false,Option.bind_none]
    have wraps (n : String) (vs : List Val) (s : Store) :
        a.machine.wrap (.inner c) n vs s = a.inner.wrap c n vs s := rfl
    simp only [ClosedRegistry.Machine.eval,calls,wraps,inner_base,inner_policy]

theorem root_ops (d : Nat) (json : Bool) : SameOps (a.reference json) (a.machine.eval d (.root json)) := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem ordinary_call (d : Nat) (json : Bool) {n args s}
    (name : n ∈ callNames runnerCode) (outside : publicName n = false) :
    (a.machine.eval d (.root json)).call n args s = (a.reference json).call n args s := by
  have permitted : rootPolicy.outside n = true := by
    simp [rootPolicy,Policy.outside,Policy.first,outside,name]
  have wrap : rootPolicy.wrapper n = false := rfl
  cases d <;> simp only [ClosedRegistry.Machine.eval,root_policy,root_base,permitted,wrap,Bool.false_eq_true,
    ite_true,ite_false,rootBase,outside]

theorem public_result (d : Nat) (json : Bool) {n args s} (name : publicName n = true) :
    (a.machine.eval (d+1) (.root json)).call n args s =
      (a.publicFrame json n args s).bind (fun (f,c) => f.invoke (fun _ => a.inner.eval d c)) := by
  have denied : rootPolicy.outside n = false := by simp [rootPolicy,Policy.outside,Policy.first,name]
  have admitted : rootPolicy.child n = true := by simp [rootPolicy,Policy.child,name]
  have wrap : rootPolicy.wrapper n = false := rfl
  simp only [ClosedRegistry.Machine.eval,root_policy,wrap,denied,Bool.false_eq_true,ite_false,
    ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,admitted,ite_true,root_pick]
  cases a.publicFrame json n args s with
  | none => rfl
  | some chosen =>
    rcases chosen with ⟨f,c⟩
    simp only [Option.map_some,Option.bind_some,a.eval_inner]

theorem public_call (d : Nat) (json : Bool) {n args s f c}
    (name : publicName n = true) (selected : a.publicFrame json n args s = some (f,c)) :
    (a.machine.eval (d+1) (.root json)).call n args s = f.invoke (fun _ => a.inner.eval d c) := by
  rw [a.public_result d json name,selected]
  rfl

def reached (json : Bool) (start : Store) : List CallRecord :=
  ((runCalls (a.reference json) runnerCode 137 0 start).map Prod.snd).getD []

/-- Only the packets generated by the public dispatch are compared. The
recorded post-child store is required, together with the returned value. -/
def RealizesPublic (d : Nat) (json : Bool) (start : Store) : Prop :=
  ∀ r ∈ a.reached json start, publicName r.name = true →
    ∃ f c, a.publicFrame json r.name r.args r.caller = some (f,c) ∧
      f.invoke (fun _ => a.inner.eval d c) = some (r.result,r.returned)

theorem run_of_reference {d json start out}
    (ran : run (a.reference json) runnerCode 137 0 start = some out)
    (complete : a.RealizesPublic d json start) :
    run (a.machine.eval (d+1) (.root json)) runnerCode 137 0 start = some out := by
  obtain ⟨calls,recorded,answers⟩ := runCalls_exists ran
  apply (a.root_ops (d+1) json).replay recorded
  intro r member
  cases h : publicName r.name with
  | false =>
    unfold CallRecord.Exact
    rw [a.ordinary_call (d+1) json (runCalls_name_in_code recorded member) h]
    exact answers r member
  | true =>
    have reached : r ∈ a.reached json start := by simpa [Installation.reached,recorded] using member
    obtain ⟨f,c,sel,done⟩ := complete r reached h
    unfold CallRecord.Exact
    rw [a.public_call d json h sel]
    exact done

def execution (cli : Array String) (prepare : Store → Option Store)
    (seed : Store) (arg : Val) (depth : Nat) : ClosedCli.Execution (Context C) :=
  ⟨a.machine,Context.root,cli,prepare,seed,arg,depth+1,137⟩

theorem installed_trace {cli prepare seed arg d json frame out}
    (gate : runnerBody.check cli = true) (scope : mode arg = some json)
    (ready : prepare seed = some frame)
    (reference : runScoped cli a.reference prepare false 137 seed arg = some out)
    (complete : a.RealizesPublic d json (frame.set 1 arg)) :
    let installed := a.execution cli prepare seed arg d
    installed.run false = some out ∧
    installed.Trace plain plainBox json frame (frame.set 1 arg) out ∧
    ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
      ∀ {x y : State}, m.view x = frame.set 1 arg → installed.Trace m box json frame x y →
      m.view y = out ∧ allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  let installed := a.execution cli prepare seed arg d
  have ran : installed.run false = some out := by
    unfold installed execution ClosedCli.Execution.run
    rw [runScoped_eq gate scope ready]
    rw [runScoped_eq gate scope ready] at reference
    exact a.run_of_reference reference complete
  refine ⟨ran,(installed.plain gate scope ready _).mp ran,?_⟩
  intro State Ref m box mem x y initial trace
  obtain ⟨other,_,history,nonOverlap⟩ := installed.physical mem gate scope ready initial trace
  exact ⟨Option.some.inj (other.symm.trans ran),history,nonOverlap⟩

end Installation
end RegexRel.OneReader.ForwardCli
