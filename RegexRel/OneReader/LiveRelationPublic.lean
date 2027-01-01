import RegexRel.OneReader.LiveRelationMachine
import RegexRel.OneReader.ClosedCommand

/-! Public entry and projection of the journal-observing relation
machine. The two pinned entry blocks use the same checked frame and pass
back precisely the same five slots as the historical public wrappers. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry
open ValueMemory

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

def execute (cfg : Setup) (depth : Nat) (j : Job ClosedRegistry.Place) : Option Store :=
  run ((machine cfg).eval depth j.ctx) j.code j.fuel j.pc j.initial

theorem outside_base (cfg : Setup) (k : Portal) :
    (machine cfg).base (.entry k) = cfg.machine.base (.entry k) := rfl

theorem core_entry (cfg : Setup) (s : Store) (config : Val) (u : Command)
    (gate : u.portal.checked cfg.img = true) (depth : Nat) :
    ((machine cfg).eval (depth+1) (.entry u.portal)).call u.portal.name u.args (u.caller s config) =
      (execute cfg depth (u.core cfg s config)).map
        (fun out => (out 0,u.portal.resume (u.caller s config) out)) := by
  have typed := (Bool.and_eq_true_iff.mp gate).2
  rw [ClosedRegistry.Machine.eval]
  simp only [unchanged_policy,Setup.machine,ClosedRegistry.Place.policy,entryPolicy,Policy.outside,Policy.first,
    beq_self_eq_true,Bool.true_or,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte,
    ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,Policy.child,Bool.not_false,Bool.and_true,
    entry_selection,Setup.pick,Setup.entryPick,Command.start_exact,typed,Option.bind_some,Bind.bind,
    Frame.invoke]
  change ((execute cfg depth (u.core cfg s config)).bind
    (fun out => some (out 0,u.portal.resume (u.caller s config) out))) = _
  cases execute cfg depth (u.core cfg s config) <;> rfl

theorem public_entry (cfg : Setup) (s : Store) (config : Val) (u : Command) (depth : Nat) :
    let w := (machine cfg).eval (depth+1) (.entry u.portal)
    execute cfg (depth+1) (u.entry s config) =
      (w.call u.portal.name u.args (u.caller s config)).bind
        (fun ans => some (ans.2.set 0 ans.1)) := by
  let w := (machine cfg).eval (depth+1) (.entry u.portal)
  have step : execute cfg (depth+1) (u.entry s config) =
      (do let v ← w.call u.portal.name u.args (u.caller s config)
          let st ← store v.2 ⟨0,[]⟩ v.1
          pure (1,st)).bind (fun z => run w u.portal.publicCode 1 z.1 z.2) := by
    cases u <;> rfl
  rw [step]
  simp [Option.bind_assoc,store,locate,put,Portal.last_block,w]

theorem public_exact (cfg : Setup) (s : Store) (config : Val) (u : Command)
    (gate : u.portal.checked cfg.img = true) (depth : Nat) :
    execute cfg (depth+1) (u.entry s config) =
      (execute cfg depth (u.core cfg s config)).map (u.returned s config) := by
  rw [public_entry,core_entry cfg s config u gate]
  cases execute cfg depth (u.core cfg s config) <;> rfl

theorem frame_checked {cfg : Setup} {c n vs s g child}
    (got : (machine cfg).pick c n vs s = some (g,child)) :
    ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap cfg.img g.code = true ∧ g.pc = 0 := by
  obtain ⟨f,first,_,shape,_,location,_⟩ := pick_origin got
  change cfg.pick c n vs s = some (f,child) at first
  have checked := Setup.pick_checked first
  simpa [shape,location] using checked

noncomputable def layout (a : ClosedRegistry.Invocation) := (machine a.setup).compile (a.depth+1) a.top

def Trace {State Ref : Type} (a : ClosedRegistry.Invocation) (m : Memory State Ref) (box : BoxAccess m) (x y : State) : Prop :=
  RunTrace m box ((layout a).world 0)
    (BoundCallsWithCallbacks m box ((layout a).registry m) ((layout a).wrappers m) (a.depth+1) 0)
    a.top.code 2 0 x y

theorem selected_frame {a : ClosedRegistry.Invocation} {i n vs s f}
    (selected : (layout a).selected i n vs s = some f) :
    (layout a).rank f.callee < (layout a).rank i ∧
      ∃ cap, Admitted n cap ∧ parserTypedAuditGate cap a.setup.img f.code = true ∧ f.pc = 0 := by
  obtain ⟨_,chosen,less⟩ := Layout.selected_spec _ selected
  refine ⟨less,?_⟩
  simp only [layout,ClosedRegistry.Machine.compile,ClosedRegistry.Machine.layout,Option.bind_eq_some_iff] at chosen
  obtain ⟨⟨g,c⟩,found,bound⟩ := chosen
  obtain ⟨k,_,rfl⟩ := Option.map_eq_some_iff.mp bound
  exact frame_checked (g := g) found

theorem plain_iff {a : ClosedRegistry.Invocation} (gate : a.checked = true) (out : Store) :
    Trace a plain plainBox a.top.initial out ↔
      ∃ t, execute a.setup a.depth a.core = some t ∧ a.command.returned a.seed a.config t = out := by
  have eq := (machine a.setup).run_iff_trace (a.depth+1) a.top out
  change (execute a.setup (a.depth+1) (a.command.entry a.seed a.config) = some out ↔
    Trace a plain plainBox a.top.initial out) at eq
  rw [public_exact _ _ _ _ gate,Option.map_eq_some_iff] at eq
  exact eq.symm

theorem physical {State Ref : Type} {a : ClosedRegistry.Invocation} {m : Memory State Ref}
    {box : BoxAccess m} (mem : E4V m) (gate : a.checked = true) {x y : State}
    (start : m.view x = a.top.initial) (trace : Trace a m box x y) :
    (∃ t, execute a.setup a.depth a.core = some t ∧
      a.observe (m.view y) = a.observe t ∧ m.view y = a.command.returned a.seed a.config t) ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  have ran := (layout a).project mem trace
  rw [start] at ran
  change run (((machine a.setup).compile (a.depth+1) a.top).world 0)
    a.top.code a.top.fuel a.top.pc a.top.initial = some (m.view y) at ran
  rw [(machine a.setup).compile_exact] at ran
  change execute a.setup (a.depth+1) (a.command.entry a.seed a.config) = some (m.view y) at ran
  rw [public_exact _ _ _ _ gate] at ran
  obtain ⟨inner,ok,ret⟩ := Option.map_eq_some_iff.mp ran
  have endpoints := RunTrace.memory_endpoints mem trace
  refine ⟨⟨inner,ok,?_,ret.symm⟩,endpoints.2.1,endpoints.2.2.2⟩
  rw [←ret]
  exact a.command.returned_observe _ _ _

end RegexRel.OneReader.LiveRelation
