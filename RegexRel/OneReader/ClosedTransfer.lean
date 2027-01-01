import RegexRel.OneReader.ClosedAdmission

/-! Compare the public interpreter and a reference core. Only constants,
tags and external names use the reference at the root. The first-party
comparison is a separate proof obligation on actual operational packets. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory MatchSizeBuilderCalls RelationDispatch
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def Services.fromReference (e : Services) (w : World) : Services where
  tag
    | .matchCore | .binaryCore | .emptyCore => w.tagNumber
    | c => e.tag c
  constant
    | .matchCore | .binaryCore | .emptyCore => w.const
    | c => e.constant c
  external c n vs s := match c with
    | .matchCore | .binaryCore | .emptyCore => w.call n.val vs s
    | _ => e.external c n vs s

namespace Invocation

variable (a : Invocation) (w : World)

def rooted : Invocation := {a with setup.services := a.setup.services.fromReference w}
def evaluator := a.setup.machine.eval a.depth a.command.portal.core
def reference := run w a.command.portal.code a.setup.fuel 0 a.core.initial

theorem rooted_ops : SameOps (a.rooted w).evaluator w := by
  unfold SameOps evaluator rooted
  cases a.depth <;> cases a.command.portal <;> exact ⟨rfl,rfl⟩

theorem outside_eq (n : String) (vs : List Val) (s : Store)
    (ok : a.command.portal.core.policy.outside n = true) :
    (a.rooted w).evaluator.call n vs s = w.call n vs s := by
  have ext := (Place.external_only ok).1
  let cfg := (a.rooted w).setup
  let c := a.command.portal.core
  have closed : c.policy.wrapper n = false := by unfold c; cases a.command.portal <;> rfl
  have eq : (a.rooted w).evaluator.call n vs s = (cfg.base c).call n vs s := by
    change (cfg.machine.eval a.depth c).call n vs s = _
    change c.policy.outside n = true at ok
    cases a.depth <;> simp only [Machine.eval,Setup.machine,closed,ok,Bool.false_eq_true,↓reduceIte]
  rw [eq]
  unfold c cfg rooted
  cases a.command.portal <;> simp only [Portal.core,Setup.base,Services.world,callService,ext,↓reduceDIte,Services.fromReference]

theorem successful_boundary {r : CallRecord} (ran : r.Exact (a.rooted w).evaluator) :
    a.command.portal.core.policy.child r.name = true ∨
    a.command.portal.core.policy.outside r.name = true := by
  by_cases outside : a.command.portal.core.policy.outside r.name = true
  · exact Or.inr outside
  by_cases inside : a.command.portal.core.policy.child r.name = true
  · exact Or.inl inside
  let cfg := (a.rooted w).setup
  let c := a.command.portal.core
  have closed : c.policy.wrapper r.name = false := by unfold c; cases a.command.portal <;> rfl
  change (cfg.machine.eval a.depth c).call r.name r.args r.caller = some (r.result,r.returned) at ran
  change ¬ c.policy.outside r.name = true at outside
  change ¬ c.policy.child r.name = true at inside
  cases d : a.depth <;> rw [d] at ran <;> simp [Machine.eval,Setup.machine,closed,outside,Machine.invoke,Machine.select,inside] at ran

/-- The records are calculated solely by the source of the comparison. -/
def reached (v : World) : List CallRecord :=
  ((runCalls v a.command.portal.code a.setup.fuel 0 a.core.initial).map Prod.snd).getD []

def soundOnChildren : Prop :=
  ∀ r ∈ a.reached (a.rooted w).evaluator, a.command.portal.core.policy.child r.name = true → r.Exact w

theorem to_reference (sound : a.soundOnChildren w) {t : Store}
    (ran : (a.rooted w).evalCore = some t) : a.reference w = some t := by
  change run (a.rooted w).evaluator a.command.portal.code a.setup.fuel 0 a.core.initial = some t at ran
  obtain ⟨cs,recorded,answers⟩ := runCalls_exists ran
  apply (a.rooted_ops w).replay recorded
  intro r mem
  have exactNew := answers r mem
  rcases a.successful_boundary w exactNew with direct|outside
  · exact sound r (by simpa only [reached,recorded,Option.map_some,Option.getD_some] using mem) direct
  · unfold CallRecord.Exact at exactNew
    rw [a.outside_eq w _ _ _ outside] at exactNew
    exact exactNew

variable {State Ref : Type}

theorem transfer {m : Memory State Ref} {box : BoxAccess m} (mem : E4V m)
    (gate : (a.rooted w).checked = true) {x y : State}
    (start : m.view x = (a.rooted w).top.initial) (trace : (a.rooted w).Trace m box x y)
    (sound : a.soundOnChildren w) :
    (∃ t, a.reference w = some t ∧ a.observe (m.view y) = a.observe t ∧
      m.view y = a.command.returned a.seed a.config t) ∧
    allowed [] (m.history y) = true ∧ (∀ b c i, m.occupies y b i → m.occupies y c i → b = c) := by
  obtain ⟨⟨t,returned,obs,exactOut⟩,rest⟩ := (a.rooted w).physical mem gate start trace
  exact ⟨⟨t,a.to_reference w sound returned,obs,exactOut⟩,rest⟩

end Invocation
end RegexRel.OneReader.ClosedRegistry
