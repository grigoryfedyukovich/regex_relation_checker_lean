import RegexRel.OneReader.RankLiveCalls
import RegexRel.OneReader.LiveRelationPublic
import RegexRel.OneReader.ClosedFive

/-! Connect the live relation machine to the historical public entry by
replaying only the remaining first-party calls. The observation retains all
four journal slots. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry ValueMemory RelationDispatch RelationValidatorCaller
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

def ExactChildren (a : ClosedRegistry.Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, a.command.portal.core.policy.child r.name = true →
    r.Exact (evaluator (a.rooted w))

theorem complete_of_remaining (a : ClosedRegistry.Invocation) (w : World) {plan : OperandPlan}
    (admit : Ranked.gate a.setup.img = true) (budgets : a.setup.operands = some plan)
    (ref : Ranked.Reference a.setup.img a.command.portal.core.relation plan w)
    (depth : Ranked.needed plan.ranks (a.reached w) < a.depth)
    (rest : remaining a w) : ExactChildren a w :=
  fun _ mem direct => observed_child a w admit budgets ref depth rest mem direct

variable (a : ClosedRegistry.Invocation) (w : World)

theorem observed_outside (n : String) (vs : List Val) (s : Store)
    (ok : a.command.portal.core.policy.outside n = true) :
    (evaluator (a.rooted w)).call n vs s = w.call n vs s := by
  rw [← a.outside_eq w _ _ _ ok]
  have closed : a.command.portal.core.policy.wrapper n = false := by
    cases a.command.portal <;> rfl
  let cfg := (a.rooted w).setup
  let c := a.command.portal.core
  have same : (machine cfg).base c = cfg.base c := by unfold c; cases a.command.portal <;> rfl
  change ((machine cfg).eval a.depth c).call n vs s = (cfg.machine.eval a.depth c).call n vs s
  change c.policy.outside n = true at ok
  change c.policy.wrapper n = false at closed
  cases a.depth <;> simp only [ClosedRegistry.Machine.eval,unchanged_policy,Setup.machine,
    same,closed,ok,Bool.false_eq_true,↓reduceIte]

def Agrees {α : Type} (obs : Store → α) (answer : α) : Prop :=
  (∃ out, Trace (a.rooted w) plain plainBox a.top.initial out ∧ obs out = answer) ∧
  ∀ {State Ref : Type} {m : Memory State Ref} {box : BoxAccess m}, E4V m →
    ∀ {x y : State}, m.view x = a.top.initial → Trace (a.rooted w) m box x y →
      obs (m.view y) = answer ∧ allowed [] (m.history y) = true ∧
        (∀ b c i, m.occupies y b i → m.occupies y c i → b = c)

theorem from_success (tags : a.command.tags w) (children : ExactChildren a w)
    {t : Store} (ran : a.reference w = some t) : execute (a.rooted w).setup a.depth a.core = some t := by
  change run w a.command.portal.code a.setup.fuel 0 a.core.initial = some t at ran
  obtain ⟨cs,recorded,answers⟩ := runCalls_exists ran
  have back : SameOps w (evaluator (a.rooted w)) := by
    unfold SameOps evaluator ClosedRegistry.Invocation.rooted
    cases a.depth <;> cases a.command.portal <;> exact ⟨rfl,rfl⟩
  change run (evaluator (a.rooted w)) a.command.portal.code a.setup.fuel 0 a.core.initial = some t
  apply back.replay recorded
  intro r member
  have exactOld := answers r member
  rcases a.reached_boundary w tags recorded member exactOld with direct|outside
  · exact children r (by simpa only [ClosedRegistry.Invocation.reached,recorded,Option.map_some,Option.getD_some] using member) direct
  · unfold CallRecord.Exact
    rw [observed_outside a w _ _ _ outside]
    exact exactOld

theorem agree_public {α : Type} (obs : Store → α) (answer : α)
    (preserve : ∀ t, obs (a.command.returned a.seed a.config t) = obs t)
    (gate : a.checked = true) (tags : a.command.tags w) (children : ExactChildren a w)
    (ran : (a.reference w).map obs = some answer) : Agrees a w obs answer := by
  obtain ⟨t,run,eq⟩ := Option.map_eq_some_iff.mp ran
  have success := from_success a w tags children run
  refine ⟨⟨_,(plain_iff (a := a.rooted w) gate _).mpr ⟨t,success,rfl⟩,(preserve t).trans eq⟩,?_⟩
  intro S R m box mem x y start trace
  obtain ⟨⟨v,done,_,ret⟩,rest⟩ := physical (a := a.rooted w) mem gate start trace
  have unique := Option.some.inj (done.symm.trans success)
  subst v
  exact ⟨(congrArg obs ret).trans ((preserve t).trans eq),rest⟩

variable (cfg : Setup) (d : Nat) (s : Store) (config : Val)

theorem empty_public (p : String)
    (old : emptyPublicGate cfg.img = true)
    (gate : (ClosedRegistry.Invocation.mk cfg d s config (.empty p)).checked = true)
    (children : ExactChildren (ClosedRegistry.Invocation.mk cfg d s config (.empty p)) w)
    {answer} (ran : runEmptyPublic cfg.img w s (.str p) config cfg.fuel = some answer) :
    Agrees (ClosedRegistry.Invocation.mk cfg d s config (.empty p)) w RelationDispatch.observe answer := by
  rw [runEmptyPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate trivial children ran

theorem overlap_public (l r : String)
    (old : binaryPublicGate cfg.img = true) (tags : w.tagNumber = RelationFrontend.tagNumber)
    (gate : (ClosedRegistry.Invocation.mk cfg d s config (.overlap l r)).checked = true)
    (children : ExactChildren (ClosedRegistry.Invocation.mk cfg d s config (.overlap l r)) w)
    {answer} (ran : runBinaryPublic cfg.img w s (.node "Overlap" []) (.str l) (.str r) config cfg.fuel = some answer) :
    Agrees (ClosedRegistry.Invocation.mk cfg d s config (.overlap l r)) w RelationDispatch.observe answer := by
  rw [runBinaryPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate tags children ran

theorem includes_public (l r : String)
    (old : binaryPublicGate cfg.img = true) (tags : w.tagNumber = RelationFrontend.tagNumber)
    (gate : (ClosedRegistry.Invocation.mk cfg d s config (.inclusion l r)).checked = true)
    (children : ExactChildren (ClosedRegistry.Invocation.mk cfg d s config (.inclusion l r)) w)
    {answer} (ran : runBinaryPublic cfg.img w s (.node "Includes" []) (.str l) (.str r) config cfg.fuel = some answer) :
    Agrees (ClosedRegistry.Invocation.mk cfg d s config (.inclusion l r)) w RelationDispatch.observe answer := by
  rw [runBinaryPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate tags children ran

theorem equivalent_public (l r : String)
    (old : binaryPublicGate cfg.img = true) (tags : w.tagNumber = RelationFrontend.tagNumber)
    (gate : (ClosedRegistry.Invocation.mk cfg d s config (.equivalence l r)).checked = true)
    (children : ExactChildren (ClosedRegistry.Invocation.mk cfg d s config (.equivalence l r)) w)
    {answer} (ran : runBinaryPublic cfg.img w s (.node "Equivalent" []) (.str l) (.str r) config cfg.fuel = some answer) :
    Agrees (ClosedRegistry.Invocation.mk cfg d s config (.equivalence l r)) w RelationDispatch.observe answer := by
  rw [runBinaryPublic_exact old] at ran
  exact agree_public _ _ _ _ (fun _ => rfl) gate tags children ran

end RegexRel.OneReader.LiveRelation
