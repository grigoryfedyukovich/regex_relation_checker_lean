import RegexRel.OneReader.RankObserved

/-! Every reached operation covered by the ranked model keeps its exact
return and whole caller store with the relation journals enabled. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry ValueMemory
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

theorem ranked_disjoint {n : String} (yes : Ranked.handled n = true) :
    LiveRelationJournal.kind n = none := by
  simp only [Ranked.handled,Bool.or_eq_true,beq_iff_eq] at yes
  rcases yes with ((rfl|rfl)|rfl)|rfl <;> rfl

theorem observed_core (cfg : Setup) (p : Portal) {n : String}
    (direct : p.core.policy.child n = true) (yes : Ranked.handled n = true)
    (d : Nat) (vs : List Val) (s : Store) :
    ((machine cfg).eval (d+1) p.core).call n vs s =
      (cfg.pickRoot p.core n vs s).bind fun (f,c) => f.invoke (fun _ => (machine cfg).eval d c) := by
  have outside : p.core.policy.outside n = false := by
    have first := (Bool.and_eq_true_iff.mp direct).1
    simp [Policy.outside,Policy.first,first]
  have noWrap := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp direct).2
  have picked : (machine cfg).pick p.core n vs s = cfg.pickRoot p.core n vs s := by
    rw [unobserved_pick (ranked_disjoint yes)]
    cases p <;> rfl
  rw [ClosedRegistry.Machine.eval]
  simp only [ClosedRegistry.Machine.invoke,ClosedRegistry.Machine.select,picked,
    unchanged_policy,Setup.machine,direct,outside,noWrap,Bool.false_eq_true,↓reduceIte]

theorem selected_world (cfg : Setup) (p : Portal) {n : String} {plan : OperandPlan}
    (budgets : cfg.operands = some plan) (yes : Ranked.handled n = true)
    (d : Nat) {vs : List Val} {s : Store} {f c}
    (chosen : cfg.pickRoot p.core n vs s = some (f,c)) :
    (machine cfg).eval d c = cfg.machine.eval d c := by
  simp only [Setup.pickRoot,budgets,Setup.sizeBudgets,Option.map_some] at chosen
  split at chosen
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp chosen
    cases eq
    cases d <;> rfl
  split at chosen
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp chosen
    cases eq
    cases d <;> rfl
  split at chosen
  · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp chosen
    cases eq
    exact same_subtree (budget_embedded cfg) cfg.budgetEmbedded d 2
  split at chosen
  · split at chosen
    · obtain ⟨⟨rank,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp chosen
      cases eq
      exact same_subtree (size_embedded cfg) cfg.embedded d (rank+1)
    · contradiction
  · simp only [Ranked.handled,Bool.or_eq_true,beq_iff_eq] at yes
    rcases yes with ((h|h)|h)|h <;> contradiction

theorem observed_exact (cfg : Setup) (p : Portal) {n : String} {plan : OperandPlan}
    (budgets : cfg.operands = some plan) (direct : p.core.policy.child n = true)
    (yes : Ranked.handled n = true) (d : Nat) (vs : List Val) (s : Store) :
    ((machine cfg).eval (d+1) p.core).call n vs s =
      (cfg.machine.eval (d+1) p.core).call n vs s := by
  rw [observed_core cfg p direct yes, cfg.core_call p direct]
  cases chosen : cfg.pickRoot p.core n vs s with
  | none => rfl
  | some pair =>
    obtain ⟨f,c⟩ := pair
    simp only [Option.bind_some,selected_world cfg p budgets yes d chosen]

def evaluator (a : ClosedRegistry.Invocation) := (machine a.setup).eval a.depth a.command.portal.core

def remaining (a : ClosedRegistry.Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, a.command.portal.core.policy.child r.name = true →
    Ranked.handled r.name = false → r.Exact (evaluator (a.rooted w))

theorem observed_child (a : ClosedRegistry.Invocation) (w : World) {plan : OperandPlan}
    (admit : Ranked.gate a.setup.img = true) (budgets : a.setup.operands = some plan)
    (ref : Ranked.Reference a.setup.img a.command.portal.core.relation plan w)
    (depth : Ranked.needed plan.ranks (a.reached w) < a.depth)
    (rest : remaining a w) {r : CallRecord} (mem : r ∈ a.reached w)
    (direct : a.command.portal.core.policy.child r.name = true) :
    r.Exact (evaluator (a.rooted w)) := by
  by_cases yes : Ranked.handled r.name = true
  · have h := a.handled_exact w admit budgets ref depth mem direct yes
    obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show a.depth ≠ 0 from by omega)
    let cfg := (a.rooted w).setup
    change ((machine cfg).eval a.depth a.command.portal.core).call r.name r.args r.caller = _
    change (cfg.machine.eval a.depth a.command.portal.core).call r.name r.args r.caller = _ at h
    rw [eq] at h ⊢
    rw [observed_exact cfg a.command.portal (plan := plan) budgets direct yes]
    exact h
  · exact rest r mem direct (Bool.eq_false_iff.mpr yes)

end RegexRel.OneReader.LiveRelation
