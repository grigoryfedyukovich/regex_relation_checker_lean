import RegexRel.OneReader.LiveRelationMachine
import RegexRel.OneReader.RankEval

/-! The relation journal observer only applies to the search, report and
validation routes. The two ranked programs keep their entire subtrees and
external operations, at every depth including insufficient depth. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry ValueMemory
open private RemainingBudget.configCloneName RemainingBudget.alphabetCloneName from RegexRel.OneReader.RemainingBudget
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

theorem size_disjoint {n : String} (child : ((SizeRec.sizeLayout #[]).policy 0).child n = true) :
    LiveRelationJournal.kind n = none := by
  unfold LiveRelationJournal.kind
  split <;> first | rfl | exact absurd child (by decide)

theorem budget_disjoint {n : String} {i : Nat} (child : (Budget.policy i).child n = true) :
    LiveRelationJournal.kind n = none := by
  unfold Budget.policy at child
  split at child
  · have eq : n = RemainingBudget.configCloneName :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp child).1
    rw [eq]
    decide
  · have eq : n = RemainingBudget.alphabetCloneName :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp child).1
    rw [eq]
    decide
  · contradiction

private theorem observes_only {cfg : Setup} {p : ClosedRegistry.Place} {n : String}
    {vs : List Val} {s : Store}
    (disjoint : (∃ f, cfg.machine.pick p n vs s = some f) → LiveRelationJournal.kind n = none) :
    (machine cfg).pick p n vs s = cfg.machine.pick p n vs s := by
  by_cases yes : ∃ f, cfg.machine.pick p n vs s = some f
  · exact unobserved_pick (disjoint yes)
  · have denied : cfg.machine.pick p n vs s = none := by
      cases pick : cfg.machine.pick p n vs s with
      | some f => exact False.elim (yes ⟨f,pick⟩)
      | none => rfl
    simp only [machine,denied,Option.bind_none]

theorem size_embedded (cfg : Setup) :
    Embedded (SizeRec.sizeLayout cfg.img) (machine cfg) ClosedRegistry.Place.size := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro i
  funext n vs s
  apply observes_only (cfg := cfg) (p := .size i)
  rintro ⟨pair,hit⟩
  rw [cfg.embedded.child] at hit
  obtain ⟨f,selected,_⟩ := Option.map_eq_some_iff.mp hit
  exact size_disjoint ((SizeRec.sizeLayout cfg.img).selected_spec selected).1

theorem budget_embedded (cfg : Setup) :
    Embedded (Budget.layout cfg.img) (machine cfg) ClosedRegistry.Place.budget := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro i
  funext n vs s
  apply observes_only (cfg := cfg) (p := .budget i)
  rintro ⟨pair,hit⟩
  rw [cfg.budgetEmbedded.child] at hit
  obtain ⟨f,selected,_⟩ := Option.map_eq_some_iff.mp hit
  exact budget_disjoint (i := i) ((Budget.layout cfg.img).selected_spec selected).1

theorem same_subtree {C : Type} {m q : ClosedRegistry.Machine C} {site : Nat → C}
    {layout : Layout} (h : Embedded layout m site) (k : Embedded layout q site) (d i : Nat) :
    m.eval d (site i) = q.eval d (site i) := by
  induction d generalizing i with
  | zero => simp only [ClosedRegistry.Machine.eval,h.policy,k.policy,h.base,k.base]
  | succ d ih =>
    have subeq : m.invoke (m.eval d) (site i) = q.invoke (q.eval d) (site i) := by
      funext n vs s
      unfold ClosedRegistry.Machine.invoke
      rw [h.select,k.select]
      unfold Layout.attach
      cases layout.selected i n vs s with
      | none => rfl
      | some f => simp only [Option.map_some,Option.bind_some,ih]
    simp only [ClosedRegistry.Machine.eval,ClosedRegistry.Machine.wrap,h.policy,k.policy,
      h.base,k.base,subeq,h.program,k.program]

end RegexRel.OneReader.LiveRelation
