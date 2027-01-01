import RegexRel.OneReader.ClosedTransferPlain
import RegexRel.OneReader.ClosedDirectRelationSize

/-! Four root operations can be discharged at every reached call. The
bound is computed from the operand budgets in the finite execution. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory MatchSizeBuilderCalls
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

namespace Ranked

def handled (n : String) :=
  n == ErrorLeaf.kind.name || n == ErrorLeaf.into.name || n == sizeName || n == Budget.name

def bound (ranks : SizeBudgets) (r : CallRecord) : Nat :=
  if r.name = sizeName then
    match r.args with
    | [.ref i [],.nat _] => (ranks i).getD 0 + 1
    | _ => 0
  else 0

def needed (ranks : SizeBudgets) (calls : List CallRecord) :=
  (calls.map (bound ranks)).foldr Nat.max 2

theorem enough {ranks : SizeBudgets} {calls : List CallRecord} {r : CallRecord} (atCall : r ∈ calls) :
    bound ranks r ≤ needed ranks calls := by
  induction calls with
  | nil => contradiction
  | cons c cs ih =>
    change bound ranks r ≤ max (bound ranks c) (needed ranks cs)
    rcases List.mem_cons.mp atCall with rfl|rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

theorem minimum (ranks : SizeBudgets) (calls : List CallRecord) : 2 ≤ needed ranks calls := by
  induction calls with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.le_trans ih (Nat.le_max_right (bound ranks c) (needed ranks cs))

theorem picked_bound {img ranks i f} {r : CallRecord} (name : r.name = sizeName)
    (pick : selectSize img ranks r.args r.caller = some (i,f)) : i+1 ≤ bound ranks r := by
  unfold selectSize at pick
  split at pick
  · rename_i owner cap shape
    simp only [Bind.bind,Option.bind_eq_some_iff] at pick
    obtain ⟨rank,budget,_,_,same⟩ := pick
    have eq : rank = i := (Prod.mk.inj (Option.some.inj same)).1
    simp [bound,name,shape,budget,eq]
  · contradiction

end Ranked

theorem Setup.core_call (cfg : Setup) (p : Portal) {n : String}
    (direct : p.core.policy.child n = true) (d : Nat) (vs : List Val) (s : Store) :
    (cfg.machine.eval (d+1) p.core).call n vs s =
    (cfg.pickRoot p.core n vs s).bind fun (f,c) => f.invoke (fun _ => cfg.machine.eval d c) := by
  have outside : p.core.policy.outside n = false := by
    have first := (Bool.and_eq_true_iff.mp direct).1
    simp [Policy.outside,Policy.first,first]
  have noWrap := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp direct).2
  have picked : cfg.pick p.core n vs s = cfg.pickRoot p.core n vs s := by cases p <;> rfl
  rw [Machine.eval]
  simp only [Setup.machine,Machine.invoke,Machine.select,direct,outside,noWrap,
    Bool.false_eq_true,↓reduceIte,picked]

theorem Setup.error_call (cfg : Setup) (p : Portal) (e : ErrorLeaf)
    (direct : p.core.policy.child e.name = true) (d : Nat) (vs : List Val) (s : Store) :
    (cfg.machine.eval (d+1) p.core).call e.name vs s =
    (ErrorLeaf.select cfg.img p.core.relation vs s e).bind (ErrorLeaf.invoke e) := by
  rw [cfg.core_call p direct]
  have picked : cfg.pickRoot p.core e.name vs s =
      (ErrorLeaf.select cfg.img p.core.relation vs s e).map fun f => (f,Place.leaf e) := by
    cases e <;> rfl
  rw [picked]
  cases chosen : ErrorLeaf.select cfg.img p.core.relation vs s e with
  | none => rfl
  | some f => simp only [Option.map_some,Option.bind_some,Setup.leaf_eval,ErrorLeaf.invoke]

theorem Setup.size_call (cfg : Setup) (p : Portal) (ranks : SizeBudgets)
    (admit : Ranked.gate cfg.img = true) (budgets : cfg.sizeBudgets = some ranks)
    (d : Nat) (vs : List Val) (s : Store) (i : Nat) (f : Frame)
    (direct : p.core.policy.child Ranked.sizeName = true)
    (sel : Ranked.selectSize cfg.img ranks vs s = some (i,f)) (depth : i+1 ≤ d)
    {out t} (checked : CheckedSizeAnswer cfg.img i f out t) :
    (cfg.machine.eval (d+1) p.core).call Ranked.sizeName vs s = some (out,t) := by
  rw [cfg.core_call p direct]
  have picked : cfg.pickRoot p.core Ranked.sizeName vs s = some (f,.size (i+1)) := by
    have notKind : Ranked.sizeName ≠ ErrorLeaf.kind.name := by decide
    have notInto : Ranked.sizeName ≠ ErrorLeaf.into.name := by decide
    have notBudget : Ranked.sizeName ≠ Budget.name := by decide
    simp [pickRoot,notKind,notInto,notBudget,budgets,admit,sel]
  rw [picked]
  simp only [Option.bind_some,cfg.size_eval d _ depth,Frame.invoke]
  have invoked := checked.invoked
  rw [Frame.invoke,checked.callee] at invoked
  exact invoked

theorem Setup.budget_call (cfg : Setup) (p : Portal) (plan : OperandPlan)
    (budgets : cfg.operands = some plan) (d : Nat) (vs : List Val) (s : Store)
    (direct : p.core.policy.child Budget.name = true) (enough : 2 ≤ d) :
    (cfg.machine.eval (d+1) p.core).call Budget.name vs s =
      (Budget.select cfg.img plan.config plan.form p.core.relation vs s).bind (Budget.execute cfg.img) := by
  rw [cfg.core_call p direct]
  have picked : cfg.pickRoot p.core Budget.name vs s =
      (Budget.select cfg.img plan.config plan.form p.core.relation vs s).map fun f => (f,Place.budget 2) := by
    have notKind : Budget.name ≠ ErrorLeaf.kind.name := by decide
    have notInto : Budget.name ≠ ErrorLeaf.into.name := by decide
    simp [pickRoot,notKind,notInto,budgets]
  rw [picked]
  cases chosen : Budget.select cfg.img plan.config plan.form p.core.relation vs s with
  | none => rfl
  | some f => simp only [Option.map_some,Option.bind_some,cfg.budget_eval d enough,Budget.execute]

namespace Invocation
variable (a : Invocation) (w : World)

def remaining : Prop :=
  ∀ r ∈ a.reached w, a.command.portal.core.policy.child r.name = true →
    Ranked.handled r.name = false → r.Exact (a.rooted w).evaluator

theorem recorded {r : CallRecord} (mem : r ∈ a.reached w) : r.Exact w := by
  unfold reached at mem
  cases ran : runCalls w a.command.portal.code a.setup.fuel 0 a.core.initial with
  | none => simp [ran] at mem
  | some p =>
    obtain ⟨t,cs⟩ := p
    exact runCalls_exact ran r (by simpa only [ran,Option.map_some,Option.getD_some] using mem)

end Invocation

/-- This interface is discharged for each canonical reference below the
public boundary. No externally supplied first-party answer is allowed. -/
structure Ranked.Reference (img : Array String) (relation : Bool) (plan : OperandPlan)
    (w : World) : Prop where
  budget : ∀ args s, w.call Budget.name args s =
    (Budget.select img plan.config plan.form relation args s).bind (Budget.execute img)
  leaf : ∀ e : ErrorLeaf, ∀ args s, w.call e.name args s =
    (ErrorLeaf.select img relation args s e).bind (ErrorLeaf.invoke e)
  size : ∀ {args s out t}, w.call Ranked.sizeName args s = some (out,t) →
    ∃ i f, Ranked.selectSize img plan.ranks args s = some (i,f) ∧ CheckedSizeAnswer img i f out t

namespace Invocation
variable (a : Invocation) (w : World)

theorem remaining_of_complete (all : a.completeOnChildren w) : a.remaining w :=
  fun r mem direct _ => all r mem direct

theorem handled_exact {plan : OperandPlan}
    (admit : Ranked.gate a.setup.img = true) (budgets : a.setup.operands = some plan)
    (ref : Ranked.Reference a.setup.img a.command.portal.core.relation plan w)
    (depth : Ranked.needed plan.ranks (a.reached w) < a.depth)
    {r : CallRecord} (mem : r ∈ a.reached w)
    (direct : a.command.portal.core.policy.child r.name = true) (covered : Ranked.handled r.name = true) :
    r.Exact (a.rooted w).evaluator := by
  have old := a.recorded w mem
  let cfg := (a.rooted w).setup
  have sameImg : cfg.img = a.setup.img := rfl
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show a.depth ≠ 0 from by omega)
  let ranks := plan.ranks
  have minimum := Ranked.minimum plan.ranks (a.reached w)
  have enough : Ranked.bound plan.ranks r ≤ d := by
    have bound := Ranked.enough (ranks := plan.ranks) mem
    omega
  have byLeaf : ∀ e : ErrorLeaf, r.name = e.name → r.Exact (a.rooted w).evaluator := by
    intro e eq
    unfold CallRecord.Exact at old ⊢
    rw [eq] at old direct
    rw [ref.leaf] at old
    change (cfg.machine.eval a.depth a.command.portal.core).call _ _ _ = _
    rw [hd,eq,cfg.error_call _ e direct]
    exact old
  simp only [Ranked.handled,Bool.or_eq_true,beq_iff_eq] at covered
  rcases covered with ((kind|into)|size)|budget
  · exact byLeaf .kind kind
  · exact byLeaf .into into
  · unfold CallRecord.Exact at old ⊢
    rw [size] at old direct
    obtain ⟨i,f,chosen,checked⟩ := ref.size old
    have fits := Nat.le_trans (Ranked.picked_bound (r := r) size chosen) enough
    change (cfg.machine.eval a.depth a.command.portal.core).call _ _ _ = _
    rw [hd,size]
    have rankEq : cfg.sizeBudgets = some ranks := by
      change a.setup.operands.map OperandPlan.ranks = _
      rw [budgets]
      rfl
    exact cfg.size_call _ ranks admit rankEq d r.args r.caller i f direct chosen fits checked
  · unfold CallRecord.Exact at old ⊢
    rw [budget] at old direct
    rw [ref.budget] at old
    change (cfg.machine.eval a.depth a.command.portal.core).call _ _ _ = _
    rw [hd,budget,cfg.budget_call _ plan budgets _ _ _ direct (by omega)]
    exact old

theorem complete_of_remaining {plan : OperandPlan}
    (admit : Ranked.gate a.setup.img = true) (budgets : a.setup.operands = some plan)
    (ref : Ranked.Reference a.setup.img a.command.portal.core.relation plan w)
    (depth : Ranked.needed plan.ranks (a.reached w) < a.depth)
    (rest : a.remaining w) : a.completeOnChildren w := by
  intro r mem direct
  by_cases covered : Ranked.handled r.name = true
  · exact a.handled_exact w admit budgets ref depth mem direct covered
  · exact rest r mem direct (Bool.eq_false_iff.mpr covered)

end Invocation

end RegexRel.OneReader.ClosedRegistry
