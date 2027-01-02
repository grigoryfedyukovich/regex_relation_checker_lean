import RegexRel.OneReader.RouteLimit
import RegexRel.OneReader.RankFrontier
import RegexRel.OneReader.ClosedFive

/-! Connect the ordered path language to the concrete inventories used
by the public runner. Preserve both operands' parse and build packets. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RouteLanguage
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def Portal.triple : Portal → List String
  | .membership => matchTail
  | .empty => emptyTail
  | .binary => binaryTail

def Portal.twoOperands : Portal → Bool
  | .binary => true
  | _ => false

theorem Portal.decompose (p : Portal) : p.unresolved = common ++ p.triple := by
  cases p <;> rfl

theorem Portal.constrained (p : Portal) (w : World) (fuel : Nat) (s : Store) :
    let records := ((runCalls w p.code fuel 0 s).map Prod.snd).getD []
    valid p.twoOperands p.triple (names (common ++ p.triple) records) = true := by
  cases result : runCalls w p.code fuel 0 s with
  | none => cases p <;> decide
  | some pair =>
    obtain ⟨o,cs⟩ := pair
    cases p with
    | membership => exact match_limit (out := o) (cs := cs) result
    | empty => exact empty_limit (out := o) (cs := cs) result
    | binary => exact binary_limit (out := o) (cs := cs) result

namespace Invocation

def pathKind (a : Invocation) (w : World) : Branch :=
  classify (names a.command.portal.unresolved (a.reached w))

def pathCalls (a : Invocation) (w : World) : List String :=
  needed a.command.portal.triple (a.pathKind w)

theorem path_bounds (a : Invocation) (w : World) :
    (a.pathCalls w).Nodup ∧ (a.pathCalls w).length = bound (a.pathKind w) ∧
    (a.pathCalls w).length ≤ 5 := by
  have shape := valid_bounds (a.command.portal.constrained w a.setup.fuel a.core.initial)
  have upper : ∀ b, bound b ≤ 5 := by intro b; cases b <;> decide
  unfold pathCalls pathKind
  rw [Portal.decompose]
  exact ⟨shape.2.1,shape.2.2.1,Nat.le_trans shape.2.2.1.le (upper _)⟩

theorem by_path (a : Invocation) (w : World) (test : CallRecord → Prop) :
    (∀ r ∈ a.reached w, r.name ∈ a.command.portal.unresolved → test r) ↔
    (∀ r ∈ a.reached w, r.name ∈ a.pathCalls w → test r) := by
  unfold pathCalls pathKind
  rw [Portal.decompose]
  exact exact_on_branch (a.command.portal.constrained w a.setup.fuel a.core.initial) test

theorem remaining_by_path (a : Invocation) (w : World) :
    a.remaining w ↔ ∀ r ∈ a.reached w, r.name ∈ a.pathCalls w →
      r.Exact (a.rooted w).evaluator := (a.remaining_iff w).trans (a.by_path w _)

theorem pending_by_path (a : Invocation) (w : World) :
    LiveRelation.pending a w ↔ ∀ r ∈ a.reached w, r.name ∈ a.pathCalls w →
      ¬ LiveRelation.AbsentCall a r → r.Exact (LiveRelation.evaluator (a.rooted w)) :=
  (a.pending_iff w).trans (a.by_path w _)

theorem diagnostic_core (a : Invocation) (w : World) {plan : OperandPlan}
    (gate : Ranked.gate a.setup.img = true) (budgets : a.setup.operands = some plan)
    (ref : Ranked.Reference a.setup.img a.command.portal.core.relation plan w)
    (tags : a.command.tags w)
    (enough : Ranked.needed plan.ranks (a.reached w) < a.depth)
    (branch : a.pathKind w = .diagnostic)
    (parse : ∀ r ∈ a.reached w, r.name = "parse" → r.Exact (a.rooted w).evaluator)
    {child : Store} (ran : a.reference w = some child) :
    (a.rooted w).evalCore = some child := by
  have rest : a.remaining w := by
    apply (a.remaining_by_path w).mpr
    intro r m n
    exact parse r m (by simpa [pathCalls,branch,needed] using n)
  exact a.from_success w tags (a.complete_of_remaining w gate budgets ref enough rest) ran

end Invocation
end RegexRel.OneReader.ClosedRegistry
