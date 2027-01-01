import RegexRel.OneReader.RankAbsent
import RegexRel.OneReader.RankLivePublic

/-! No-witness validation is a decided case of the actual call, independent
of the query answer expected by the public specification. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry ValueMemory
open RustSearchMachine (ProductQuery)
set_option maxRecDepth 26000
set_option maxHeartbeats 7000000

/-- Supply the Option operation and discriminant on exactly the two
direct validator frames. All other services are unchanged. -/
def validationServices (e : Services) : Services where
  tag c n :=
    match c with
    | .direct "validate_empty_witness" | .direct "validate_binary_witness" =>
      if n == "None" then 0 else e.tag c n
    | _ => e.tag c n
  constant := e.constant
  external c n args s :=
    match c with
    | .direct "validate_empty_witness" | .direct "validate_binary_witness" =>
      if n.val == witnessBorrowName then optionWitnessAsMut args s else e.external c n args s
    | _ => e.external c n args s

def AbsentCall (a : ClosedRegistry.Invocation) (r : CallRecord) : Prop :=
  ∃ (v : Validator) (q : ProductQuery), a.command.portal.core = v.caller ∧
    r.name = v.name ∧ r.args = v.arguments q ∧
    sub (r.caller v.reportOwner) [5] = some (.node "None" [])

def pending (a : ClosedRegistry.Invocation) (w : World) : Prop :=
  ∀ r ∈ a.reached w, a.command.portal.core.policy.child r.name = true →
    Ranked.handled r.name = false → ¬ AbsentCall a r → r.Exact (evaluator (a.rooted w))

def ValidatorSource (img : Array String) (w : World) : Prop :=
  ∀ (v : Validator) (q : ProductQuery) (s : Store),
    ∃ base elapsed bf ef,
      w.call v.name (v.arguments q) s =
      (RelationValidatorCaller.install base img elapsed bf ef).call v.name (v.arguments q) s

theorem absent_exact (a : ClosedRegistry.Invocation) (w : World)
    (g : validatorGate a.setup.pin a.setup.img = true)
    (e : Services) (svc : a.setup.services = validationServices e)
    (source : ValidatorSource a.setup.img w) (fuel : 4 ≤ a.setup.fuel)
    (depth : 0 < a.depth) {r : CallRecord} (member : r ∈ a.reached w)
    (hit : AbsentCall a r) : r.Exact (evaluator (a.rooted w)) := by
  obtain ⟨v,q,site,name,args,absent⟩ := hit
  have ref := a.recorded w member
  obtain ⟨b,found,lowered,typed,arity,slots,check⟩ := v.admit g q
  obtain ⟨base,elapsed,bf,ef,old⟩ := source v q r.caller
  unfold CallRecord.Exact at ref
  rw [name,args,old] at ref
  have returned := v.absent_result q r.caller check absent ref
  obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt depth)
  let cfg := (a.rooted w).setup
  have tag : cfg.services.tag (.direct v.name) "None" = 0 := by
    change (a.setup.services.fromReference w).tag (.direct v.name) _ = _
    rw [svc]
    cases v <;> rfl
  have borrow : ∀ args s, cfg.services.external (.direct v.name)
      ⟨witnessBorrowName,witness_borrow_listed⟩ args s = optionWitnessAsMut args s := by
    intro vs s
    change (a.setup.services.fromReference w).external (.direct v.name) _ vs s = _
    rw [svc]
    cases v <;> rfl
  have selected := v.checked_absent_agrees cfg b r.caller base q elapsed d
    found lowered typed arity slots check fuel tag borrow absent
  have answered := v.absent_at_four (base := base) (elapsed := elapsed)
    (f := cfg.fuel) q r.caller check fuel absent
  change ((machine cfg).eval a.depth a.command.portal.core).call r.name r.args r.caller = _
  rw [eq,site,name,args,selected]
  exact answered.trans (congrArg some returned.symm)

theorem remaining_of_pending (a : ClosedRegistry.Invocation) (w : World)
    (g : validatorGate a.setup.pin a.setup.img = true)
    (e : Services) (svc : a.setup.services = validationServices e)
    (source : ValidatorSource a.setup.img w) (fuel : 4 ≤ a.setup.fuel)
    (depth : 0 < a.depth) (left : pending a w) : remaining a w := by
  intro r member direct other
  by_cases hit : AbsentCall a r
  · exact absent_exact a w g e svc source fuel depth member hit
  · exact left r member direct other hit

end RegexRel.OneReader.LiveRelation
