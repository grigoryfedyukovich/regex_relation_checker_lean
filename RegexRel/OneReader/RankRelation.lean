import RegexRel.OneReader.RankJoined
import RegexRel.OneReader.RankFrontend
import RegexRel.OneReader.RankValidator
import RegexRel.OneReader.RankLivePublic
import RegexRel.OneReader.RankMatch
import RegexRel.OneReader.ClosedCanonicalRelation

/-! A single operand lookup covers Empty and both operands of all
three binary relation commands. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory RelationDispatch
open MatchRelA4BaseReport (Value invocationRuntime)
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open RustSearchMachine (ProductQuery)
open RelationValidatorCaller (minimalBase)
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000

def relationPlan (cfg : NativeConfig) (form : ConfigForm) (plan : CanonicalRelationPlan) : OperandPlan :=
  frontendOperands cfg form plan.frontend

theorem relation_ranked (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (enc : Value → Val) (receipts : CanonicalRelationReceipts) (elapsed : Nat)
    (plan : CanonicalRelationPlan) (gate : Ranked.ready img = true) :
    Ranked.Reference img true (relationPlan cfg form plan)
      (relationReference img cfg form enc receipts elapsed plan) := by
  unfold relationReference
  rw [canonical_world_parse_refusal]
  unfold parseRefusalWorld
  apply frontend_ranked _ _ _ _ _ _ _ gate
  intro e args s
  cases e <;> simp only [ErrorLeaf.reference,↓reduceIte] <;> split
  all_goals first | rfl | simp only [parseRefusalBase,ErrorLeaf.name]

theorem relation_validator_source (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (enc : Value → Val) (receipts : CanonicalRelationReceipts) (elapsed : Nat)
    (plan : CanonicalRelationPlan) :
    LiveRelation.ValidatorSource img (relationReference img cfg form enc receipts elapsed plan) := by
  unfold relationReference canonicalRelationWorld
  exact LiveRelation.joined_validators _ _ _ _ _ _ _ _ _ _ _ _ _

theorem ranked_empty {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (ready : Ranked.ready img = true) (validators : LiveRelation.validatorGate pin img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : canonicalEmptyExecutionGate img = true) (typed : Portal.empty.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (pattern : String) (member : pattern ∈ texts) (form : ConfigForm) (s : Store)
    (enc : Value → Val) (absent : enc .absent = .node "None" [])
    (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str))
    (receipts : CanonicalRelationReceipts) (valid : receipts.Valid)
    (extra parse build elapsed : Nat) (width : receipts.Width parse build elapsed) :
    let r := invocationRuntime cfg.settings .automata .forward
    let svc := receipts.services cfg
    ∃ plan fuel obs, EmptyPublicSpec cfg r enc svc parse build elapsed s pattern obs ∧
      ∀ (k d : Nat) (services : Services),
        let operands := relationPlan cfg form plan
        let base := Invocation.mk ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ d (refusalSeed s) (form.packet cfg) (.empty pattern)
        let w := relationReference img cfg form enc receipts elapsed plan
        let a := base.withRoom operands.ranks w
        a.accept cli candidate = true ∧
        (LiveRelation.pending a w → LiveRelation.Agrees a w RelationDispatch.observe obs) := by
  obtain ⟨plan,fuel,obs,spec,ran⟩ := canonical_native_empty_complete gate texts scope pattern
    member form s enc absent strings receipts valid extra parse build elapsed width
  refine ⟨plan,fuel,obs,spec,?_⟩
  intro k d services
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,typed⟩,?_⟩
  intro rest
  let operands := relationPlan cfg form plan
  let base := Invocation.mk ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ d (refusalSeed s) (form.packet cfg) (.empty pattern)
  let rootWorld := relationReference img cfg form enc receipts elapsed plan
  let call := base.withRoom operands.ranks rootWorld
  have packet := relation_ranked img cfg form enc receipts elapsed plan ready
  have depth := base.withRoom_enough operands.ranks rootWorld
  have ordinary := LiveRelation.remaining_of_pending call rootWorld validators services rfl
    (relation_validator_source img cfg form enc receipts elapsed plan)
    (show 4 ≤ fuel+(k+4) by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) depth) rest
  have children := LiveRelation.complete_of_remaining call rootWorld (Bool.and_eq_true_iff.mp ready).1
    (plan := operands) rfl packet depth ordinary
  have success := ran (k+4)
  rw [qualifiedCanonicalEmpty_exact gate] at success
  exact LiveRelation.empty_public (relationReference img cfg form enc receipts elapsed plan)
    ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ call.depth (refusalSeed s) (form.packet cfg) pattern
    (canonicalEmptyExecutionChecks gate).publicEntry typed children success

theorem ranked_binary {img : Array String} {cfg : NativeConfig}
    (pin cli candidate : Array String)
    (ready : Ranked.ready img = true) (validators : LiveRelation.validatorGate pin img = true)
    (checked : ClosedImage.checkedPair pin cli img candidate = true)
    (gate : canonicalBinaryExecutionGate img = true) (typed : Portal.binary.checked img = true)
    (texts : List String) (scope : SourceMatch.Scope.Canonical cfg texts)
    (q : ProductQuery) (left right : String) (lm : left ∈ texts) (rm : right ∈ texts)
    (form : ConfigForm) (s : Store)
    (enc : Value → Val) (absent : enc .absent = .node "None" [])
    (strings : ∀ xs, enc (.strings xs) = .node "slice" (xs.map Val.str))
    (receipts : CanonicalRelationReceipts) (valid : receipts.Valid)
    (lextra rextra parse build elapsed : Nat) (width : receipts.Width parse build elapsed) :
    let r := invocationRuntime cfg.settings .automata .forward
    let svc := receipts.services cfg
    ∃ plan fuel obs, BinaryPublicSpec cfg r enc svc parse build elapsed s q left right obs ∧
      ∀ (k d : Nat) (services : Services),
        let operands := relationPlan cfg form plan
        let base := Invocation.mk ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ d (refusalSeed s) (form.packet cfg)
          (productCommand left right q)
        let w := relationReference img cfg form enc receipts elapsed plan
        let a := base.withRoom operands.ranks w
        a.accept cli candidate = true ∧
        (LiveRelation.pending a w → LiveRelation.Agrees a w RelationDispatch.observe obs) := by
  obtain ⟨plan,fuel,obs,spec,ran⟩ := canonical_native_binary_complete gate texts scope q left
    right lm rm form s enc absent strings receipts valid lextra rextra parse build elapsed width
  refine ⟨plan,fuel,obs,spec,?_⟩
  intro k d services
  have proof : (productCommand left right q).portal.checked img = true := by cases q <;> exact typed
  refine ⟨Bool.and_eq_true_iff.mpr ⟨checked,proof⟩,?_⟩
  intro rest
  let operands := relationPlan cfg form plan
  let base := Invocation.mk ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ d (refusalSeed s) (form.packet cfg)
          (productCommand left right q)
  let rootWorld := relationReference img cfg form enc receipts elapsed plan
  let call := base.withRoom operands.ranks rootWorld
  have routed : call.command.portal.core.relation = true := by
    change (productCommand left right q).portal.core.relation = true
    cases q <;> rfl
  have packet : Ranked.Reference img call.command.portal.core.relation operands rootWorld := by
    rw [routed]
    exact relation_ranked img cfg form enc receipts elapsed plan ready
  have depth := base.withRoom_enough operands.ranks rootWorld
  have ordinary := LiveRelation.remaining_of_pending call rootWorld validators services rfl
    (relation_validator_source img cfg form enc receipts elapsed plan)
    (show 4 ≤ fuel+(k+4) by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) depth) rest
  have children := LiveRelation.complete_of_remaining call rootWorld (Bool.and_eq_true_iff.mp ready).1
    (plan := operands) rfl packet depth ordinary
  have success := ran (k+4)
  rw [qualifiedCanonicalBinary_exact gate] at success
  let w := relationReference img cfg form enc receipts elapsed plan
  have tags : w.tagNumber = RelationFrontend.tagNumber := rfl
  have old := (canonicalBinaryExecutionChecks gate).publicEntry
  cases q with
  | overlap =>
    exact LiveRelation.overlap_public w ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ call.depth (refusalSeed s)
      (form.packet cfg) left right old tags typed children success
  | inclusion =>
    exact LiveRelation.includes_public w ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ call.depth (refusalSeed s)
      (form.packet cfg) left right old tags typed children success
  | equivalence =>
    exact LiveRelation.equivalent_public w ⟨pin,img,fuel+(k+4),LiveRelation.validationServices services,some operands⟩ call.depth (refusalSeed s)
      (form.packet cfg) left right old tags typed children success

end RegexRel.OneReader.ClosedRegistry
