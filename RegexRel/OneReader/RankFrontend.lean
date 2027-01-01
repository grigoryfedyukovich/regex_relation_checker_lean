import RegexRel.OneReader.RankMatch
import RegexRel.OneReader.RankValidator

/-! Rank selection for the shared relation frontend. Slots come from the
actual operand plan. A single-operand plan and both sides of a product use
the same selection proof. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
set_option maxHeartbeats 7500000
set_option maxRecDepth 28000

def frontendOperands (cfg : NativeConfig) (form : ConfigForm) (p : RelationFrontend.FrontendPlan) :
    OperandPlan := ⟨fun i => (p.operand i).map (·.size),cfg,form⟩

theorem frontend_ranked (base : World) (img : Array String) (cfg : NativeConfig)
    (form : ConfigForm) (plan : RelationFrontend.FrontendPlan) (parse build : Nat)
    (gate : Ranked.ready img = true)
    (leaf : ∀ e : ErrorLeaf, ∀ args s,
      base.call e.name args s = ErrorLeaf.reference img true args s e) :
    Ranked.Reference img true (frontendOperands cfg form plan)
      (RelationFrontend.world base img cfg form plan parse build) := by
  have ok := (Bool.and_eq_true_iff.mp gate).1
  have top := (Bool.and_eq_true_iff.mp gate).2
  have leaves := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have counter := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have entry := (Bool.and_eq_true_iff.mp ok).2
  constructor
  · intro args s
    simp only [Budget.select,frontendOperands,↓reduceIte]
    split
    · exact (Budget.exact_frame _ _ _ _ _ _ top).symm
    · simp only [RelationFrontend.world,Budget.name]
      rfl
  · intro e args s
    rw [← ErrorLeaf.realizes leaves]
    have route : (RelationFrontend.world base img cfg form plan parse build).call e.name args s =
        base.call e.name args s := by cases e <;> rfl
    exact route.trans (leaf e args s)
  · intro args s out t ran
    obtain ⟨i,f,pick,answer⟩ := RelationFrontend.relationSize_answered
      base img cfg form plan parse build counter entry (args := args) (s := s) (out := out) (t := t) ran
    refine ⟨i,f,?_,answer⟩
    unfold RelationFrontend.selectRelationSize at pick
    split at pick
    · rename_i owner cap
      simp only [Bind.bind,Option.bind_eq_some_iff] at pick
      obtain ⟨fuel,budget,g,chosen,same⟩ := pick
      cases Option.some.inj same
      simp [Ranked.selectSize,frontendOperands,budget,chosen,Bind.bind]
    · contradiction

end RegexRel.OneReader.ClosedRegistry
