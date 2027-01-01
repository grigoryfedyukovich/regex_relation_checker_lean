import RegexRel.OneReader.LiveRelationValidatorGates
import RegexRel.OneReader.Link

/-! A successful historical validator call on an absent witness can be
recovered independently of both historical fuel limits. No result, log or
private store equality is supplied by the caller. -/
namespace RegexRel.OneReader.LiveRelation
open ClosedRegistry ClosedImage ValueMemory
open RustSearchMachine (ProductQuery)
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

private theorem unchanged (s : Store) (i : Nat) : s.set i (s i) = s := by
  funext j
  by_cases h : j = i <;> simp [Store.set,h]

private theorem more_empty {img elapsed report nfa f ans}
    (ok : RelationValidator.invokeEmpty img elapsed report nfa f = some ans) :
    RelationValidator.invokeEmpty img elapsed report nfa (f+4) = some ans := by
  unfold RelationValidator.invokeEmpty at ok ⊢
  simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok ⊢
  obtain ⟨u,h,code,c,t,ran,ret⟩ := ok
  exact ⟨u,h,code,c,t,run_add_fuel ran 4,ret⟩

private theorem more_binary {img elapsed report l r q f ans}
    (ok : RelationValidator.invokeBinary img elapsed report l r q f = some ans) :
    RelationValidator.invokeBinary img elapsed report l r q (f+4) = some ans := by
  unfold RelationValidator.invokeBinary at ok ⊢
  simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def] at ok ⊢
  obtain ⟨u,h,code,c,t,ran,ret⟩ := ok
  exact ⟨u,h,code,c,t,run_add_fuel ran 4,ret⟩

theorem Validator.absent_result (v : Validator) {base : World} {img : Array String}
    {elapsed bf ef : Nat} (q : ProductQuery) (s : Store)
    (check : v.historicalCheck img = true)
    (absent : sub (s v.reportOwner) [5] = some (.node "None" []))
    {out : Val × Store}
    (ran : (RelationValidatorCaller.install base img elapsed bf ef).call v.name (v.arguments q) s =
      some out) : out = (okValidation,s) := by
  cases v with
  | empty =>
    simp only [RelationValidatorCaller.install,Validator.name,Validator.arguments,Bind.bind,
      Option.bind_eq_some_iff] at ran
    obtain ⟨⟨a,b,c⟩,answer,ret⟩ := ran
    have more := more_empty answer
    rw [historical_empty_no_witness img elapsed ef (s 54) (s 36) check absent] at more
    cases Option.some.inj more
    simpa [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,
      unchanged] using (Option.some.inj ret).symm
  | binary =>
    simp only [RelationValidatorCaller.install,Validator.name,Validator.arguments,
      RelationValidator.queryModel_exact,Bind.bind,Option.bind_some,Option.bind_eq_some_iff] at ran
    obtain ⟨⟨a,b,c⟩,answer,ret⟩ := ran
    have more := more_binary answer
    rw [historical_binary_no_witness img elapsed bf (s 95) (s 74) (s 76) q check absent] at more
    cases Option.some.inj more
    simpa [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,
      unchanged] using (Option.some.inj ret).symm

theorem Validator.absent_at_four (v : Validator) {base : World} {img : Array String}
    {elapsed f : Nat} (q : ProductQuery) (s : Store)
    (check : v.historicalCheck img = true) (funded : 4 ≤ f)
    (absent : sub (s v.reportOwner) [5] = some (.node "None" [])) :
    (RelationValidatorCaller.install base img elapsed f f).call v.name (v.arguments q) s =
      some (okValidation,s) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le funded
  rw [Nat.add_comm 4]
  cases v with
  | empty =>
    change (RelationValidatorCaller.install base img elapsed (g+4) (g+4)).call
      "validate_empty_witness" [.ref 54 [],.ref 36 []] s = _
    rw [RelationValidatorCaller.reached_empty
      (historical_empty_no_witness img elapsed g _ _ check absent)]
    simp [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,unchanged]
  | binary =>
    change (RelationValidatorCaller.install base img elapsed (g+4) (g+4)).call
      "validate_binary_witness" [.ref 95 [],RelationValidator.queryValue q,.ref 74 [],.ref 76 []] s = _
    rw [RelationValidatorCaller.reached_binary
      (historical_binary_no_witness img elapsed g _ _ _ q check absent)]
    simp [RelationValidatorCaller.appendRetirement,MatchValidatorTail.appendRetirement,unchanged]

def Validator.gate (v : Validator) (pin img : Array String) : Bool :=
  match directBody pin img v.name with
  | none => false
  | some b => decide (ClosedStack.selectedCode b = some v.code) &&
      parserTypedAuditGate b.capture img v.code &&
      ClosedStack.arguments b (v.arguments .overlap) &&
      LiveRelationSelect.available pin img v.name && v.historicalCheck img

def validatorGate (pin img : Array String) :=
  Validator.empty.gate pin img && Validator.binary.gate pin img

theorem Validator.admit (v : Validator) {pin img : Array String} (ok : validatorGate pin img = true)
    (q : ProductQuery) :
    ∃ b, directBody pin img v.name = some b ∧ ClosedStack.selectedCode b = some v.code ∧
      parserTypedAuditGate b.capture img v.code = true ∧
      ClosedStack.arguments b (v.arguments q) = true ∧ LiveRelationSelect.available pin img v.name = true ∧
      v.historicalCheck img = true := by
  have gate : v.gate pin img = true := by
    cases v
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  unfold Validator.gate at gate
  split at gate
  · contradiction
  · rename_i b found
    simp only [Bool.and_eq_true,decide_eq_true_eq] at gate
    refine ⟨b,found,gate.1.1.1.1,gate.1.1.1.2,?_,gate.1.2,gate.2⟩
    have same : (v.arguments q).length = (v.arguments .overlap).length := by cases v <;> rfl
    unfold ClosedStack.arguments
    rw [same]
    exact gate.1.1.2

end RegexRel.OneReader.LiveRelation
