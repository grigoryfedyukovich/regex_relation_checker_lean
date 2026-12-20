module

public import RegexRel.RelationModel.Release

@[expose] public section

/-!
After parsing, a computable Thompson plan suffices to characterize successful
graph preparation for each operand. Slots are per graph. Both graphs are live
during product search. The bounds below count states and edges, not bytes.
-/
namespace RegexRel.RelationModel.Admission

open RegexScalarCodec (QueryInput Operand)
open RegexAbsenceCertificate (Prepared prepare compileOperand)
open RustNfaCompile (SourceAdmissible BuildEnvelope stateCost edgeCost)
open RustNfaArena (Resources)
open RustSearchResources (keyBudget)

def allocation (w : Nat) : QueryInput → Resources
  | .single a => ⟨stateCost w a.ast, edgeCost w a.ast, w⟩
  | .paired _ a b => ⟨max (stateCost w a.ast) (stateCost w b.ast),
      max (edgeCost w a.ast) (edgeCost w b.ast), w⟩

def required (rs : Resources) (op : Operand) : Prop :=
  SourceAdmissible rs.wordMax op.ast ∧ BuildEnvelope rs [] op.ast

theorem operand_iff (rs : Resources) (a : Operand) :
    (∃ c, compileOperand rs a.ast = some c) ↔ required rs a := by
  unfold compileOperand required
  split
  next h =>
    obtain ⟨c,built,_⟩ := RustNfaBackend.compile_admitted rs a.ast h.1 h.2
    exact ⟨fun _ => h, fun _ => ⟨c,built⟩⟩
  next h => exact ⟨by simp, fun ok => False.elim (h ok)⟩

theorem prepared_iff (rs : Resources) (q : QueryInput) :
    (∃ b, prepare rs q = some b) ↔ ∀ a ∈ q.operands, required rs a := by
  cases q with
  | single a =>
    simp only [prepare, QueryInput.operands, List.forall_mem_singleton, ← operand_iff]
    cases compileOperand rs a.ast <;> simp
  | paired k a b =>
    simp only [prepare, QueryInput.operands, List.forall_mem_cons, ← operand_iff]
    cases compileOperand rs a.ast <;> cases compileOperand rs b.ast <;> simp

theorem planned_iff (w : Nat) (q : QueryInput) :
    (∃ b, prepare (allocation w q) q = some b) ↔
      ∀ a ∈ q.operands, SourceAdmissible w a.ast ∧ stateCost w a.ast ≤ w := by
  rw [prepared_iff]
  cases q <;> simp [QueryInput.operands, allocation, required, BuildEnvelope, RustNfaArena.edgeCount]

theorem lower_bounds (rs : Resources) (q : QueryInput) (b : Prepared)
    (prepared : prepare rs q = some b) :
    (allocation rs.wordMax q).stateSlots ≤ rs.stateSlots ∧
      (allocation rs.wordMax q).edgeSlots ≤ rs.edgeSlots ∧
      (allocation rs.wordMax q).stateSlots ≤ rs.wordMax := by
  have all := (prepared_iff rs q).mp ⟨b,prepared⟩
  cases q <;> simp [allocation, QueryInput.operands, required, BuildEnvelope,
    RustNfaArena.edgeCount] at all ⊢ <;> omega

theorem parsed_admissible {p : RegexSourceLanguage.Policy} {x : Request} {q : QueryInput}
    (wide : 1 ≤ p.wordMax) (bounded : p.maxRepeat ≤ p.wordMax)
    (read : parse p x = .ok q) :
    ∀ a ∈ q.operands, SourceAdmissible p.wordMax a.ast := by
  have bind := (parse_meaning wide bounded read).1
  intro a mem
  have linked := RegexScalarCodec.checked_operand_binding p q bind a mem
  cases a with
  | source s e =>
    obtain ⟨parsed,ok,rfl⟩ := (RegexScalarCodec.text_binding_exact ..).mp linked
    exact (RustParserSound.parse_sound_and_admissible _ _ _ wide bounded ok).2.2.1
  | direct e =>
    cases x with
    | empty s =>
      cases h : RustParserAnchors.checkedWhole p s <;> simp [parse, h] at read
      subst q; simp [QueryInput.operands] at mem
    | pair k l r =>
      cases h : RustParserAnchors.checkedWhole p l <;>
        cases g : RustParserAnchors.checkedWhole p r <;> simp [parse, h,g] at read
      subst q; simp [QueryInput.operands] at mem

/-- An exact per-side graph preflight and finite search cap give a decision
from the original admitted strings, without assuming compilation succeeds. -/
theorem decide_from_text {p : RegexSourceLanguage.Policy} {x : Request} {q : QueryInput}
    (wide : 1 ≤ p.wordMax) (bounded : p.maxRepeat ≤ p.wordMax)
    (read : parse p x = .ok q) (fits : ∀ a ∈ q.operands, stateCost p.wordMax a.ast ≤ p.wordMax) :
    ∃ b out, prepare (allocation p.wordMax q) q = some b ∧
      release p (allocation p.wordMax q) x (keyBudget b.query) 1 (fun _ => 0) = .ok out ∧
      out.verdict.isSome = true ∧
      (out.verdict = some true ↔ Request.holds p x) ∧
      (out.verdict = some false ↔ ¬ Request.holds p x) := by
  obtain ⟨b,prep⟩ := (planned_iff p.wordMax q).mpr
    (fun a mem => ⟨parsed_admissible wide bounded read a mem, fits a mem⟩)
  obtain ⟨out,ran,done⟩ := finite_release read prep
  obtain ⟨_,_,_,_,result⟩ := release_complete wide bounded ran
  exact ⟨b,out,prep,ran,done, result.yes.trans (and_iff_right (result.definitive.mp done)),
    result.no.trans (and_iff_right (result.definitive.mp done))⟩

end RegexRel.RelationModel.Admission
