module

public import RegexRel.RustParsedBackendAgreement
public import RegexRel.RustPublicParsedTextDispatch
public import RegexRel.RustPublicParsedEmpty

@[expose] public section

namespace RegexRel.RustParsedQueryCoherence

open RustPublicParsedTimedMembership (Receipt)
open RustParsedMembershipAdmission (checked_parsed_timed_membership_decides_the_actual_subject)
open RustMinimizedBackend (OriginalTarget)
open RustPublicParsedMatch (sourceWord)
open RustSearchMachine (ProductQuery)

def binaryTest : ProductQuery → Bool → Bool → Bool
  | .inclusion, left, right => left && !right
  | .equivalence, left, right => left != right
  | .overlap, left, right => left && right

/-- The two timed Match results determine whether their concrete subject
    is a witness for the parsed binary query's original-language target. -/
theorem binary_subject_test_exact {policy kind left right subject}
    {resLeft resRight capLeft capRight deadlineLeft deadlineRight clockLeft clockRight}
    (binary : RustPublicParsedTextDispatch.Answer policy kind left right)
    (first : Receipt resLeft policy left subject capLeft deadlineLeft clockLeft)
    (second : Receipt resRight policy right subject capRight deadlineRight clockRight)
    (a b : Bool) (firstDone : first.report.stop = .decided a) (secondDone : second.report.stop = .decided b) :
    binaryTest kind a b = true ↔
      sourceWord subject ∈ OriginalTarget kind binary.leftTree.expr.denote binary.rightTree.expr.denote := by
  have eqLeft := Except.ok.inj (first.parsedExactly.symm.trans binary.leftRead)
  have eqRight := Except.ok.inj (second.parsedExactly.symm.trans binary.rightRead)
  have leftExact := (checked_parsed_timed_membership_decides_the_actual_subject first a firstDone).1
  have rightExact := (checked_parsed_timed_membership_decides_the_actual_subject second b secondDone).1
  rw [eqLeft] at leftExact
  rw [eqRight] at rightExact
  cases kind with
  | overlap =>
    change _ ↔ sourceWord subject ∈ binary.leftTree.expr.denote ∧
      sourceWord subject ∈ binary.rightTree.expr.denote
    cases a <;> cases b <;> simp_all [binaryTest]
  | inclusion =>
    change _ ↔ sourceWord subject ∈ binary.leftTree.expr.denote ∧
      sourceWord subject ∉ binary.rightTree.expr.denote
    cases a <;> cases b <;> simp_all [binaryTest]
  | equivalence =>
    change _ ↔ (sourceWord subject ∈ binary.leftTree.expr.denote ∧
      sourceWord subject ∉ binary.rightTree.expr.denote) ∨
      (sourceWord subject ∉ binary.leftTree.expr.denote ∧ sourceWord subject ∈ binary.rightTree.expr.denote)
    cases a <;> cases b <;> simp_all [binaryTest]

theorem exhausted_binary_excludes_definitive_subject_witness {policy kind left right subject}
    {resLeft resRight capLeft capRight deadlineLeft deadlineRight clockLeft clockRight}
    (binary : RustPublicParsedTextDispatch.Answer policy kind left right)
    (first : Receipt resLeft policy left subject capLeft deadlineLeft clockLeft)
    (second : Receipt resRight policy right subject capRight deadlineRight clockRight)
    (a b : Bool) (firstDone : first.report.stop = .decided a) (secondDone : second.report.stop = .decided b)
    (exhausted : binary.receipt.outcome = .exhausted) : binaryTest kind a b = false := by
  have absent := binary.receipt.verified
  rw [exhausted] at absent
  cases observed : binaryTest kind a b
  · rfl
  · exact False.elim (absent (sourceWord subject)
      ((binary_subject_test_exact binary first second a b firstDone secondDone).mp observed))

theorem exhausted_empty_excludes_timed_membership {resources policy pattern subject cap deadline clock}
    (empty : RustPublicParsedEmpty.Answer policy pattern)
    (member : Receipt resources policy pattern subject cap deadline clock)
    (exhausted : empty.receipt.outcome = .exhausted)
    (answer : Bool) (computed : member.report.stop = .decided answer) : answer = false := by
  have same := Except.ok.inj (member.parsedExactly.symm.trans empty.checked)
  have noWord := empty.receipt.verified
  rw [exhausted] at noWord
  cases answer
  · rfl
  · have found := (checked_parsed_timed_membership_decides_the_actual_subject member true computed).1.mp rfl
    exact False.elim (noWord (sourceWord subject) (same ▸ found))

end RegexRel.RustParsedQueryCoherence
