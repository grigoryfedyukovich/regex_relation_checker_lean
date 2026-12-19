module

public import RegexRel.MatchRelD3MirRawConstructCaptured

@[expose] public section
namespace RegexRel.MatchRelD3MirRawConstruct

open RustAntimirovSearch (Plan NormalReg compile compile_terms builtTerms emptyCursor)
open RustResidualAlgebra (Reg)
open RustDerivativeCarrier (then_null_right)
open RustPartialDag (unionResults attachTail)
open MatchRelD1MirConstruct (kindTag)

theorem plan_terms_normal (plan : Plan) : .null ∉ plan.terms ∧ ∀ r ∈ plan.terms, r.Normal := by
  let built := compile plan emptyCursor
  rw [← compile_terms plan emptyCursor]
  exact RustPartialDag.eager_good built.after.graph built.root.val

theorem captured_singleton_terms (key : NormalReg) :
    (singleton capturedRaw key).terms = (Plan.leaf key).terms := by
  obtain ⟨key,normal⟩ := key
  cases key <;> simp [singleton,capturedRaw,kindTag,Plan.terms]

theorem captured_union_terms (left right : Plan) :
    (union capturedRaw left right).terms = left.terms ∪ right.terms := by
  cases left <;> cases right <;> simp [union,capturedRaw,tag,Plan.terms]

theorem captured_filter_terms (parts : List Plan) :
    unionResults ((parts.filter (fun p => decide (tag p ≠ capturedRaw.groupEmpty))).map Plan.terms) =
      unionResults (parts.map Plan.terms) := by
  induction parts with
  | nil => rfl
  | cons head rest ih =>
    cases head <;> simp [show capturedRaw.groupEmpty = 0 from rfl,tag,Plan.terms,unionResults] at *
    · exact ih
    · rw [ih]
    · rw [ih]
    · rw [ih]
    · rw [ih]

theorem captured_many_terms (parts : List Plan) :
    (many capturedRaw parts).terms = (Plan.many parts).terms := by
  have filtered := captured_filter_terms parts
  unfold many
  rw [Plan.terms]
  rw [← filtered]
  cases parts.filter (fun p => decide (tag p ≠ capturedRaw.groupEmpty)) with
  | nil => simp [Plan.terms,unionResults]
  | cons head rest =>
    cases rest with
    | nil => simp [unionResults]
    | cons next rest => simp only [Plan.terms]

theorem attach_null (terms : Finset Reg) : attachTail terms .null = ∅ := by
  ext r
  constructor
  · intro member
    obtain ⟨live,q,_,same⟩ := (RustPartialDag.attach_mem terms .null r).mp member
    exact False.elim (live (same.symm.trans (then_null_right q)))
  · intro member
    exact False.elim (Finset.notMem_empty r member)

theorem captured_then_all_terms (head : Plan) (tail : NormalReg) :
    (thenAll capturedRaw head tail).terms = (Plan.thenAll head tail).terms := by
  obtain ⟨tail,normal⟩ := tail
  cases tail with
  | null => simp [thenAll,capturedRaw,kindTag,Plan.terms,attach_null]
  | eps =>
    obtain ⟨absent,good⟩ := plan_terms_normal head
    simp [thenAll,capturedRaw,kindTag,Plan.terms,RustPartialDag.attach_eps _ good absent]
  | atom | concat | alt | star =>
    cases head <;> simp [thenAll,capturedRaw,kindTag,tag,Plan.terms,RustPartialDag.attach_empty]

theorem raw_operand_mutations :
    let leaf : Plan := .leaf ⟨.eps,.eps⟩
    tag (singleton capturedRaw ⟨.eps,.eps⟩) = 1 ∧
    tag (singleton {capturedRaw with singletonNull := 1} ⟨.eps,.eps⟩) = 0 ∧
    tag (union capturedRaw leaf .empty) = 1 ∧
    tag (union {capturedRaw with leftEmpty := 1} leaf .empty) = 0 ∧
    tag (many capturedRaw [.empty,leaf]) = 1 ∧
    tag (many {capturedRaw with groupEmpty := 1} [.empty,leaf]) = 0 ∧
    tag (thenAll {capturedRaw with absorbTail := 1, identityTail := 0} leaf ⟨.eps,.eps⟩) = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RegexRel.MatchRelD3MirRawConstruct
