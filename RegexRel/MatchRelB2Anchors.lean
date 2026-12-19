module

public import RegexRel.RustParserAnchors

@[expose] public section
namespace RegexRel.MatchRelB2

open RustAstAdapter (Expr Span)
open RustParserAnchors (AnchorFree PartAdmitted Admitted validateAnchors eraseAnchors)

private theorem inner_admitted (node : Expr) (index size : Nat) (free : AnchorFree node) :
    PartAdmitted size (node, index) := by
  have noAnchor := free node (RustSourceCandidates.root_mem_subexprs node)
  cases node <;> first | exact free | cases noAnchor

/-- Root start/end anchors around any anchor-free concatenation are accepted.
    Erasing them preserves whole-word membership in the original body. -/
theorem outer_anchor_payload (parts : List Expr) (left right outer : Span)
    (free : ∀ part ∈ parts, AnchorFree part) :
    let anchored := Expr.concat (.anchorStart left :: (parts ++ [.anchorEnd right])) outer
    validateAnchors anchored = none ∧
      (eraseAnchors anchored).denote = (Expr.concat parts outer).denote := by
  refine ⟨(RustParserAnchors.validate_exact _).mpr ?_, ?_⟩
  · change ∀ item ∈ (Expr.anchorStart left :: (parts ++ [.anchorEnd right])).zipIdx,
      PartAdmitted (Expr.anchorStart left :: (parts ++ [.anchorEnd right])).length item
    intro item membership
    rw [List.zipIdx_cons, List.zipIdx_append] at membership
    rcases List.mem_cons.mp membership with rfl | tail
    · rfl
    · rcases List.mem_append.mp tail with body | final
      · exact inner_admitted item.1 item.2 _ (free item.1 (List.fst_mem_of_mem_zipIdx body))
      · have exactEnd : item = (.anchorEnd right, 1 + parts.length) := by simpa using final
        subst item
        simp [PartAdmitted, Nat.add_comm]
  · rw [RustParserAnchors.erasure_denotes]
    simp only [Expr.denote, List.map_cons, List.map_append, List.map_nil,
      PublicAst.concatLanguages, one_mul]
    rw [RustNormalization.concatLanguages_append]
    simp [PublicAst.concatLanguages]

end RegexRel.MatchRelB2
