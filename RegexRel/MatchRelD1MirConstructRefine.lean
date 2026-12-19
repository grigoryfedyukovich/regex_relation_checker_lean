module

public import RegexRel.MatchRelD1MirConstructCaptured

@[expose] public section
namespace RegexRel.MatchRelD1MirConstruct

open RustResidualAlgebra (Reg)
open MatchRelD3MirOrder (sortSurvivors capturedOrder captured_comparator_ordered sort_membership)

theorem captured_concat_accumulator (parts flat : List Reg) :
    scanConcat capturedConstruct parts flat = (Reg.flattenConcat parts).map (flat ++ ·) := by
  induction parts generalizing flat with
  | nil => simp [scanConcat,Reg.flattenConcat]
  | cons r rest ih =>
    cases remainder : Reg.flattenConcat rest <;>
      cases r <;>
      simp [scanConcat,kindTag,concatMembers,Reg.flattenConcat,ih,remainder,List.append_assoc,
        show capturedConstruct.absorbTag = 0 from rfl,
        show capturedConstruct.skipConcatTag = 1 from rfl]

theorem captured_concat_exact (parts : List Reg) :
    concatImage capturedConstruct parts = Reg.mkConcat parts := by
  unfold concatImage Reg.mkConcat
  rw [captured_concat_accumulator]
  simp only [List.nil_append]
  cases Reg.flattenConcat parts <;> rfl

theorem captured_then_exact (left right : Reg) :
    thenImage capturedConstruct left right = RustDerivativeCarrier.thenReg left right :=
  captured_concat_exact [left,right]

theorem captured_alt_accumulator (parts flat : List Reg) :
    scanAlt capturedConstruct parts flat = flat ++ Reg.flattenAlt parts := by
  induction parts generalizing flat with
  | nil => simp [scanAlt,Reg.flattenAlt]
  | cons r rest ih =>
    cases r <;>
      simp [scanAlt,kindTag,altMembers,Reg.flattenAlt,ih,List.append_assoc,
        show capturedConstruct.skipAltTag = 0 from rfl]

/-- This contract covers arbitrary HashSet iteration order. Equality of the
whole normalized vector follows from the decoded comparator and the
distinct structural membership of the collected set. -/
theorem captured_alt_exact (collect : List Reg → List Reg) (parts : List Reg)
    (unique : (collect (Reg.flattenAlt parts)).Nodup)
    (members : ∀ r, r ∈ collect (Reg.flattenAlt parts) ↔ r ∈ Reg.flattenAlt parts) :
    altImage capturedConstruct collect parts = Reg.mkAlt parts := by
  let seen := collect (Reg.flattenAlt parts)
  have comparator : (fun a b => MatchRelD3MirOrder.execute capturedOrder a b != .gt) = Reg.ordered :=
    funext fun a => funext fun b => captured_comparator_ordered a b
  have sorted : sortSurvivors capturedOrder seen = seen.mergeSort Reg.ordered := by
    unfold sortSurvivors
    rw [comparator]
  have normalized : sortSurvivors capturedOrder seen = Reg.canonicalAlt parts := by
    apply RustResidualCache.sorted_unique
    · rw [sorted]
      exact (List.mergeSort_perm _ _).nodup_iff.mpr unique
    · exact Reg.canonicalAlt_nodup parts
    · rw [sorted]
      exact List.pairwise_mergeSort Reg.ordered_trans Reg.ordered_total _
    · exact Reg.canonicalAlt_sorted parts
    · intro r
      exact (sort_membership capturedOrder seen r).trans
        ((members r).trans (Reg.canonicalAlt_mem r parts).symm)
  unfold altImage Reg.mkAlt
  rw [captured_alt_accumulator,List.nil_append,show collect (Reg.flattenAlt parts) = seen from rfl,normalized]
  rfl

def modeledAlt (parts : List Reg) : Reg := altImage capturedConstruct List.dedup parts

theorem modeled_alt_exact (parts : List Reg) : modeledAlt parts = Reg.mkAlt parts :=
  captured_alt_exact List.dedup parts (List.nodup_dedup _) (fun _ => List.mem_dedup)

theorem constructor_operand_mutations :
    concatImage capturedConstruct [] = .eps ∧
    concatImage {capturedConstruct with emptyConcat := .null} [] = .null ∧
    concatImage capturedConstruct [.null,.eps] = .null ∧
    concatImage {capturedConstruct with absorbed := .eps} [.null,.eps] = .eps ∧
    thenImage capturedConstruct (.atom [⟨97,97⟩]) (.atom [⟨98,98⟩]) =
      .concat [.atom [⟨97,97⟩],.atom [⟨98,98⟩]] ∧
    thenImage {capturedConstruct with swapThen := true} (.atom [⟨97,97⟩]) (.atom [⟨98,98⟩]) =
      .concat [.atom [⟨98,98⟩],.atom [⟨97,97⟩]] ∧
    altImage {capturedConstruct with emptyAlt := .eps} List.dedup [] = .eps :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [altImage,scanAlt,sortSurvivors,Leaf.reg]⟩

end RegexRel.MatchRelD1MirConstruct
