import RegexRel.OneReader.ClosedRouting

namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ValueMemory MatchSizeBuilderCalls RelationDispatch
set_option maxHeartbeats 28000000
set_option maxRecDepth 26000

theorem direct_disjoint :
    (directNames.all fun n => !isName n && !isChildName n) = true := by decide +kernel

theorem direct_accepted {n : String} (h : n ∈ directNames) :
    nested.child n = true := by
  have disj := List.all_eq_true.mp direct_disjoint n h
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr h)),(Bool.and_eq_true_iff.mp disj).1⟩

theorem all_direct :
    (matchDirectFirstNames ++ relationDirectFirstNames).all directNames.contains = true ∧
    directNames.all (matchDirectFirstNames ++ relationDirectFirstNames).contains = true ∧
    (matchCoreFirstNames ++ relationCoreFirstNames).all directNames.contains = true := by decide +kernel

theorem core_scope :
    (matchCoreE3Names ++ relationCoreE3Names).all nested.outside = true ∧
    (relationCoreRefusedNames.all fun n => !relationRoot.first n && !relationRoot.outside n) = true := by decide +kernel

theorem nested_classified {n : String}
    (h : matchNestedFirst n = true ∨ relationNestedFirst n = true) :
    nested.child n = true ∨ nested.wrapper n = true := by
  have direct : n ∈ matchDirectFirstNames ++ relationDirectFirstNames → nested.child n = true :=
    fun mem => direct_accepted (List.contains_iff_mem.mp (List.all_eq_true.mp all_direct.1 _ mem))
  rcases h with hm|hr
  · rcases Bool.or_eq_true_iff.mp hm with d|w
    · exact .inl (direct (List.mem_append_left _ (List.contains_iff_mem.mp d)))
    · rw [←match_permitted] at w
      exact .inr ((Bool.and_eq_true_iff.mp w).1)
  · rcases Bool.or_eq_true_iff.mp hr with d|w
    · exact .inl (direct (List.mem_append_right _ (List.contains_iff_mem.mp d)))
    · rw [←relation_permitted] at w
      exact .inr ((Bool.and_eq_true_iff.mp w).1)

end RegexRel.OneReader.ClosedRegistry
