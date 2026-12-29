import RegexRel.OneReader.ClosedCallbackMatchCensus
import RegexRel.OneReader.RelationDispatchValueCallCensus

namespace RegexRel.OneReader.ClosedCallbacks
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000


private theorem relationCovered :
    RelationDispatch.relationCallbackBearingNames.all isRelationName = true := by decide

private theorem relationListed :
    ((rules.map Prod.fst).filter isRelationName).all
      RelationDispatch.relationCallbackBearingNames.contains = true := by decide

theorem relation_permitted (name : String) :
    isRelationName name = RelationDispatch.relationCallbackBearingNames.contains name := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ok
    have known := isName_iff.mp ((Bool.and_eq_true_iff.mp ok).1)
    exact List.all_eq_true.mp relationListed name (List.mem_filter.mpr ⟨known,ok⟩)
  · intro exactName
    exact List.all_eq_true.mp relationCovered name (List.contains_iff_mem.mp exactName)

theorem relation_callbacks_first {name : String} (h : isRelationName name = true) :
    RelationDispatch.relationNestedFirst name = true := by
  rw [relation_permitted] at h
  unfold RelationDispatch.relationNestedFirst
  exact Bool.or_eq_true_iff.mpr (Or.inr h)

private theorem allCensused :
    (rules.map Prod.fst).all (fun name => isMatchName name || isRelationName name) = true := by decide

theorem combined_permitted (name : String) :
    isName name =
      (MatchSizeBuilderCalls.matchCallbackBearingNames.contains name ||
        RelationDispatch.relationCallbackBearingNames.contains name) := by
  rw [← match_permitted, ← relation_permitted]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro known
    exact List.all_eq_true.mp allCensused name (isName_iff.mp known)
  · intro admitted
    rcases Bool.or_eq_true_iff.mp admitted with matchRoute | relationRoute
    · exact (Bool.and_eq_true_iff.mp matchRoute).1
    · exact (Bool.and_eq_true_iff.mp relationRoute).1

end RegexRel.OneReader.ClosedCallbacks
