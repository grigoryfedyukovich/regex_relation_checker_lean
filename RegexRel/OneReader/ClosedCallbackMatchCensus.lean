import RegexRel.OneReader.ClosedCallbacks
import RegexRel.OneReader.ValueMatchCallCensus

namespace RegexRel.OneReader.ClosedCallbacks
set_option maxRecDepth 25000
set_option maxHeartbeats 18000000

private theorem matchCovered :
    MatchSizeBuilderCalls.matchCallbackBearingNames.all isMatchName = true := by decide

private theorem matchListed :
    ((rules.map Prod.fst).filter isMatchName).all
      MatchSizeBuilderCalls.matchCallbackBearingNames.contains = true := by decide

theorem match_permitted (name : String) :
    isMatchName name = MatchSizeBuilderCalls.matchCallbackBearingNames.contains name := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ok
    have known := isName_iff.mp ((Bool.and_eq_true_iff.mp ok).1)
    exact List.all_eq_true.mp matchListed name (List.mem_filter.mpr ⟨known,ok⟩)
  · intro exactName
    exact List.all_eq_true.mp matchCovered name (List.contains_iff_mem.mp exactName)

theorem match_callbacks_first {name : String} (h : isMatchName name = true) :
    MatchSizeBuilderCalls.matchNestedFirst name = true := by
  rw [match_permitted] at h
  unfold MatchSizeBuilderCalls.matchNestedFirst
  exact Bool.or_eq_true_iff.mpr (Or.inr h)

end RegexRel.OneReader.ClosedCallbacks
