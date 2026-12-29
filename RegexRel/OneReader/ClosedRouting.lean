import RegexRel.OneReader.ClosedCallbackCensus
import RegexRel.OneReader.ClosedDirectoryExact
import RegexRel.OneReader.ClosedBodySelector

/-! A callback-bearing wrapper always wins over a possible E3
classification in the other census. Root policies remain narrower. -/
namespace RegexRel.OneReader.ClosedRegistry
open ClosedCallbacks ValueMemory MatchSizeBuilderCalls RelationDispatch
set_option maxHeartbeats 1000000
set_option maxRecDepth 26000

def directNames := directFrameStarts.map Prod.fst
def externalNames := matchE3CandidateNames ++ relationE3CandidateNames

def nested : Policy :=
  ⟨fun n => directNames.contains n || isChildName n, isName, externalNames.contains⟩

def matchRoot : Policy := ⟨matchCoreFirst,fun _ => false,matchCoreE3⟩
def relationRoot : Policy := ⟨relationCoreFirst,fun _ => false,relationCoreE3⟩

theorem no_first_external (p : Policy) {n : String} (h : p.first n = true) :
    p.outside n = false := by simp only [Policy.outside,h,Bool.not_true,Bool.false_and]

theorem no_wrapper_external {n : String} (h : isName n = true) :
    nested.outside n = false :=
  no_first_external _ (Bool.or_eq_true_iff.mpr (Or.inr h))

theorem child_accepted {n : String} (h : isChildName n = true) :
    nested.child n = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (.inr h),?_⟩
  exact (Bool.not_eq_true' _).mpr (child_not_wrapper h)

theorem nested_external {n : String} (h : nested.outside n = true) :
    n ∈ externalNames ∧ isName n = false ∧ isChildName n = false ∧ n ∉ directNames := by
  have ext := Bool.and_eq_true_iff.mp h
  have off := (Bool.not_eq_true' _).mp ext.1
  obtain ⟨both,wrapper⟩ := Bool.or_eq_false_iff.mp off
  obtain ⟨direct,child⟩ := Bool.or_eq_false_iff.mp both
  exact ⟨List.contains_iff_mem.mp ext.2,wrapper,child,
    fun mem => Bool.eq_false_iff.mp direct (List.contains_iff_mem.mpr mem)⟩

end RegexRel.OneReader.ClosedRegistry
