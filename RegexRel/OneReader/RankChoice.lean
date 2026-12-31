import RegexRel.OneReader.RankLeaf
import RegexRel.OneReader.SyncRank
import RegexRel.OneReader.ClosedDirectMatchSize
import RegexRel.OneReader.ClosedRouting
import RegexRel.OneReader.ClosedCallbackFrames

/-! Only the operand's recursion budget, the arguments and the live
store are needed to select the required_states frame. -/
namespace RegexRel.OneReader.ClosedRegistry
open ValueMemory MatchSizeBuilderCalls ClosedCallbacks
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

abbrev SizeBudgets := Nat → Option Nat

namespace Ranked

def sizeName := "required_states"

def gate (img : Array String) :=
  ErrorLeaf.gate img && SizeRec.registryTypedGate img &&
    typedAuditGate SizeRec.requiredCapture img SizeRec.requiredCode

def selectSize (img : Array String) (ranks : SizeBudgets) (vs : List Val) (s : Store) :
    Option (Nat × Frame) := do
  let [.ref owner [],.nat cap] := vs | none
  let rank ← ranks owner
  let f ← selectSizeOwner img rank owner cap s
  return (rank,f)

theorem selectSize_checked {img ranks vs s i f}
    (ok : typedAuditGate SizeRec.requiredCapture img SizeRec.requiredCode = true)
    (chosen : selectSize img ranks vs s = some (i,f)) :
    directFrameAllowed sizeName SizeRec.requiredCapture = true ∧
      typedAuditGate SizeRec.requiredCapture img f.code = true ∧ f.pc = 0 ∧ f.callee = i+1 := by
  unfold selectSize at chosen
  split at chosen
  · simp only [Bind.bind,Option.bind_eq_some_iff] at chosen
    obtain ⟨rank,_,frame,sel,same⟩ := chosen
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    unfold selectSizeOwner at sel
    simp only [Bind.bind,Option.bind_eq_some_iff] at sel
    obtain ⟨⟨_,_⟩,_,_,_,eq⟩ := sel
    cases Option.some.inj eq
    exact ⟨by decide,ok,rfl,rfl⟩
  · contradiction

def externalList : List String := [
  "Vec::<Expr>::is_empty",
  "<Vec<Expr> as Deref>::deref",
  "<&[Expr] as IntoIterator>::into_iter",
  "<std::slice::Iter<'_, Expr> as Iterator>::next",
  "<usize as Ord>::max",
  "core::num::<impl usize>::saturating_sub",
  "core::num::<impl usize>::checked_add",
  "core::num::<impl usize>::checked_mul",
  "<Result<usize, NfaBuildError> as Try>::branch",
  "<Result<usize, NfaBuildError> as FromResidual<Result<!, NfaBuildError>>>::from_residual",
  "std::option::Option::<usize>::ok_or::<NfaBuildError>"]

theorem sizeExternal {n : String} {i : Nat}
    (outside : ((SizeRec.sizeLayout #[]).policy i).outside n = true) :
    nested.outside n = true := by
  have e : externalList.contains n = true := (Bool.and_eq_true_iff.mp outside).2
  have allowed : externalList.all nested.outside = true := by decide
  exact List.all_eq_true.mp allowed _ (List.contains_iff_mem.mp e)

theorem sizeWrapper {n : String} {i : Nat}
    (wrap : ((SizeRec.sizeLayout #[]).policy i).wrapper n = true) :
    isName n = true := by
  change ((n == "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:376:27: 376:35}>") ||
    (n == "std::option::Option::<usize>::and_then::<usize, {closure@src/nfa.rs:377:27: 377:35}>")) = true at wrap
  rcases Bool.or_eq_true_iff.mp wrap with eq|eq <;> rw [beq_iff_eq.mp eq] <;> decide

theorem sizeChecked {img i n args s f} (sel : (SizeRec.sizeLayout img).selected i n args s = some f) :
    ∃ cap, (callbackCapture n = some cap ∨ directFrameAllowed n cap = true) ∧
      typedAuditGate cap img f.code = true ∧ f.pc = 0 := by
  obtain ⟨_,cap,allowed,gate,pc⟩ := SizeRec.sizeLayout_selected sel
  refine ⟨cap,?_,gate,pc⟩
  rcases allowed with direct | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr direct
  · exact Or.inl rfl
  · exact Or.inl rfl

end Ranked
end RegexRel.OneReader.ClosedRegistry
