import RegexRel.OneReader.RelationFrontendWorld
import RegexRel.OneReader.ClosedDirectMatchSize

/-! The relation frontends resolve their operand budget and expression at
the same live owner. This is the required_states service used by Empty
and by both operands of Overlap, Inclusion and Equivalence. -/
namespace RegexRel.OneReader.RelationFrontend
open MatchRelG3RawNfa (NativeConfig)
open ParserOuter (ConfigForm)
open ValueMemory (Frame typedAuditGate)
open MatchSizeBuilderCalls (CheckedSizeAnswer selectSizeOwner requiredRaw_answered)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def selectRelationSize (img : Array String) (p : FrontendPlan) (args : List Val) (s : Store) :
    Option (Nat × Frame) := do
  let [.ref owner [],.nat cap] := args | none
  let budget ← p.operand owner
  let f ← selectSizeOwner img budget.size owner cap s
  return (budget.size,f)

theorem relationSize_answered (base : World) (img : Array String) (cfg : NativeConfig) (form : ConfigForm)
    (p : FrontendPlan) (parse build : Nat) {args s out t}
    (registryGate : SizeRec.registryTypedGate img = true)
    (entryGate : typedAuditGate SizeRec.requiredCapture img SizeRec.requiredCode = true)
    (answered : (world base img cfg form p parse build).call "required_states" args s = some (out,t)) :
    ∃ rank f, selectRelationSize img p args s = some (rank,f) ∧ CheckedSizeAnswer img rank f out t := by
  simp only [world] at answered
  split at answered <;> try contradiction
  case h_2 =>
    rename_i owner cap _
    simp only [Bind.bind,Option.bind_eq_some_iff] at answered
    obtain ⟨fuel,budget,returned⟩ := answered
    have ran : (MatchSizeBuilderCalls.requiredRaw img (s owner) cap fuel.size).map (·,s) = some (out,t) := by
      obtain ⟨value,raw,published⟩ := returned
      exact Option.map_eq_some_iff.mpr ⟨value,raw,Option.some.inj published⟩
    obtain ⟨f,chosen,exactly⟩ := requiredRaw_answered registryGate entryGate ran
    exact ⟨fuel.size,f,by simp [selectRelationSize,budget,chosen,Bind.bind],exactly⟩

end RegexRel.OneReader.RelationFrontend
