import RegexRel.OneReader.ValuePinnedFrameGate
import RegexRel.OneReader.ValueMatchCallCensus
import RegexRel.OneReader.RelationDispatchValueCallCensus

namespace RegexRel.OneReader.ValueMemory
open LinkedBodies (Capture)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Lookup in the checked forward dispatch catalog by the exact MIR name. -/
def directBodyStart (name : String) : Option Nat :=
  (directFrameStarts.find? fun item => item.1 == name).map Prod.snd

theorem directBodyStart_sound {name start} (found : directBodyStart name = some start) :
    (name,start) ∈ directFrameStarts := by
  obtain ⟨⟨label,row⟩,found,eq⟩ := Option.map_eq_some_iff.mp found
  have named := List.find?_some found
  simp only [beq_iff_eq] at named
  change row = start at eq
  subst label
  subst row
  exact List.mem_of_find?_eq_some found

theorem directBodyStart_unique : (directFrameStarts.map Prod.fst).Nodup := by decide

theorem directBodyStart_size : directFrameStarts.length = 114 := by decide


open MatchSizeBuilderCalls (matchDirectFirstNames matchCallbackBearingNames)
open RelationDispatch (relationDirectFirstNames relationCallbackBearingNames)

theorem directCensuses :
    ((matchDirectFirstNames ++ relationDirectFirstNames).all fun n => (directBodyStart n).isSome) = true ∧
    (directFrameStarts.all fun p => matchDirectFirstNames.contains p.1 || relationDirectFirstNames.contains p.1) = true ∧
    ((matchCallbackBearingNames ++ relationCallbackBearingNames).all fun n => (directBodyStart n).isNone) = true := by
  decide

theorem directCensus_lookup {name : String} (named : name ∈ matchDirectFirstNames ∨ name ∈ relationDirectFirstNames) :
    ∃ start, directBodyStart name = some start ∧ (name,start) ∈ directFrameStarts := by
  have found := List.all_eq_true.mp directCensuses.1 name (List.mem_append.mpr named)
  cases h : directBodyStart name with
  | none => simp [h] at found
  | some start => exact ⟨start,rfl,directBodyStart_sound h⟩

end RegexRel.OneReader.ValueMemory
