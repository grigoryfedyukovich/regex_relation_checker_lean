import RegexRel.OneReader.ParserAtomLeavesPrefix
import RegexRel.OneReader.ParserAtomLeavesSpec

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def afterDispatch (s : Store) (e : Entry) : Store :=
  (s.set 11 (.nat (e.offset+e.character.utf8Size))).set 200 (.nat e.character.toNat)

theorem dispatchAdvance {img : Array String} (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (pending : LeafPending s input pos cfg e) :
    advance (leafWorld img clipFuel classFuel) leafBB8 s =
      some (leafTarget e.character,afterDispatch s e) := by
  obtain ⟨self,owner,config,start,ch,added⟩ := pending
  simp [advance,leafBB8,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,
    End.next,truth,ParserGroupCode.charCast,afterDispatch,Store.set,ch,added,leafTarget,List.find?]
  repeat' first | split | rfl
  all_goals simp_all [beq_iff_eq,eq_comm]
  have h40 : (40 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h91 : (91 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h46 : (46 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h92 : (92 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h94 : (94 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h36 : (36 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h42 : (42 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h43 : (43 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h63 : (63 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h123 : (123 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  have h41 : (41 == e.character.toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp_all only [h40,h91,h46,h92,h94,h36,h42,h43,h63,h123,h41,reduceCtorEq]

theorem dispatchState (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (pending : LeafPending s input pos cfg e) :
    LeafState (afterDispatch s e) input pos cfg e := by
  obtain ⟨self,owner,config,start,ch,added⟩ := pending
  constructor <;> simp [afterDispatch,Store.set,ownerSlot,configSlot,parserRef] at * <;> assumption

theorem dispatchReturns {img : Array String} (clipFuel classFuel : Nat)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry)
    (pending : LeafPending s input pos cfg e) (P : Store → Prop)
    (tail : ∀ t, LeafState t input pos cfg e →
      Returns (leafWorld img clipFuel classFuel) code56131 (leafTarget e.character) t P) :
    Returns (leafWorld img clipFuel classFuel) code56131 8 s P :=
  Returns.back leafAt8 (by decide) (dispatchAdvance clipFuel classFuel s input pos cfg e pending)
    (tail _ (dispatchState s input pos cfg e pending))

end RegexRel.OneReader.ParserAtomLeaves
