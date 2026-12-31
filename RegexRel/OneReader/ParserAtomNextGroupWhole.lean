import RegexRel.OneReader.ParserAtomNextGroupClose
import RegexRel.OneReader.ParserAtomNextGroupLook
import RegexRel.OneReader.ParserAtomNextGroupLookBase
import RegexRel.OneReader.ParserAtomNextGroupSpec

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem groupTailExact {img : Array String} (g : GroupReady img) (clip classFuel : Nat) (alt : AltCall)
    (s : Store) (input : String) (pos : Nat) (cfg : Val) (e : Entry) (inner : AltAnswer)
    (held : LeafState s input pos cfg e) (logged : s dropSlot = dropLogStart)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (altRefinement : ((peek input pos).map fun x => x.character.toNat) ≠ some 63 →
      alt (ownerValue input pos) = some (inner.out,ownerValue input inner.next) ∧ inner.next < 2^64) :
    Returns (groupWorld img clip classFuel alt) code56131 17 s
      (leafPost (groupBranchSpec inner input pos e).1 (ownerValue input (groupBranchSpec inner input pos e).2)) := by
  apply groupLook g clip classFuel alt s input pos cfg e held logged len fits _
  · intro t look read isPrefix held logged
    simpa [groupBranchSpec,read,isPrefix] using groupPrefixError g clip classFuel alt t input pos cfg e look held logged read len fits bytes isPrefix
  · intro t nonPrefix held logged
    obtain ⟨called,bound⟩ := altRefinement nonPrefix
    cases inner with
    | failure diagnostic next =>
      simpa [groupBranchSpec,nonPrefix] using groupAltError g clip classFuel alt t input pos next cfg e diagnostic held called
    | success kind lo hi next =>
      simpa [groupBranchSpec,nonPrefix] using groupAltSuccess g clip classFuel alt t input pos next lo hi cfg e kind held logged called len bound bytes

/-- Every branch of captured parse_atom agrees with the independent local
specification, conditional only on the direct recursive parse_alt call when
an ordinary group reaches it. The assumption is the child result/cursor,
not the enclosing atom output. All other first-party children are executed
from their capture-checked bodies. -/
theorem runAtomExact {img : Array String} (gate : groupCheck img = true)
    (input : String) (pos : Nat) (mode : Alphabet) (a b c : Val) (newline : Bool) (rest : List Val)
    (alt : AltCall) (inner : AltAnswer)
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (altRefinement : ∀ e, peek input pos = some e → leafTarget e.character = 17 →
      ((peek input (pos+1)).map fun x => x.character.toNat) ≠ some 63 →
      alt (ownerValue input (pos+1)) = some (inner.out,ownerValue input inner.next) ∧ inner.next < 2^64) :
    ∃ out stop clip classFuel fuel,
      atomSpec mode newline inner input pos = some (out,stop) ∧
      ∀ extra, runAtomWithAlt img clip classFuel (fuel+extra) alt (ownerValue input pos)
        (leafCfg mode a b c newline rest) = some (out,ownerValue input stop) := by
  let g := groupReadyOfCheck gate
  have baseGate : readyCheck img = true := by
    simp only [groupCheck,Bool.and_eq_true] at gate
    exact gate.1.1
  by_cases noGroup : ∀ e, peek input pos = some e → leafTarget e.character ≠ 17
  · obtain ⟨out,stop,clip,classFuel,fuel,spec,ran⟩ := runLeafNonGroupExact baseGate input pos mode a b c newline rest len scalarFits fits bytes noGroup
    have exactSpec : atomSpec mode newline inner input pos = some (out,stop) := by
      cases read : peek input pos with
      | none => simpa [atomSpec,read] using spec
      | some e => simpa [atomSpec,read,noGroup e read] using spec
    exact ⟨out,stop,clip,classFuel,fuel,exactSpec,
      leafIntoGroup gate clip classFuel fuel alt _ _ out _ (by simpa using ran 0)⟩
  · push_neg at noGroup
    obtain ⟨e,read,dispatch⟩ := noGroup
    have spanFits : e.offset+e.character.utf8Size < 2^64 := by
      rw [←(bump_success input pos e read).2.2.2.1]
      exact lt_of_le_of_lt (offset_bounded input (pos+1)) bytes
    have nextFits : pos+1 < 2^64 := by
      have := (bump_success input pos e read).2.1
      omega
    let ans := groupBranchSpec inner input (pos+1) e
    have ret := groupPrefix g 0 0 alt input pos (leafCfg mode a b c newline rest) e read len fits spanFits
      (leafPost ans.1 (ownerValue input ans.2)) (fun t pending logged =>
        groupDispatch 0 0 alt t input (pos+1) _ e pending logged _ (fun u held audited => by
          rw [dispatch]
          exact groupTailExact g 0 0 alt u input (pos+1) _ e inner held audited len nextFits bytes (altRefinement e read dispatch)))
    obtain ⟨fuel,t,⟨out,own⟩,ran⟩ := ret
    exact ⟨ans.1,ans.2,0,0,fuel,by simp [atomSpec,read,dispatch,ans],
      fun extra => by simp [runAtomWithAlt,gate,ran extra,out,own]⟩

end RegexRel.OneReader.ParserAtomLeaves
