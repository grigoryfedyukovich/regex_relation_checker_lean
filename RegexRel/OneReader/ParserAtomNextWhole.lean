import RegexRel.OneReader.ParserAtomNextDispatch
import RegexRel.OneReader.ParserAtomNextTails
import RegexRel.OneReader.ParserAtomNextDotQuant
import RegexRel.OneReader.ParserAtomLeavesDelegationExact
import RegexRel.OneReader.ParserAtomLeavesEntryEOF

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

theorem runLeafFromTail {img : Array String} (g : LeafReady img) (clipFuel classFuel : Nat)
    (input : String) (pos : Nat) (cfg : Val) (e : Entry) (out : Val) (stop : Nat)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (tail : ∀ s, LeafState s input (pos+1) cfg e →
      Returns (leafWorld img clipFuel classFuel) code56131 (leafTarget e.character) s
        (leafPost out (ownerValue input stop))) :
    ∃ fuel, ∀ extra, runLeafAtom img clipFuel classFuel (fuel+extra) (ownerValue input pos) cfg =
      some (out,ownerValue input stop) := by
  have spanFits : e.offset+e.character.utf8Size < 2^64 := by
    rw [← (bump_success input pos e read).2.2.2.1]
    exact lt_of_le_of_lt (offset_bounded input (pos+1)) bytes
  obtain ⟨fuel,t,⟨val,owner⟩,ran⟩ := leafPrefix g clipFuel classFuel input pos cfg e read len fits spanFits _
    (fun s pending => dispatchReturns clipFuel classFuel s input (pos+1) cfg e pending _ tail)
  exact ⟨fuel,fun extra => by simp [runLeafAtom,g.body,ran extra,val,owner]⟩

private theorem allLeafTargets (c : Char) (nongroup : leafTarget c ≠ 17) :
    leafTarget c = 9 ∨ leafTarget c = 10 ∨ leafTarget c = 11 ∨ leafTarget c = 12 ∨
    leafTarget c = 13 ∨ leafTarget c = 14 ∨ leafTarget c = 15 ∨ leafTarget c = 16 := by
  have ⟨lo,hi⟩ := leafTarget_range c
  omega

/-- The complete captured non-group atom body runs to exactly the independent
    leaf specification's result and cursor, using capture-checked callees.
    The only excluded dispatch is '(' (the recursive group SCC). The real
    compiled class-loop budgets are chosen from its proved termination. -/
theorem runLeafNonGroupExact {img : Array String} (gate : readyCheck img = true)
    (input : String) (pos : Nat) (mode : Alphabet) (a b c : Val) (newline : Bool) (rest : List Val)
    (len : (charIndices input).length < 2^64)
    (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (nonGroup : ∀ e, peek input pos = some e → leafTarget e.character ≠ 17) :
    ∃ out stop clipFuel classFuel fuel,
      leafSpec mode newline input pos = some (out,stop) ∧
      ∀ extra, runLeafAtom img clipFuel classFuel (fuel+extra) (ownerValue input pos)
        (leafCfg mode a b c newline rest) = some (out,ownerValue input stop) := by
  let g := ready_of_check gate
  cases read : peek input pos with
  | none =>
    obtain ⟨fuel,ran⟩ := runLeafEofChecked gate 0 0 input pos (leafCfg mode a b c newline rest) read len fits
    exact ⟨_,pos,0,0,fuel,by simp [leafSpec,read],ran⟩
  | some e =>
    have runTail := runLeafFromTail g 0 0 input pos (leafCfg mode a b c newline rest) e
    obtain ⟨_,inRange,_,_,_⟩ := bump_success input pos e read
    have nextFits : pos+1 < 2^64 := by omega
    have prior : peek input ((pos+1)-1) = some e := by simpa using read
    rcases allLeafTargets e.character (nonGroup e read) with h|h|h|h|h|h|h|h
    · obtain ⟨fuel,ran⟩ := runTail (EscapeLiteral.literalOutput mode e.character e.offset (e.offset+e.character.utf8Size))
        (pos+1) read len fits bytes (fun s held => by
          rw [h]
          exact literalTail g 0 0 s input (pos+1) mode (a::b::c::.bool newline::rest) e held)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨fuel,ran⟩ := runTail
        (err (FrontendErrors.error (.node "Syntax" []) "unmatched ')'" e.offset
          (e.offset+e.character.utf8Size) FrontendErrors.absent)) (pos+1) read len fits bytes
        (fun s held => by rw [h]; exact closingTail g 0 0 s input (pos+1) _ e held)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨fuel,ran⟩ := runTail
        (err (FrontendErrors.error (.node "Syntax" []) (quantifierMessage e.character) e.offset
          (e.offset+e.character.utf8Size) FrontendErrors.absent)) (pos+1) read len fits bytes
        (fun s held => by rw [h]; exact quantifierTail g 0 0 s input (pos+1) _ e held)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨fuel,ran⟩ := runTail (ok (expr (.node "AnchorEnd" []) e.offset (e.offset+e.character.utf8Size)))
        (pos+1) read len fits bytes
        (fun s held => by rw [h]; exact anchorEndTail g 0 0 s input (pos+1) _ e held)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨fuel,ran⟩ := runTail (ok (expr (.node "AnchorStart" []) e.offset (e.offset+e.character.utf8Size)))
        (pos+1) read len fits bytes
        (fun s held => by rw [h]; exact anchorStartTail g 0 0 s input (pos+1) _ e held)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨fuel,ran⟩ := runTail (EscapeLiteral.escapeSpec mode false input (pos+1))
        (bump input (pos+1)).2 read len fits bytes
        (fun s held => by
          rw [h]
          exact escapeTailExact g 0 0 s input (pos+1) mode (a::b::c::.bool newline::rest) e held prior len nextFits bytes)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨fuel,ran⟩ := runTail (ok (expr (.node "CharSet" [EscapeLiteral.Adjacent.anyOut mode newline])
          e.offset (e.offset+e.character.utf8Size))) (pos+1) read len fits bytes
        (fun s held => by rw [h]; exact dotTail g 0 0 s input (pos+1) mode a b c newline rest e held)
      exact ⟨_,_,0,0,fuel,by simp [leafSpec,read,h],ran⟩
    · obtain ⟨out,stop,clip,fuel,spec,ran⟩ := invokeClass_body_exact g.cls mode
          (a::b::c::.bool newline::rest) input e.offset (pos+1) configRef len scalarFits bytes (by omega)
      obtain ⟨atomFuel,executed⟩ := runLeafFromTail g clip fuel input pos
        (leafCfg mode a b c newline rest) e out stop read len fits bytes
        (fun s held => by
          rw [h]
          exact classTail clip fuel s input (pos+1) (leafCfg mode a b c newline rest) e out _ held (by simpa [ownerValue,leafCfg] using ran 0))
      exact ⟨out,stop,clip,fuel,atomFuel,by simpa [leafSpec,read,h] using spec,executed⟩

end RegexRel.OneReader.ParserAtomLeaves
