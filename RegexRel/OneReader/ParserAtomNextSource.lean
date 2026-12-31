import RegexRel.OneReader.ParserAtomNextWhole

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

/-- The atom class branch inherits the exact existing source-model class
success theorem, including all intervals and the final source-byte span. -/
theorem runLeafClassModel {img : Array String} (gate : readyCheck img = true)
    (p : Policy) (a b c : Val) (rest : List Val) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (isClass : e.character = '[')
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (ranges : List Interval) (stop : Nat)
    (parsed : RustParserClass.parseClass p input pos = .ok (ranges,stop)) :
    ∃ clip classFuel fuel, ∀ extra, runLeafAtom img clip classFuel (fuel+extra)
      (ownerValue input pos) (leafCfg p.alphabet a b c p.dotMatchesNewline rest) =
      some (ok (expr (.node "CharSet" [CharSets.charset ranges]) (currentOffset input pos)
        (currentOffset input stop)),ownerValue input stop) := by
  let g := ready_of_check gate
  let fields := a::b::c::.bool p.dotMatchesNewline::rest
  have off := (bump_success input pos e read).2.2.1
  have dispatch : leafTarget e.character = 16 := by rw [isClass]; rfl
  obtain ⟨clip,classFuel,ran⟩ := invokeClass_model_linked g.cls p fields input pos configRef len scalarFits bytes ranges stop parsed
  obtain ⟨fuel,done⟩ := runLeafFromTail g clip classFuel input pos
    (leafCfg p.alphabet a b c p.dotMatchesNewline rest) e _ stop read len fits bytes
    (fun s held => by
      rw [dispatch]
      exact classTail clip classFuel s input (pos+1) _ e _ _ held
        (by simpa [ownerValue,leafCfg,fields,off] using ran 0))
  exact ⟨clip,classFuel,fuel,done⟩

/-- The atom escape branch inherits the old RustParserLeaves model for every
success and refusal, not just an unconstrained child return value. -/
theorem runLeafEscapeModel {img : Array String} (gate : readyCheck img = true)
    (p : Policy) (a b c : Val) (rest : List Val) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (isEscape : e.character = '\\')
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (scalarFits : input.toList.length+2 < 2^64) :
    ∃ fuel, ∀ extra, runLeafAtom img 0 0 (fuel+extra) (ownerValue input pos)
      (leafCfg p.alphabet a b c p.dotMatchesNewline rest) =
      some (EscapeLiteral.encodeEscapeResult p false ((peek input (pos+1)).map Entry.character)
        (RustParserLeaves.parseEscape p false input (pos+1)), ownerValue input (bump input (pos+1)).2) := by
  let g := ready_of_check gate
  have prior : peek input ((pos+1)-1) = some e := by simpa using read
  have fitNext : pos+1 < 2^64 := by
    have := (bump_success input pos e read).2.1
    omega
  have dispatch : leafTarget e.character = 14 := by rw [isEscape]; rfl
  obtain ⟨fuel,done⟩ := runLeafFromTail g 0 0 input pos
    (leafCfg p.alphabet a b c p.dotMatchesNewline rest) e _ (bump input (pos+1)).2 read len fits bytes
    (fun s held => by
      rw [dispatch]
      exact escapeTailExact g 0 0 s input (pos+1) p.alphabet
        (a::b::c::.bool p.dotMatchesNewline::rest) e held prior len fitNext bytes)
  exact ⟨fuel,fun extra => by simpa [EscapeLiteral.escapeSpec_model p false input (pos+1)] using done extra⟩

theorem runLeafLiteralModel {img : Array String} (gate : readyCheck img = true)
    (p : Policy) (a b c : Val) (rest : List Val) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (literal : leafTarget e.character = 9)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    ∃ fuel, ∀ extra, runLeafAtom img 0 0 (fuel+extra) (ownerValue input pos)
      (leafCfg p.alphabet a b c p.dotMatchesNewline rest) =
      some (EscapeLiteral.encodeLiteralLeaf p e.character (sourceSpan input pos (pos+1)) (pos+1),ownerValue input (pos+1)) := by
  let g := ready_of_check gate
  have sp : sourceSpan input pos (pos+1) = ⟨e.offset,e.offset+e.character.utf8Size⟩ := by
    have facts := bump_success input pos e read
    simp [sourceSpan,←facts.2.2.1,facts.2.2.2.1]
  have model := EscapeLiteral.literal_model g.literal p input (pos+1) (pos+1) e.character (sourceSpan input pos (pos+1))
  rw [sp] at model
  rw [EscapeLiteral.runLiteral_exact g.literal] at model
  have modelOut : EscapeLiteral.literalOutput p.alphabet e.character e.offset (e.offset+e.character.utf8Size) =
      EscapeLiteral.encodeLiteralLeaf p e.character (sourceSpan input pos (pos+1)) (pos+1) := by
    rw [sp]
    exact Option.some.inj model
  obtain ⟨fuel,done⟩ := runLeafFromTail g 0 0 input pos
    (leafCfg p.alphabet a b c p.dotMatchesNewline rest) e _ (pos+1) read len fits bytes
    (fun s held => by rw [literal]; exact literalTail g 0 0 s input (pos+1) p.alphabet (a::b::c::.bool p.dotMatchesNewline::rest) e held)
  exact ⟨fuel,fun extra => by simpa [modelOut] using done extra⟩

end RegexRel.OneReader.ParserAtomLeaves
