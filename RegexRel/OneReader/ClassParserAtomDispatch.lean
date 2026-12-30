import RegexRel.OneReader.ClassParserAtomTails

/-! Join the common prefix and every ordinary/escaped tail. Child calls
remain explicit local obligations for concrete dependency composition. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem rawDispatch (img : Array String) (d : AtomDeps) (input : String) (pos start : Nat)
    (cfg : Val) (seen : Bool) (e : Entry) (P : Store → Prop)
    (plain : e.character ≠ '\\') (notLeadingClose : e.character ≠ ']' ∨ seen = true)
    (rest : ∀ s extra, atomReady s (ownerValue input (pos+1)) e.character (span e.offset (e.offset+e.character.utf8Size)) →
      ReturnsIn (atomWorld img d) atomCode (extra+9) 15 s P) :
    ReturnsIn (atomWorld img d) atomCode 27 9 (atomPrefixStore input pos start cfg seen e) P := by
  have ns : (e.character.toNat == 92) = false := charNatNe plain
  by_cases close : e.character = ']'
  · have yes : seen = true := notLeadingClose.resolve_left (by simp [close])
    atom_step 9 [atomPrefixStore,atomFrame,close]
    atom_step 10 [atomPrefixStore,atomFrame,yes]
    atom_step 13 [atomPrefixStore,atomFrame,ns,close]
    refine rest _ 15 ?_
    simp [atomReady,atomPrefixStore,atomFrame,ownerSlot,dropSlot,parserRef,close]
  · have nc : (e.character.toNat == 93) = false := charNatNe close
    atom_step 9 [atomPrefixStore,atomFrame,nc]
    atom_step 13 [atomPrefixStore,atomFrame,ns]
    refine rest _ 16 ?_
    simp [atomReady,atomPrefixStore,atomFrame,ownerSlot,dropSlot,parserRef]

theorem escapeDispatch (img : Array String) (d : AtomDeps) (input : String) (pos start : Nat)
    (cfg : Val) (seen : Bool) (e : Entry) (P : Store → Prop) (slash : e.character = '\\')
    (rest : ∀ s extra, atomReady s (ownerValue input (pos+1)) e.character (span e.offset (e.offset+e.character.utf8Size)) →
      ReturnsIn (atomWorld img d) atomCode (extra+9) 14 s P) :
    ReturnsIn (atomWorld img d) atomCode 27 9 (atomPrefixStore input pos start cfg seen e) P := by
  atom_step 9 [atomPrefixStore,atomFrame,slash]
  atom_step 13 [atomPrefixStore,atomFrame,slash]
  refine rest _ 16 ?_
  simp [atomReady,atomPrefixStore,atomFrame,ownerSlot,dropSlot,parserRef,slash]

theorem atomRawOk {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (input : String) (pos start : Nat) (cfg kind childSpan out : Val) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64)
    (plain : e.character ≠ '\\') (notLeadingClose : e.character ≠ ']' ∨ seen = true)
    (literal : d.literal (ownerValue input (pos+1)) e.character (span e.offset (e.offset+e.character.utf8Size)) =
      some (ok (.node "Expr" [kind,childSpan])))
    (made : d.classLiteral e.character (span e.offset (e.offset+e.character.utf8Size)) = some out) :
    runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (ok out,ownerValue input (pos+1),dropOne (.ref 37 []) (.node "Expr" [kind,childSpan])) := by
  apply audit_of_returns checked
  refine atomPrefix d cursorOk spanOk input pos start cfg seen e read len posFits spanFits _ ?_
  refine rawDispatch img d input pos start cfg seen e _ plain notLeadingClose ?_
  intro s extra ready
  exact rawTailOk img d s (extra+2) _ _ _ kind childSpan out ready literal made

theorem atomRawErr {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (input : String) (pos start : Nat) (cfg reason : Val) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64)
    (plain : e.character ≠ '\\') (notLeadingClose : e.character ≠ ']' ∨ seen = true)
    (literal : d.literal (ownerValue input (pos+1)) e.character (span e.offset (e.offset+e.character.utf8Size)) =
      some (err reason)) :
    runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (err reason,ownerValue input (pos+1),dropLogStart) := by
  apply audit_of_returns checked
  refine atomPrefix d cursorOk spanOk input pos start cfg seen e read len posFits spanFits _ ?_
  refine rawDispatch img d input pos start cfg seen e _ plain notLeadingClose ?_
  intro s extra ready
  exact rawTailErr img d s (extra+4) _ _ _ reason ready literal

theorem atomEscapeErr {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (input : String) (pos start : Nat) (cfg next reason : Val) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64) (slash : e.character = '\\')
    (escaped : d.escape (ownerValue input (pos+1)) = some (err reason,next)) :
    runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (err reason,next,dropLogStart) := by
  apply audit_of_returns checked
  refine atomPrefix d cursorOk spanOk input pos start cfg seen e read len posFits spanFits _ ?_
  refine escapeDispatch img d input pos start cfg seen e _ slash ?_
  intro s extra ready
  exact escapeTailErr img d s (extra+4) _ next reason _ _ ready escaped

theorem atomEscapeSet {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (input : String) (pos start : Nat) (cfg next set childSpan : Val) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64) (slash : e.character = '\\')
    (escaped : d.escape (ownerValue input (pos+1)) =
      some (ok (.node "Expr" [.node "CharSet" [set],childSpan]),next)) :
    runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (ok (atomValue set (opt none) childSpan),next,dropLogStart) := by
  apply audit_of_returns checked
  refine atomPrefix d cursorOk spanOk input pos start cfg seen e read len posFits spanFits _ ?_
  refine escapeDispatch img d input pos start cfg seen e _ slash ?_
  intro s extra ready
  exact escapeTailSet img d s (extra+2) _ next set childSpan _ _ ready escaped

theorem atomEscapeLiteral {img : Array String} (d : AtomDeps) (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (input : String) (pos start : Nat) (cfg next childSpan out : Val) (c : Char) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64) (slash : e.character = '\\')
    (escaped : d.escape (ownerValue input (pos+1)) =
      some (ok (.node "Expr" [.node "Literal" [.char c],childSpan]),next))
    (made : d.classLiteral c childSpan = some out) :
    runAtomAudit img d (ownerValue input pos) cfg start seen =
      some (ok out,next,dropOne (.ref 21 [0]) (.node "Literal" [.char c])) := by
  apply audit_of_returns checked
  refine atomPrefix d cursorOk spanOk input pos start cfg seen e read len posFits spanFits _ ?_
  refine escapeDispatch img d input pos start cfg seen e _ slash ?_
  intro s extra ready
  exact escapeTailLiteral img d s extra _ next childSpan out _ c _ ready escaped made

end RegexRel.OneReader.ClassParser
