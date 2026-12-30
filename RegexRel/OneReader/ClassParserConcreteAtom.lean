import RegexRel.OneReader.ClassParserConcrete
import RegexRel.OneReader.ClassParserAtomDispatch
import RegexRel.OneReader.EscapeLiteralFacts

/-! Discharge ordinary atom child-call obligations against the real pinned
child interpreters and link their result to the inherited source leaf model. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy acceptsChar)
open RustParserLeaves (ReadLeaf parseClassAtom)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

def cfgValue (mode : Alphabet) (fields : List Val) : Val := .node "Config" (ScalarIntervals.tag mode :: fields)

def rawAtomOutput (mode : Alphabet) (c : Char) (lo hi : Nat) : Val :=
  if mode == .ascii && decide (127 < c.toNat) then EscapeLiteral.rejectedLiteral c lo hi
  else ok (EscapeLiteral.classLiteralValue c (span lo hi))

theorem checkedAtomRaw {img : Array String} (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (litOk : EscapeLiteral.literalGate img = true) (makeOk : EscapeLiteral.classLiteralGate img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64)
    (plain : e.character ≠ '\\') (notLeading : e.character ≠ ']' ∨ seen = true) :
    checkedAtom img (ownerValue input pos) (cfgValue mode fields) start seen =
      some (rawAtomOutput mode e.character e.offset (e.offset+e.character.utf8Size),ownerValue input (pos+1)) := by
  let cfg := cfgValue mode fields
  let d := checkedAtomDeps img cfg
  let sp := span e.offset (e.offset+e.character.utf8Size)
  have lit : d.literal (ownerValue input (pos+1)) e.character sp =
      some (EscapeLiteral.literalOutput mode e.character e.offset (e.offset+e.character.utf8Size)) :=
    EscapeLiteral.literal_exact litOk mode _ _ _ _ fields _ _ _
  have made : d.classLiteral e.character sp = some (EscapeLiteral.classLiteralValue e.character sp) :=
    EscapeLiteral.classLiteral_exact makeOk _ _
  by_cases bad : (mode == .ascii && decide (127 < e.character.toNat)) = true
  · have lit' : d.literal (ownerValue input (pos+1)) e.character sp =
      some (EscapeLiteral.rejectedLiteral e.character e.offset (e.offset+e.character.utf8Size)) := by
      simpa [EscapeLiteral.literalOutput,bad] using lit
    have ran := atomRawErr d checked cursorOk spanOk input pos start cfg _ seen e read len posFits spanFits plain notLeading lit'
    simp [checkedAtom,runAtom,rawAtomOutput,bad,ran,d,cfg] <;> rfl
  · have lit' : d.literal (ownerValue input (pos+1)) e.character sp =
      some (ok (.node "Expr" [.node "Literal" [.char e.character],sp])) := by
      simpa [EscapeLiteral.literalOutput,bad,EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,span,ok,sp] using lit
    have ran := atomRawOk d checked cursorOk spanOk input pos start cfg
      (.node "Literal" [.char e.character]) sp _ seen e read len posFits spanFits plain notLeading lit' made
    simp [checkedAtom,runAtom,rawAtomOutput,bad,ran,d,cfg,sp]

theorem checkedAtomLeading {img : Array String} (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (makeOk : EscapeLiteral.classLiteralGate img = true) (cfg : Val)
    (input : String) (pos start off : Nat) (read : peek input pos = some ⟨off,']'⟩)
    (len : (charIndices input).length < 2^64) (posFits : pos < 2^64) (spanFits : off+1 < 2^64) :
    checkedAtom img (ownerValue input pos) cfg start false =
      some (ok (EscapeLiteral.classLiteralValue ']' (span off (off+1))),ownerValue input (pos+1)) := by
  let d := checkedAtomDeps img cfg
  have made : d.classLiteral ']' (span off (off+1)) =
    some (EscapeLiteral.classLiteralValue ']' (span off (off+1))) := EscapeLiteral.classLiteral_exact makeOk _ _
  have ran := atomLeadingClose d checked cursorOk spanOk input pos start off cfg _ read len posFits spanFits made
  simp [checkedAtom,runAtom,ran,d]

theorem checkedAtomEof {img : Array String} (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (closureOk : EscapeLiteralCode.classEofCheck img = true)
    (errorsOk : Decimal.errorsCheck img = true) (cfg : Val) (input : String) (pos start : Nat)
    (seen : Bool) (read : peek input pos = none)
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    checkedAtom img (ownerValue input pos) cfg start seen =
      some (err (Decimal.syntaxValue "unterminated character class" start input.utf8ByteSize),ownerValue input pos) := by
  let d := checkedAtomDeps img cfg
  have missing : d.eof input start = some (Decimal.syntaxValue "unterminated character class" start input.utf8ByteSize) :=
    EscapeLiteral.classEof_exact closureOk errorsOk _ _
  have ran := atomEof d checked cursorOk input pos start cfg _ seen read len fits missing
  simp [checkedAtom,runAtom,ran,d]

def encodedLeaf (p : Policy) (leaf : ReadLeaf) : Val :=
  ok (match leaf.lexical with
    | .literal c => EscapeLiteral.classLiteralValue c (span leaf.span.start leaf.span.stop)
    | .charSet set => atomValue (CharSets.charset (RustCharsetAlphabet.encodeClass p.alphabet set)) (opt none)
      (span leaf.span.start leaf.span.stop))

/-- Success with a non-escape token is exactly the old leaf parser model,
including byte span, singleton class, and scalar cursor. -/
theorem rawLeaf_linked {img : Array String} (checked : atomCheck img = true)
    (cursorOk : LinkedBodies.check img = true) (spanOk : Leaves.Id.spanNew.capture.check img = true)
    (litOk : EscapeLiteral.literalGate img = true) (makeOk : EscapeLiteral.classLiteralGate img = true)
    (p : Policy) (fields : List Val) (input : String) (pos classStart : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (plain : e.character ≠ '\\')
    (len : (charIndices input).length < 2^64) (posFits : pos < 2^64) (byteFits : input.utf8ByteSize < 2^64)
    (leaf : ReadLeaf) (parsed : parseClassAtom p (!seen) input classStart pos = .ok leaf) :
    checkedAtom img (ownerValue input pos) (cfgValue p.alphabet fields) (currentOffset input classStart) seen =
      some (encodedLeaf p leaf,ownerValue input leaf.next) := by
  have step := bump_success input pos e read
  have spanEq : sourceSpan input pos (pos+1) = ⟨e.offset,e.offset+e.character.utf8Size⟩ := by
    simp [sourceSpan,step.2.2.1,step.2.2.2.1]
  have room : e.offset+e.character.utf8Size < 2^64 := by
    rw [← step.2.2.2.1]
    exact lt_of_le_of_lt (offset_bounded input (pos+1)) byteFits
  by_cases leading : e.character = ']' ∧ seen = false
  · obtain ⟨close,first⟩ := leading
    subst seen
    have re : e = ⟨e.offset,']'⟩ := by cases e; simp_all
    have width : e.character.utf8Size = 1 := by simp [close]; rfl
    have done := checkedAtomLeading checked cursorOk spanOk makeOk (cfgValue p.alphabet fields) input pos
      (currentOffset input classStart) e.offset (by rw [←re]; exact read) len posFits (by simpa [width] using room)
    have eq : leaf = ⟨.literal ']',sourceSpan input pos (pos+1),pos+1⟩ := by
      simpa [parseClassAtom,read,close] using parsed.symm
    subst leaf
    simpa [encodedLeaf,spanEq,width] using done
  · have notLead : e.character ≠ ']' ∨ seen = true := by
      by_cases close : e.character = ']'
      · right
        cases seen <;> simp_all
      · exact Or.inl close
    have failLead : ¬(e.character = ']' ∧ !seen = true) := by
      intro h
      apply leading
      exact ⟨h.1,by simpa using h.2⟩
    have okLit : RustParserLeaves.literal p e.character (sourceSpan input pos (pos+1)) (pos+1) = .ok leaf := by
      simpa [parseClassAtom,read,leading,failLead,plain] using parsed
    unfold RustParserLeaves.literal at okLit
    split at okLit
    next admits =>
      have eq := Except.ok.inj okLit
      subst leaf
      have allowed : (p.alphabet == .ascii && decide (127 < e.character.toNat)) = false := by
        rw [EscapeLiteral.admitted_iff] at admits
        cases h : (p.alphabet == .ascii && decide (127 < e.character.toNat)) <;> simp [h] at admits ⊢
      have done := checkedAtomRaw checked cursorOk spanOk litOk makeOk p.alphabet fields input pos
        (currentOffset input classStart) seen e read len posFits room plain notLead
      simpa [rawAtomOutput,allowed,encodedLeaf,spanEq] using done
    next => contradiction

end RegexRel.OneReader.ClassParser
