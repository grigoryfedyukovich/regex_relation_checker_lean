import RegexRel.OneReader.ClassParserAtomModel

/-! Compose the compiled escape child on the successful leaf route.
The local bridge states its exact result at the actual child cursor; it is
discharged by the independent escape-body proof in the final caller. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy acceptsChar Escape)
open RustParserLeaves (ReadLeaf parseClassAtom)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def EscapeSuccessBridge (img : Array String) : Prop :=
  ∀ (mode : Alphabet) (fields : List Val) (input : String) (pos : Nat) (prior current : Entry),
    peek input pos = some prior → peek input (pos+1) = some current →
    (charIndices input).length < 2^64 → pos+1 < 2^64 → input.utf8ByteSize < 2^64 →
    EscapeLiteral.invokeEscape img (ownerValue input (pos+1)) (cfgValue mode fields) true =
      some (EscapeLiteral.escapeOutput mode true current.character (currentOffset input pos) (currentOffset input (pos+2)),
        ownerValue input (pos+2))

theorem escapedLeaf_audited {img : Array String} (g : AtomReadyGate img)
    (bridge : EscapeSuccessBridge img)
    (p : Policy) (fields : List Val) (input : String) (pos classStart : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (slash : e.character = '\\')
    (len : (charIndices input).length < 2^64) (posFits : pos+1 < 2^64) (byteFits : input.utf8ByteSize < 2^64)
    (leaf : ReadLeaf) (parsed : parseClassAtom p (!seen) input classStart pos = .ok leaf) :
    auditedAtom img p fields input pos (currentOffset input classStart) seen leaf := by
  let cfg := cfgValue p.alphabet fields
  let d := checkedAtomDeps img cfg
  rw [RustParserLeaves.slash_class_atom p (!seen) input classStart pos e read slash] at parsed
  unfold RustParserLeaves.parseEscape at parsed
  cases next : peek input (pos+1) with
  | none => simp [next] at parsed
  | some current =>
    simp only [next] at parsed
    have step := bump_success input pos e read
    have room : e.offset+e.character.utf8Size < 2^64 := by
      rw [← step.2.2.2.1]
      exact lt_of_le_of_lt (offset_bounded input (pos+1)) byteFits
    have escaped := bridge p.alphabet fields input pos e current read next len posFits byteFits
    have posPred : pos+1-1 = pos := by omega
    rw [posPred] at parsed
    let lo := currentOffset input pos
    let hi := currentOffset input (pos+2)
    let sp := span lo hi
    cases classified : RegexSourceLanguage.escape true current.character with
    | error reason => simp [classified] at parsed
    | ok result =>
      cases result with
      | charSet set =>
        simp only [classified,Except.ok.injEq] at parsed
        subst leaf
        have esc : d.escape (ownerValue input (pos+1)) =
            some (ok (.node "Expr" [.node "CharSet" [CharSets.charset (RustCharsetAlphabet.encodeClass p.alphabet set)],sp]),
              ownerValue input (pos+2)) := by
          simpa [EscapeLiteral.escapeOutput,classified,EscapeLiteral.setValue,Decimal.okVal,FrontendErrors.span,
            span,ok,d,cfg,checkedAtomDeps,sp,lo,hi] using escaped
        have ran := atomEscapeSet d g.body g.cursor g.span input pos (currentOffset input classStart) cfg
          _ _ sp seen e read len (by omega) room slash esc
        exact ⟨[],by simpa [encodedLeaf,sourceSpan,dropLogStart,d,cfg,sp,lo,hi] using ran⟩
      | literal c =>
        simp only [classified,RustParserLeaves.literal] at parsed
        split at parsed
        next admits =>
          have equal := Except.ok.inj parsed
          subst leaf
          have allowed : (p.alphabet == .ascii && decide (127 < c.toNat)) = false := by
            rw [EscapeLiteral.admitted_iff] at admits
            cases h : (p.alphabet == .ascii && decide (127 < c.toNat)) <;> simp [h] at admits ⊢
          have esc : d.escape (ownerValue input (pos+1)) =
              some (ok (.node "Expr" [.node "Literal" [.char c],sp]),ownerValue input (pos+2)) := by
            simpa [EscapeLiteral.escapeOutput,classified,allowed,EscapeLiteral.literalValue,Decimal.okVal,
              FrontendErrors.span,span,ok,d,cfg,checkedAtomDeps,sp,lo,hi] using escaped
          have made : d.classLiteral c sp = some (EscapeLiteral.classLiteralValue c sp) :=
            EscapeLiteral.classLiteral_exact g.make _ _
          have ran := atomEscapeLiteral d g.body g.cursor g.span input pos (currentOffset input classStart) cfg
            _ sp _ c seen e read len (by omega) room slash esc made
          exact ⟨[.node "Drop" [.ref 21 [0],.node "Literal" [.char c]]],
            by simpa [encodedLeaf,sourceSpan,dropOne,d,cfg,sp,lo,hi] using ran⟩
        next => contradiction

theorem leaf_audited {img : Array String} (g : AtomReadyGate img) (bridge : EscapeSuccessBridge img)
    (p : Policy) (fields : List Val) (input : String) (pos classStart : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (posFits : pos+1 < 2^64) (byteFits : input.utf8ByteSize < 2^64)
    (leaf : ReadLeaf) (parsed : parseClassAtom p (!seen) input classStart pos = .ok leaf) :
    auditedAtom img p fields input pos (currentOffset input classStart) seen leaf := by
  cases read : peek input pos with
  | none => simp [parseClassAtom,read] at parsed
  | some e =>
    by_cases slash : e.character = '\\'
    · exact escapedLeaf_audited g bridge p fields input pos classStart seen e read slash len posFits byteFits leaf parsed
    · exact rawLeaf_audited g p fields input pos classStart seen e read slash len (by omega) byteFits leaf parsed

theorem linkedLeaf {img : Array String} (g : AtomReadyGate img) (bridge : EscapeSuccessBridge img)
    (p : Policy) (fields : List Val) (input : String) (pos classStart : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (posFits : pos+1 < 2^64) (byteFits : input.utf8ByteSize < 2^64)
    (leaf : ReadLeaf) (parsed : parseClassAtom p (!seen) input classStart pos = .ok leaf) :
    checkedAtom img (ownerValue input pos) (cfgValue p.alphabet fields) (currentOffset input classStart) seen =
      some (encodedLeaf p leaf,ownerValue input leaf.next) := by
  obtain ⟨log,ran⟩ := leaf_audited g bridge p fields input pos classStart seen len posFits byteFits leaf parsed
  simp [checkedAtom,runAtom,ran]

end RegexRel.OneReader.ClassParser
