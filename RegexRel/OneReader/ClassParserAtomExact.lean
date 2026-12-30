import RegexRel.OneReader.ClassParserEscapedModel

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Escape Policy)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def escapeAt (mode : Alphabet) (input : String) (pos : Nat) : Val :=
  match peek input (pos+1) with
  | none => err (Decimal.syntaxValue "trailing backslash" (currentOffset input pos) input.utf8ByteSize)
  | some e => EscapeLiteral.escapeOutput mode true e.character (currentOffset input pos) (currentOffset input (pos+2))

def escapeNext (input : String) (pos : Nat) : Nat := (bump input (pos+1)).2

def EscapeTotalBridge (img : Array String) : Prop :=
  ∀ (mode : Alphabet) (fields : List Val) (input : String) (pos : Nat) (prior : Entry),
    peek input pos = some prior → (charIndices input).length < 2^64 → pos+1 < 2^64 →
    input.utf8ByteSize < 2^64 →
    EscapeLiteral.invokeEscape img (ownerValue input (pos+1)) (cfgValue mode fields) true =
      some (escapeAt mode input pos,ownerValue input (escapeNext input pos))

theorem total_to_success {img : Array String} (bridge : EscapeTotalBridge img) : EscapeSuccessBridge img := by
  intro mode fields input pos prior current read next len fit bytes
  simpa [escapeAt,escapeNext,bump,next,Nat.add_assoc] using bridge mode fields input pos prior read len fit bytes

def liftEscapeAtom : Val → Val
  | .node "Err" [reason] => err reason
  | .node "Ok" [.node "Expr" [.node "Literal" [.char c],sp]] =>
    ok (EscapeLiteral.classLiteralValue c sp)
  | .node "Ok" [.node "Expr" [.node "CharSet" [set],sp]] =>
    ok (atomValue set (opt none) sp)
  | _ => .released

def atomSpec (mode : Alphabet) (input : String) (pos start : Nat) (seen : Bool) : Val × Val :=
  match peek input pos with
  | none => (err (Decimal.syntaxValue "unterminated character class" start input.utf8ByteSize),ownerValue input pos)
  | some e =>
    if e.character = ']' ∧ seen = false then
      (ok (EscapeLiteral.classLiteralValue ']' (span e.offset (e.offset+1))),ownerValue input (pos+1))
    else if e.character = '\\' then
      (liftEscapeAtom (escapeAt mode input pos),ownerValue input (escapeNext input pos))
    else (rawAtomOutput mode e.character e.offset (e.offset+e.character.utf8Size),ownerValue input (pos+1))

theorem refusedEscape_shape (d : RegexSourceLanguage.Diagnostic) (c : Char) (lo hi : Nat) :
    ∃ reason, EscapeLiteral.refusedEscape d c lo hi = err reason := by
  cases d <;> simp [EscapeLiteral.refusedEscape,EscapeLiteral.unsupportedValue,EscapeLiteral.rejectedLiteral,
    Decimal.errVal,err] <;> rfl

theorem escapedAtom_auditExact {img : Array String} (g : AtomReadyGate img)
    (bridge : EscapeTotalBridge img)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (slash : e.character = '\\')
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    ∃ log : List Val, runAtomAudit img (checkedAtomDeps img (cfgValue mode fields))
      (ownerValue input pos) (cfgValue mode fields) start seen =
        some (liftEscapeAtom (escapeAt mode input pos),ownerValue input (escapeNext input pos),.node "DropLog" log) := by
  let cfg := cfgValue mode fields
  let d := checkedAtomDeps img cfg
  have step := bump_success input pos e read
  have width : e.offset+e.character.utf8Size < 2^64 := by
    rw [←step.2.2.2.1]; exact (offset_bounded input _).trans_lt bytes
  have applied := bridge mode fields input pos e read len fits bytes
  let finish := escapeNext input pos
  cases next : peek input (pos+1) with
  | none =>
    let reason := Decimal.syntaxValue "trailing backslash" (currentOffset input pos) input.utf8ByteSize
    have child : d.escape (ownerValue input (pos+1)) = some (err reason,ownerValue input finish) := by
      simpa [d,cfg,checkedAtomDeps,escapeAt,next,reason] using applied
    have ran := atomEscapeErr d g.body g.cursor g.span input pos start cfg _ _ seen e read len (by omega) width slash child
    simp [ran,d,cfg,dropLogStart,dropOne,err,escapeAt,next,liftEscapeAtom,reason,finish]
  | some entry =>
    let lo := currentOffset input pos
    let hi := currentOffset input (pos+2)
    let sp := span lo hi
    cases classified : RegexSourceLanguage.escape true entry.character with
    | error diag =>
      obtain ⟨reason,reasonEq⟩ := refusedEscape_shape diag entry.character lo hi
      have child : d.escape (ownerValue input (pos+1)) = some (err reason,ownerValue input finish) := by
        simpa [d,cfg,checkedAtomDeps,escapeAt,next,EscapeLiteral.escapeOutput,classified,reasonEq,lo,hi] using applied
      have ran := atomEscapeErr d g.body g.cursor g.span input pos start cfg _ _ seen e read len (by omega) width slash child
      simp [ran,d,cfg,dropLogStart,dropOne,err,escapeAt,next,EscapeLiteral.escapeOutput,classified,reasonEq,liftEscapeAtom,finish,lo,hi]
    | ok result =>
      cases result with
      | charSet set =>
        let value := CharSets.charset (RustCharsetAlphabet.encodeClass mode set)
        have child : d.escape (ownerValue input (pos+1)) =
            some (ok (.node "Expr" [.node "CharSet" [value],sp]),ownerValue input finish) := by
          simpa [d,cfg,checkedAtomDeps,escapeAt,next,EscapeLiteral.escapeOutput,classified,EscapeLiteral.setValue,
            Decimal.okVal,FrontendErrors.span,span,ok,value,sp,lo,hi] using applied
        have ran := atomEscapeSet d g.body g.cursor g.span input pos start cfg _ value sp seen e read len (by omega) width slash child
        simp [ran,d,cfg,dropLogStart,dropOne,err,escapeAt,next,EscapeLiteral.escapeOutput,classified,EscapeLiteral.setValue,
          Decimal.okVal,FrontendErrors.span,span,ok,value,sp,lo,hi,liftEscapeAtom,finish]
      | literal c =>
        by_cases rejected : (mode == .ascii && decide (127 < c.toNat)) = true
        · have child : d.escape (ownerValue input (pos+1)) =
              some (EscapeLiteral.rejectedLiteral c lo hi,ownerValue input finish) := by
            simpa [d,cfg,checkedAtomDeps,escapeAt,next,EscapeLiteral.escapeOutput,classified,rejected,lo,hi] using applied
          let error := FrontendErrors.error (.node "Unsupported" []) (EscapeLiteral.literalMessage c) lo hi
            (FrontendErrors.present EscapeLiteral.unicodeHint)
          have eq : EscapeLiteral.rejectedLiteral c lo hi = err error := rfl
          rw [eq] at child
          have ran := atomEscapeErr d g.body g.cursor g.span input pos start cfg _ _ seen e read len (by omega) width slash child
          simp [ran,d,cfg,dropLogStart,dropOne,err,escapeAt,next,EscapeLiteral.escapeOutput,classified,rejected,eq,liftEscapeAtom,finish,lo,hi]
        · have child : d.escape (ownerValue input (pos+1)) =
              some (ok (.node "Expr" [.node "Literal" [.char c],sp]),ownerValue input finish) := by
            simpa [d,cfg,checkedAtomDeps,escapeAt,next,EscapeLiteral.escapeOutput,classified,rejected,
              EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,span,ok,sp,lo,hi] using applied
          have made : d.classLiteral c sp = some (EscapeLiteral.classLiteralValue c sp) := EscapeLiteral.classLiteral_exact g.make _ _
          have ran := atomEscapeLiteral d g.body g.cursor g.span input pos start cfg _ sp _ c seen e read len (by omega) width slash child made
          simp [ran,d,cfg,dropLogStart,dropOne,err,escapeAt,next,EscapeLiteral.escapeOutput,classified,rejected,
            EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,span,ok,sp,lo,hi,liftEscapeAtom,finish]

theorem escapedAtom_exact {img : Array String} (g : AtomReadyGate img)
    (bridge : EscapeTotalBridge img)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (slash : e.character = '\\')
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    checkedAtom img (ownerValue input pos) (cfgValue mode fields) start seen =
      some (liftEscapeAtom (escapeAt mode input pos),ownerValue input (escapeNext input pos)) := by
  obtain ⟨log,ran⟩ := escapedAtom_auditExact g bridge mode fields input pos start seen e read slash len fits bytes
  simp [checkedAtom,runAtom,ran]

/-- Complete atom row theorem, all successful and diagnostic paths, with a
precisely named per-child bridge discharged by the pinned escape theorem. -/
theorem atomExact {img : Array String} (g : AtomReadyGate img)
    (bridge : EscapeTotalBridge img)
    (closureOk : EscapeLiteralCode.classEofCheck img = true) (errorsOk : Decimal.errorsCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    checkedAtom img (ownerValue input pos) (cfgValue mode fields) start seen = some (atomSpec mode input pos start seen) := by
  cases read : peek input pos with
  | none =>
    simpa [atomSpec,read] using checkedAtomEof g.body g.cursor closureOk errorsOk _ input pos start seen read len (by omega)
  | some e =>
    have step := bump_success input pos e read
    have room : e.offset+e.character.utf8Size < 2^64 := by
      rw [←step.2.2.2.1]; exact (offset_bounded input _).trans_lt bytes
    by_cases leading : e.character = ']' ∧ seen = false
    · obtain ⟨close,first⟩ := leading
      subst seen
      have re : e = ⟨e.offset,']'⟩ := by cases e; simp_all
      have width : e.character.utf8Size = 1 := by simp [close]; rfl
      simpa [atomSpec,read,close] using checkedAtomLeading g.body g.cursor g.span g.make
        (cfgValue mode fields) input pos start e.offset (by rw [←re]; exact read) len (by omega) (by simpa [width] using room)
    · by_cases slash : e.character = '\\'
      · simpa [atomSpec,read,leading,slash] using escapedAtom_exact g bridge mode fields input pos start seen e read slash len fits bytes
      · have notLead : e.character ≠ ']' ∨ seen = true := by
          by_cases close : e.character = ']'
          · right; cases seen <;> simp_all
          · exact Or.inl close
        simpa [atomSpec,read,leading,slash] using checkedAtomRaw g.body g.cursor g.span g.literal g.make
          mode fields input pos start seen e read len (by omega) room slash notLead

end RegexRel.OneReader.ClassParser
