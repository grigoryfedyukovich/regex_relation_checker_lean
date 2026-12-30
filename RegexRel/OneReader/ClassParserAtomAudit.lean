import RegexRel.OneReader.ClassParserAtomExact

/-! Audited atom theorem for all results. The outer class loop can use the
actual local DropLog produced by every invocation, including error paths,
without assuming log shape or a successful atom. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Escape)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

theorem rawAtom_auditExact {img : Array String} (g : AtomReadyGate img)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (len : (charIndices input).length < 2^64)
    (posFits : pos < 2^64) (spanFits : e.offset+e.character.utf8Size < 2^64)
    (plain : e.character ≠ '\\') (notLeading : e.character ≠ ']' ∨ seen = true) :
    ∃ log : List Val, runAtomAudit img (checkedAtomDeps img (cfgValue mode fields))
      (ownerValue input pos) (cfgValue mode fields) start seen =
        some (rawAtomOutput mode e.character e.offset (e.offset+e.character.utf8Size),ownerValue input (pos+1),.node "DropLog" log) := by
  let cfg := cfgValue mode fields
  let d := checkedAtomDeps img cfg
  let sp := span e.offset (e.offset+e.character.utf8Size)
  have lit : d.literal (ownerValue input (pos+1)) e.character sp =
      some (EscapeLiteral.literalOutput mode e.character e.offset (e.offset+e.character.utf8Size)) :=
    EscapeLiteral.literal_exact g.literal mode _ _ _ _ fields _ _ _
  have made : d.classLiteral e.character sp = some (EscapeLiteral.classLiteralValue e.character sp) :=
    EscapeLiteral.classLiteral_exact g.make _ _
  by_cases bad : (mode == .ascii && decide (127 < e.character.toNat)) = true
  · let reason := FrontendErrors.error (.node "Unsupported" []) (EscapeLiteral.literalMessage e.character)
      e.offset (e.offset+e.character.utf8Size) (FrontendErrors.present EscapeLiteral.unicodeHint)
    have lit' : d.literal (ownerValue input (pos+1)) e.character sp = some (err reason) := by
      simpa [EscapeLiteral.literalOutput,bad,reason,EscapeLiteral.rejectedLiteral,EscapeLiteral.unsupportedValue,Decimal.errVal,err] using lit
    have ran := atomRawErr d g.body g.cursor g.span input pos start cfg _ seen e read len posFits spanFits plain notLeading lit'
    exact ⟨[],by simpa [dropLogStart,rawAtomOutput,bad,d,cfg,reason,EscapeLiteral.rejectedLiteral,
      EscapeLiteral.unsupportedValue,Decimal.errVal,err] using ran⟩
  · have lit' : d.literal (ownerValue input (pos+1)) e.character sp =
      some (ok (.node "Expr" [.node "Literal" [.char e.character],sp])) := by
      simpa [EscapeLiteral.literalOutput,bad,EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,span,ok,sp] using lit
    have ran := atomRawOk d g.body g.cursor g.span input pos start cfg
      (.node "Literal" [.char e.character]) sp _ seen e read len posFits spanFits plain notLeading lit' made
    exact ⟨[.node "Drop" [.ref 37 [],.node "Expr" [.node "Literal" [.char e.character],sp]]],
      by simpa [rawAtomOutput,bad,dropOne,d,cfg,sp] using ran⟩

theorem atomAuditExact {img : Array String} (g : AtomReadyGate img)
    (bridge : EscapeTotalBridge img)
    (closureOk : EscapeLiteralCode.classEofCheck img = true) (errorsOk : Decimal.errorsCheck img = true)
    (mode : Alphabet) (fields : List Val) (input : String) (pos start : Nat) (seen : Bool)
    (len : (charIndices input).length < 2^64) (fits : pos+1 < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    ∃ log : List Val, runAtomAudit img (checkedAtomDeps img (cfgValue mode fields))
      (ownerValue input pos) (cfgValue mode fields) start seen =
        some ((atomSpec mode input pos start seen).1,(atomSpec mode input pos start seen).2,.node "DropLog" log) := by
  let cfg := cfgValue mode fields
  let d := checkedAtomDeps img cfg
  cases read : peek input pos with
  | none =>
    have missing : d.eof input start = some (Decimal.syntaxValue "unterminated character class" start input.utf8ByteSize) :=
      EscapeLiteral.classEof_exact closureOk errorsOk _ _
    have ran := atomEof d g.body g.cursor input pos start cfg _ seen read len (by omega) missing
    exact ⟨[],by simpa [atomSpec,read,dropLogStart,d,cfg] using ran⟩
  | some e =>
    have step := bump_success input pos e read
    have room : e.offset+e.character.utf8Size < 2^64 := by
      rw [←step.2.2.2.1]; exact (offset_bounded input _).trans_lt bytes
    by_cases leading : e.character = ']' ∧ seen = false
    · obtain ⟨close,first⟩ := leading
      subst seen
      have re : e = ⟨e.offset,']'⟩ := by cases e; simp_all
      have width : e.character.utf8Size = 1 := by simp [close]; rfl
      have made : d.classLiteral ']' (span e.offset (e.offset+1)) =
        some (EscapeLiteral.classLiteralValue ']' (span e.offset (e.offset+1))) := EscapeLiteral.classLiteral_exact g.make _ _
      have ran := atomLeadingClose d g.body g.cursor g.span input pos start e.offset cfg _
        (by rw [←re]; exact read) len (by omega) (by simpa [width] using room) made
      exact ⟨[],by simpa [atomSpec,read,close,dropLogStart,d,cfg] using ran⟩
    · by_cases slash : e.character = '\\'
      · simpa [atomSpec,read,leading,slash] using escapedAtom_auditExact g bridge mode fields input pos start seen e read slash len fits bytes
      · have notLead : e.character ≠ ']' ∨ seen = true := by
          by_cases close : e.character = ']'
          · right; cases seen <;> simp_all
          · exact Or.inl close
        simpa [atomSpec,read,leading,slash] using rawAtom_auditExact g mode fields input pos start seen e read len (by omega) room slash notLead

def atomNext (input : String) (pos : Nat) (seen : Bool) : Nat :=
  match peek input pos with
  | none => pos
  | some e => if e.character = '\\' then escapeNext input pos else pos+1

theorem atomSpec_next (mode : Alphabet) (input : String) (pos start : Nat) (seen : Bool) :
    (atomSpec mode input pos start seen).2 = ownerValue input (atomNext input pos seen) := by
  cases read : peek input pos with
  | none => simp [atomSpec,atomNext,read]
  | some e =>
    by_cases leading : e.character = ']' ∧ seen = false
    · obtain ⟨close,first⟩ := leading
      simp [atomSpec,atomNext,read,close,first]
    · simp [atomSpec,atomNext,read,leading]; split <;> rfl

theorem atomNext_progress (input : String) (pos : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) :
    pos < atomNext input pos seen ∧ atomNext input pos seen ≤ input.toList.length := by
  have step := bump_success input pos e read
  by_cases slash : e.character = '\\'
  · cases next : peek input (pos+1) with
    | none => simp [atomNext,read,slash,escapeNext,bump,next]; omega
    | some entry =>
      have step2 := bump_success input (pos+1) entry next
      simp [atomNext,read,slash,escapeNext,bump,next]; omega
  · simp [atomNext,read,slash]; omega

/-- An atom result is either its real diagnostic, or a normalized bounded
interval vector together with a typed literal option and byte span. -/
inductive AtomShape : Val → Prop where
  | error (reason : Val) : AtomShape (err reason)
  | value (xs : List Interval) (literal : Option Char) (lo hi : Nat) (valid : AccOK xs) :
    AtomShape (ok (atomValue (CharSets.charset xs) (opt (literal.map Val.char)) (span lo hi)))

theorem atomSpec_shape (mode : Alphabet) (input : String) (pos start : Nat) (seen : Bool) :
    AtomShape (atomSpec mode input pos start seen).1 := by
  cases read : peek input pos with
  | none => simp only [atomSpec,read]; exact .error _
  | some e =>
    by_cases leading : e.character = ']' ∧ seen = false
    · simp only [atomSpec,read,leading,ite_true]
      exact .value _ (some ']') _ _ (singleAcc ']')
    · simp only [atomSpec,read,leading,ite_false]
      by_cases slash : e.character = '\\'
      · simp only [slash,ite_true,escapeAt]
        cases next : peek input (pos+1) with
        | none => simp only [next,liftEscapeAtom,err]; exact .error _
        | some entry =>
          simp only [next,EscapeLiteral.escapeOutput]
          cases classified : RegexSourceLanguage.escape true entry.character with
          | error reason =>
            obtain ⟨v,eq⟩ := refusedEscape_shape reason entry.character (currentOffset input pos) (currentOffset input (pos+2))
            change AtomShape (liftEscapeAtom (EscapeLiteral.refusedEscape reason entry.character (currentOffset input pos) (currentOffset input (pos+2))))
            rw [eq]; exact .error _
          | ok shape =>
            cases shape with
            | literal c =>
              by_cases rejected : (mode == .ascii && decide (127 < c.toNat)) = true
              · simp only [rejected,ite_true]; exact .error _
              · simp only [rejected,ite_false]; exact .value _ (some c) _ _ (singleAcc c)
            | charSet set =>
              have fit := RustParserLeaves.escape_set_fits true entry.character set classified
              have enc := RustCharsetAlphabet.encode_class_correct mode set fit
              exact .value _ none _ _ ⟨enc.1,enc.2.1⟩
      · simp only [slash,ite_false,rawAtomOutput]
        by_cases rejected : (mode == .ascii && decide (127 < e.character.toNat)) = true
        · simp only [rejected,ite_true]; exact .error _
        · simp only [rejected,ite_false]; exact .value _ (some e.character) _ _ (singleAcc e.character)

end RegexRel.OneReader.ClassParser
