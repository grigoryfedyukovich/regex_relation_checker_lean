import RegexRel.OneReader.ClassParserConcreteAtom
import RegexRel.OneReader.ClassParserTokenModel

/-! A successful source-model leaf can be replayed with an explicit
atom-local owner-drop record. The literal payload stores a scalar singleton;
a character-set payload stores the compiled normalized set vector. -/
namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RegexSourceLanguage (Policy Escape ClassToken acceptsChar)
open RustParserLeaves (ReadLeaf parseClassAtom)
open RustCharsetPrimitives (u32Max)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure AtomReadyGate (img : Array String) : Prop where
  body : atomCheck img = true
  cursor : LinkedBodies.check img = true
  span : Leaves.Id.spanNew.capture.check img = true
  literal : EscapeLiteral.literalGate img = true
  make : EscapeLiteral.classLiteralGate img = true

def auditedAtom (img : Array String) (p : Policy) (fields : List Val) (input : String)
    (pos start : Nat) (seen : Bool) (leaf : ReadLeaf) : Prop :=
  ∃ log : List Val, runAtomAudit img (checkedAtomDeps img (cfgValue p.alphabet fields))
    (ownerValue input pos) (cfgValue p.alphabet fields) start seen =
      some (encodedLeaf p leaf,ownerValue input leaf.next,.node "DropLog" log)

theorem rawLeaf_audited {img : Array String} (g : AtomReadyGate img)
    (p : Policy) (fields : List Val) (input : String) (pos classStart : Nat) (seen : Bool) (e : Entry)
    (read : peek input pos = some e) (plain : e.character ≠ '\\')
    (len : (charIndices input).length < 2^64) (posFits : pos < 2^64) (byteFits : input.utf8ByteSize < 2^64)
    (leaf : ReadLeaf) (parsed : parseClassAtom p (!seen) input classStart pos = .ok leaf) :
    auditedAtom img p fields input pos (currentOffset input classStart) seen leaf := by
  let cfg := cfgValue p.alphabet fields
  let d := checkedAtomDeps img cfg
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
    have made : d.classLiteral ']' (span e.offset (e.offset+1)) =
        some (EscapeLiteral.classLiteralValue ']' (span e.offset (e.offset+1))) := EscapeLiteral.classLiteral_exact g.make _ _
    have ran := atomLeadingClose d g.body g.cursor g.span input pos
      (currentOffset input classStart) e.offset cfg _ (by rw [←re]; exact read) len posFits
      (by simpa [width] using room) made
    have eq : leaf = ⟨.literal ']',sourceSpan input pos (pos+1),pos+1⟩ := by
      simpa [parseClassAtom,read,close] using parsed.symm
    subst leaf
    exact ⟨[],by simpa [auditedAtom,encodedLeaf,spanEq,width,dropLogStart,d,cfg] using ran⟩
  · have notLead : e.character ≠ ']' ∨ seen = true := by
      by_cases close : e.character = ']'
      · right; cases seen <;> simp_all
      · exact Or.inl close
    have failLead : ¬(e.character = ']' ∧ !seen = true) := by
      intro h; apply leading; exact ⟨h.1,by simpa using h.2⟩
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
      let sp := span e.offset (e.offset+e.character.utf8Size)
      have litRaw : d.literal (ownerValue input (pos+1)) e.character sp =
          some (EscapeLiteral.literalOutput p.alphabet e.character e.offset (e.offset+e.character.utf8Size)) :=
        EscapeLiteral.literal_exact g.literal p.alphabet _ _ _ _ fields _ _ _
      have lit : d.literal (ownerValue input (pos+1)) e.character sp =
          some (ok (.node "Expr" [.node "Literal" [.char e.character],sp])) := by
        simpa [EscapeLiteral.literalOutput,allowed,EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,span,ok,sp] using litRaw
      have made : d.classLiteral e.character sp = some (EscapeLiteral.classLiteralValue e.character sp) :=
        EscapeLiteral.classLiteral_exact g.make _ _
      have ran := atomRawOk d g.body g.cursor g.span input pos (currentOffset input classStart) cfg
        (.node "Literal" [.char e.character]) sp _ seen e read len posFits room plain notLead lit made
      exact ⟨[.node "Drop" [.ref 37 [],.node "Expr" [.node "Literal" [.char e.character],sp]]],
        by simpa [encodedLeaf,spanEq,dropOne,d,cfg,sp] using ran⟩
    next => contradiction

end RegexRel.OneReader.ClassParser
