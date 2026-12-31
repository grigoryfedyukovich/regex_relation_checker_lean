import RegexRel.OneReader.ParserAtomLeavesWorld

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream

def leafTarget (c : Char) : Nat :=
  if c.toNat = 40 then 17 else if c.toNat = 91 then 16 else if c.toNat = 46 then 15
  else if c.toNat = 92 then 14 else if c.toNat = 94 then 13 else if c.toNat = 36 then 12
  else if c.toNat = 42 then 11 else if c.toNat = 43 then 11 else if c.toNat = 63 then 11
  else if c.toNat = 123 then 11 else if c.toNat = 41 then 10 else 9

def leafSpec (mode : Alphabet) (newline : Bool) (input : String) (pos : Nat) : Option (Val × Nat) :=
  match peek input pos with
  | none => some (err (Decimal.syntaxValue "expected a regex atom" input.utf8ByteSize input.utf8ByteSize),pos)
  | some e =>
    let hi := e.offset+e.character.utf8Size
    match leafTarget e.character with
    | 9 => some (EscapeLiteral.literalOutput mode e.character e.offset hi,pos+1)
    | 10 => some (err (FrontendErrors.error (.node "Syntax" []) "unmatched ')'" e.offset hi FrontendErrors.absent),pos+1)
    | 11 => some (err (FrontendErrors.error (.node "Syntax" []) (quantifierMessage e.character) e.offset hi FrontendErrors.absent),pos+1)
    | 12 => some (ok (expr (.node "AnchorEnd" []) e.offset hi),pos+1)
    | 13 => some (ok (expr (.node "AnchorStart" []) e.offset hi),pos+1)
    | 14 => some (EscapeLiteral.escapeSpec mode false input (pos+1),(bump input (pos+1)).2)
    | 15 => some (ok (expr (.node "CharSet" [EscapeLiteral.Adjacent.anyOut mode newline]) e.offset hi),pos+1)
    | 16 => classSpec mode input (pos+1) e.offset
    | _ => none

theorem leafTarget_range (c : Char) : 9 ≤ leafTarget c ∧ leafTarget c ≤ 17 := by
  unfold leafTarget
  repeat' first | split | omega

end RegexRel.OneReader.ParserAtomLeaves
