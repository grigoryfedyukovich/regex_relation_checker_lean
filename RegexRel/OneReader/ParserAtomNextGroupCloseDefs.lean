import RegexRel.OneReader.ParserAtomNextGroupWorld

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131)
open RustParserStream
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

/-- Independent diagnostic/result logic after the recursively produced child.
The closing bump is a real consumed character even on a mismatched closer. -/
def closeSpec (input : String) (pos start : Nat) (kind : Val) : Val × Nat :=
  match peek input pos with
  | none => (err (FrontendErrors.error (.node "Syntax" []) "unterminated group" start input.utf8ByteSize FrontendErrors.absent),pos)
  | some e =>
    if e.character = ')' then (ok (expr kind start (e.offset+1)),pos+1)
    else (err (FrontendErrors.error (.node "Syntax" []) (closeMessage e.character) e.offset
      (e.offset+e.character.utf8Size) FrontendErrors.absent),pos+1)

/-- The drop records the destroyed inner Expr and retires its actual place. -/
def groupDropPost (v : Val) (s : Store) : Prop :=
  s 28 = .released ∧
  s dropSlot = .node "DropLog" [.node "Drop" [.ref 28 [],v]]

theorem returnsWeaken {w code pc s P Q} (r : Returns w code pc s P)
    (imp : ∀ t, P t → Q t) : Returns w code pc s Q := by
  obtain ⟨n,t,h,ran⟩ := r
  exact ⟨n,t,imp t h,ran⟩


end RegexRel.OneReader.ParserAtomLeaves
