import RegexRel.OneReader.ParserAtomNextGroupSourceSpec

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem eofSpecModel (p : Policy) (input : String) (pos : Nat)
    (inner : Nat → ParserSites.Result Parsed) (read : peek input pos = none) :
    atomModelResult (ParserSites.atomStep p input inner pos)
      (err (Decimal.syntaxValue "expected a regex atom" input.utf8ByteSize input.utf8ByteSize)) pos := by
  simp [ParserSites.atomStep,nextChar,read,ParserSites.abortAt,RustParserRecursive.fuelRefusal,
    sourceSpan,currentOffset,atomModelResult,Brace.rawError,MatchCLI.place,FrontendErrors.error,FrontendErrors.absent,Decimal.syntaxValue]

theorem runAtomEofModel {img : Array String} (gate : groupCheck img = true)
    (p : Policy) (input : String) (pos : Nat) (a b c : Val) (rest : List Val)
    (alt : AltCall) (inner : Nat → ParserSites.Result Parsed)
    (read : peek input pos = none) (len : (charIndices input).length < 2^64) (fits : pos < 2^64) :
    ∃ out fuel, atomModelResult (ParserSites.atomStep p input inner pos) out pos ∧
      ∀ extra, runAtomWithAlt img 0 0 (fuel+extra) alt (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) = some (out,ownerValue input pos) := by
  have base : readyCheck img = true := by simp only [groupCheck,Bool.and_eq_true] at gate; exact gate.1.1
  obtain ⟨fuel,ran⟩ := runLeafEofChecked base 0 0 input pos (leafCfg p.alphabet a b c p.dotMatchesNewline rest) read len fits
  exact ⟨_,fuel,eofSpecModel p input pos inner read,
    leafIntoGroup gate 0 0 fuel alt _ _ _ _ (by simpa using ran 0)⟩

end RegexRel.OneReader.ParserAtomLeaves
