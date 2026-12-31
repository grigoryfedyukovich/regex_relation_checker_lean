import RegexRel.OneReader.ParserAtomNextGroupWhole
import RegexRel.OneReader.ParserAtomNextGroupSourceSpec

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

/-- Capture-checked group atom has the old ParserSites.atomStep result,
conditional only on the direct recursive alternation refinement. Success
fixes all AST payloads and cursor; rejection fixes the raw diagnostic, and
the local atom theorem additionally records the real final cursor. -/
theorem runAtomGroupModel {img : Array String} (gate : groupCheck img = true)
    (p : Policy) (input : String) (pos : Nat) (a b c : Val) (rest : List Val)
    (alt : AltCall) (inner : Nat → ParserSites.Result Parsed) (errPos : Nat)
    (e : Entry) (read : peek input pos = some e) (opening : e.character = '(')
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (altRefines : ((peek input (pos+1)).map fun x => x.character.toNat) ≠ some 63 →
      let innerAnswer := altAnswerOfModel (inner (pos+1)) errPos
      alt (ownerValue input (pos+1)) = some (innerAnswer.out,ownerValue input innerAnswer.next) ∧
        innerAnswer.next < 2^64) :
    ∃ out stop clip classFuel fuel,
      atomModelResult (ParserSites.atomStep p input inner pos) out stop ∧
      ∀ extra, runAtomWithAlt img clip classFuel (fuel+extra) alt (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) = some (out,ownerValue input stop) := by
  let answer := altAnswerOfModel (inner (pos+1)) errPos
  have dispatch : leafTarget e.character = 17 := by rw [opening]; rfl
  obtain ⟨out,stop,clip,classFuel,fuel,spec,ran⟩ :=
    runAtomExact gate input pos p.alphabet a b c p.dotMatchesNewline rest alt answer
      len scalarFits fits bytes (fun _ _ _ ordinary => altRefines ordinary)
  have eq : groupBranchSpec answer input (pos+1) e = (out,stop) := by
    exact Option.some.inj (by simpa [atomSpec,read,dispatch] using spec)
  have model := groupBranchSpecModel input pos e read inner errPos
  change atomModelResult (ParserSites.groupAt input inner pos) (groupBranchSpec answer input (pos+1) e).1
    (groupBranchSpec answer input (pos+1) e).2 at model
  rw [eq] at model
  exact ⟨out,stop,clip,classFuel,fuel,by simpa [ParserSites.atomStep,nextChar,read,opening] using model,ran⟩

end RegexRel.OneReader.ParserAtomLeaves
