import RegexRel.OneReader.EscapeLiteralEscapePrefix
import RegexRel.OneReader.EscapeLiteralEscapeReadFacts

namespace RegexRel.OneReader.EscapeLiteral
open RustParserStream
open RustParserLeaves
open RegexSourceLanguage
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
/-- The separate model may reject a literal at the configured alphabet. Its
payload character is the decoded escape, not necessarily the escape code. -/
def failureCode (inside : Bool) (code : Char) : Char :=
  match RegexSourceLanguage.escape inside code with
  | .ok (.literal v) => v
  | _ => code

def encodeEscapeResult (p : Policy) (inside : Bool) (code : Option Char) :
    Except Failure ReadLeaf → Val
  | .ok leaf =>
    match leaf.lexical with
    | .literal v => literalValue v leaf.span.start leaf.span.stop
    | .charSet set => setValue (RustCharsetAlphabet.encodeClass p.alphabet set) leaf.span.start leaf.span.stop
  | .error f =>
    let v := code.getD '\\'
    refusedEscape f.reason (if f.reason = .nonAlphabetLiteral then failureCode inside v else v) f.span.start f.span.stop

theorem escapeSpec_model (p : Policy) (inside : Bool) (input : String) (pos : Nat) :
    escapeSpec p.alphabet inside input pos =
      encodeEscapeResult p inside ((peek input pos).map Entry.character)
        (RustParserLeaves.parseEscape p inside input pos) := by
  cases read : peek input pos with
  | none =>
    simp [escapeSpec,RustParserLeaves.parseEscape,read,encodeEscapeResult,refusedEscape,sourceSpan,currentOffset]
  | some e =>
    simp only [escapeSpec,RustParserLeaves.parseEscape,read,Option.map_some,escapeOutput]
    cases meaning : RegexSourceLanguage.escape inside e.character with
    | error why =>
      simp [encodeEscapeResult,meaning,sourceSpan,failureCode]
    | ok escaped =>
      cases escaped with
      | charSet set => simp [encodeEscapeResult,meaning,sourceSpan]
      | literal v =>
        simp only [RustParserLeaves.literal,admitted_iff]
        generalize test : (p.alphabet == .ascii && decide (127 < v.toNat)) = b
        cases b <;> simp [encodeEscapeResult,failureCode,meaning,sourceSpan,refusedEscape,test]


end RegexRel.OneReader.EscapeLiteral
