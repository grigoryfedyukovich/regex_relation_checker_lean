import RegexRel.OneReader.ParserAtomNextGroupSourceSpec
import RegexRel.OneReader.ClassParserLoopSpec

namespace RegexRel.OneReader.ClassParser
open RustParserStream
open RustParserClass (token canExtendRange)
open RegexSourceLanguage (Policy ClassToken Diagnostic Escape acceptsChar)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

/-- The source token-site result with the actual ClassAtom payload or raw
frontend diagnostic rather than forgetting the diagnostic's location or hint. -/
def tokenSiteValue (p : Policy) (lo hi : Nat) : Except ParserSites.Hit Escape → Val
  | .ok shape => ok (atomValue (CharSets.charset (leafSet p shape))
      (opt ((leafLiteral shape).map Val.char)) (span lo hi))
  | .error h => err (Brace.rawError h.output)

theorem escapeNeverUnterminated {c : Char} {d : Diagnostic}
    (h : RegexSourceLanguage.escape true c = .error d) : d ≠ .unterminatedClass := by
  intro bad
  subst d
  unfold RegexSourceLanguage.escape at h
  split at h <;> try contradiction
  all_goals repeat' first | contradiction | simp at h | split at h

theorem refusedLexical (d : Diagnostic) (c : Char) (lo hi : Nat)
    (h : d ≠ .unterminatedClass) :
    EscapeLiteral.refusedEscape d c lo hi =
      err (Brace.rawError (ParserSites.lexical d ⟨lo,hi⟩ c)) := by
  cases d
  all_goals first | exact False.elim (h rfl) | rfl

theorem atomSpecTokenSite (p : Policy) (input : String) (pos start : Nat)
    (seen : Bool) (part : ClassToken) (after : Nat) (entry : Entry)
    (read : peek input pos = some entry) (noClose : (seen && entry.character == ']') = false)
    (parsed : token input pos = some (part,after)) :
    (atomSpec p.alphabet input pos start seen).1 =
      tokenSiteValue p (currentOffset input pos) (currentOffset input after)
        (ParserSites.inspectToken p (!seen) part (sourceSpan input pos after)) ∧
    atomNext input pos seen = after := by
  unfold token at parsed
  simp only [read,bind,Option.bind] at parsed
  by_cases slash : entry.character = '\\'
  · have nonclose : entry.character ≠ ']' := by rw [slash]; decide
    simp only [slash,ite_true] at parsed
    cases next : peekN input pos 1 with
    | none => simp [next,bind,Option.bind] at parsed
    | some e =>
      simp [next,bind,Option.bind,pure] at parsed
      obtain ⟨rfl,rfl⟩ := parsed
      have second : peek input (pos+1) = some e := next
      constructor
      · simp only [atomSpec,read,nonclose,false_and,ite_false,slash,ite_true,escapeAt,second,
          ParserSites.inspectToken,ClassToken.meaning]
        simp only [show ('\\' : Char) ≠ ']' by decide, false_and, if_false]
        cases lex : RegexSourceLanguage.escape true e.character with
        | error d =>
          have raw := refusedLexical d e.character (currentOffset input pos)
            (currentOffset input (pos+2)) (escapeNeverUnterminated lex)
          simp [EscapeLiteral.escapeOutput,lex,raw,liftEscapeAtom,err,tokenSiteValue,ParserSites.code,sourceSpan,bind,Except.bind]
        | ok shape =>
          cases shape with
          | charSet set =>
            simp [lex,EscapeLiteral.escapeOutput,EscapeLiteral.setValue,Decimal.okVal,
              FrontendErrors.span,ClassParser.span,liftEscapeAtom,tokenSiteValue,leafSet,leafLiteral,opt,
              bind,Except.bind,pure,Except.pure,ok]
          | literal c =>
            rw [EscapeLiteral.escapedLiteralOutput p.alphabet lex]
            have admitted := EscapeLiteral.escapedLiteralAdmitted p lex
            simp [lex,admitted,EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,ClassParser.span,
              liftEscapeAtom,tokenSiteValue,leafSet,leafLiteral,opt,bind,Except.bind,pure,Except.pure,ok,
              atomValue,EscapeLiteral.classLiteralValue]
      · simp [atomNext,read,slash,escapeNext,bump,second,Nat.add_assoc]
  · simp [slash,bind,Option.bind,pure] at parsed
    obtain ⟨rfl,rfl⟩ := parsed
    have step := bump_success input pos entry read
    have notSecond : ¬(entry.character = ']' ∧ seen = true) := by
      intro h
      cases seen <;> simp_all
    constructor
    · simp only [atomSpec,read,slash,ite_false,ParserSites.inspectToken,ClassToken.meaning]
      by_cases lead : entry.character = ']' ∧ seen = false
      · have admitted : acceptsChar p ']' = true := by
          rw [EscapeLiteral.admitted_iff]
          have bound : ¬ (127 < ']'.toNat) := by decide
          simp [bound]
        have width : entry.character.utf8Size = 1 := by rw [lead.1]; rfl
        simp [notSecond,lead,admitted,tokenSiteValue,leafSet,leafLiteral,atomValue,
          EscapeLiteral.classLiteralValue,opt,step.2.2.1,step.2.2.2.1,width,lead.1,show ']'.utf8Size = 1 by rfl]
      · by_cases bad : (p.alphabet == .ascii && decide (127 < entry.character.toNat)) = true
        · have admitted : acceptsChar p entry.character = false := by simp [EscapeLiteral.admitted_iff,bad]
          simp [notSecond,lead,admitted,tokenSiteValue,rawAtomOutput,bad,sourceSpan,step.2.2.1,step.2.2.2.1]
          rfl
        · have admitted : acceptsChar p entry.character = true := by simp [EscapeLiteral.admitted_iff,bad]
          simp [notSecond,lead,admitted,tokenSiteValue,rawAtomOutput,bad,leafSet,leafLiteral,atomValue,
            EscapeLiteral.classLiteralValue,opt,step.2.2.1,step.2.2.2.1]
    · simp [atomNext,read,slash]

end RegexRel.OneReader.ClassParser
