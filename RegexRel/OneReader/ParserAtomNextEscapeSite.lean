import RegexRel.OneReader.ParserAtomNextClassTokenSite

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream
open RustParserRecursive (nextChar)
open ParserGroup (modelKind modelValue)
open RegexSourceLanguage (Policy Diagnostic)
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem outsideEscapeNeverUnterminated {c : Char} {d : Diagnostic}
    (h : RegexSourceLanguage.escape false c = .error d) : d ≠ .unterminatedClass := by
  intro bad
  subst d
  unfold RegexSourceLanguage.escape at h
  split at h <;> try contradiction
  all_goals repeat' first | contradiction | simp at h | split at h

/-- Exact source diagnostic or full escaped AST and scalar cursor for
all ordinary escape branches, including trailing backslash. -/
theorem escapeLeafSite (p : Policy) (input : String) (pos : Nat)
    (bounded : pos+1 ≤ input.toList.length) :
    atomModelResult (ParserSites.escapeAt p input pos)
      (EscapeLiteral.escapeSpec p.alphabet false input (pos+1)) (bump input (pos+1)).2 ∧
      (bump input (pos+1)).2 ≤ input.toList.length := by
  constructor
  · cases read : peek input (pos+1) with
    | none =>
      have endByte := (bump_refuses_end input (pos+1) ((end_of_input input (pos+1)).mp read)).2
      unfold ParserSites.escapeAt RustParserRecursive.escapeNode
      split <;> simp_all [ParserSites.annotate,RustParserLeaves.parseEscape,
        EscapeLiteral.escapeSpec,read,nextChar,atomModelResult,Brace.rawError,ParserSites.lexical,MatchCLI.place,
        sourceSpan,endByte,err,Decimal.errVal]
      · rename_i reason h
        subst reason; rfl
      · rename_i set sp next h
        simp [RustParserLeaves.parseEscape,read] at h
    | some entry =>
      cases lex : RegexSourceLanguage.escape false entry.character with
      | error d =>
        have raw := refusedLexical d entry.character (currentOffset input pos) (currentOffset input (pos+1+1))
          (outsideEscapeNeverUnterminated lex)
        unfold ParserSites.escapeAt RustParserRecursive.escapeNode
        split <;> simp_all [ParserSites.annotate,RustParserLeaves.parseEscape,
          EscapeLiteral.escapeSpec,read,nextChar,atomModelResult,EscapeLiteral.escapeOutput,lex,raw,sourceSpan]
        · rename_i reason h
          subst reason; rfl
        · rename_i set sp next h
          simp [RustParserLeaves.parseEscape,read,lex] at h
      | ok shape =>
        cases shape with
        | literal c =>
          have admitted := EscapeLiteral.escapedLiteralAdmitted p lex
          have raw := EscapeLiteral.escapedLiteralOutput p.alphabet lex (currentOffset input pos) (currentOffset input (pos+1+1))
          unfold ParserSites.escapeAt RustParserRecursive.escapeNode
          split <;> simp_all [ParserSites.annotate,RustParserLeaves.parseEscape,
            RustParserLeaves.literal,EscapeLiteral.escapeSpec,read,nextChar,atomModelResult,lex,raw,admitted,
            sourceSpan,EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,ClassParser.span,ok,
            modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,
            RustDebugChar.ofChar,Char.ofNat_toNat,bump]
          · rename_i value sp next h
            obtain ⟨_,rfl,eqNext⟩ := h
            simp [←eqNext]
          · rename_i set sp next h
            simp [RustParserLeaves.parseEscape,read,lex,RustParserLeaves.literal,admitted] at h
        | charSet set =>
          unfold ParserSites.escapeAt RustParserRecursive.escapeNode
          split <;> simp_all [ParserSites.annotate,RustParserLeaves.parseEscape,
            EscapeLiteral.escapeSpec,read,nextChar,atomModelResult,EscapeLiteral.escapeOutput,lex,sourceSpan,
            EscapeLiteral.setValue,Decimal.okVal,FrontendErrors.span,ClassParser.span,ok,
            modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,bump]
          rename_i s sp next h
          simp [RustParserLeaves.parseEscape,read,lex,sourceSpan] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          simp
  · cases read : peek input (pos+1) with
    | none => simp [bump,read,bounded]
    | some entry =>
      simp [bump,read]
      have h := (bump_success input (pos+1) entry read).2.1
      omega

end RegexRel.OneReader.ParserAtomLeaves
