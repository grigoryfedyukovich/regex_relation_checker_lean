import RegexRel.OneReader.ParserAtomNextGroupSourceSpec

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open RustParserStream
open RustParserRecursive (nextChar leafNode dotNode)
open ParserGroup (modelKind modelValue)
open RegexSourceLanguage (Policy acceptsChar)
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

private theorem charNatNot (c d : Char) (n : Nat) (different : c ≠ d) (eq : d.toNat = n) :
    c.toNat ≠ n := by rw [←eq]; intro h; exact different (Char.toNat_inj.mp h)

/-- Universal old model correspondence for literal, dot, anchors and
naked punctuation, independently of the interpreter's body proof. -/
theorem simpleLeafSite (p : Policy) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e)
    (nongroup : e.character ≠ '(') (nonclass : e.character ≠ '[') (noEscape : e.character ≠ '\\') :
    ∃ out, leafSpec p.alphabet p.dotMatchesNewline input pos = some (out,pos+1) ∧
      atomModelResult (ParserSites.leafAt p input pos e.character) out (pos+1) := by
  cases e with
  | mk off ch =>
    have step := bump_success input pos ⟨off,ch⟩ read
    have sp : sourceSpan input pos (pos+1) = ⟨off,off+ch.utf8Size⟩ := by
      simp [sourceSpan,←step.2.2.1,step.2.2.2.1]
    change ch ≠ '(' at nongroup
    change ch ≠ '[' at nonclass
    change ch ≠ '\\' at noEscape
    by_cases dot : ch = '.'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,dotNode,ParserSites.annotate,atomModelResult,sp,
        modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,
        ClassParser.expr,ClassParser.span,EscapeLiteral.Adjacent.anyOut]
    by_cases aStart : ch = '^'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,
        ClassParser.expr,ClassParser.span]
    by_cases aEnd : ch = '$'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,
        ClassParser.expr,ClassParser.span]
    by_cases close : ch = ')'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        Brace.rawError,MatchCLI.place,Decimal.syntaxValue,FrontendErrors.error]
    by_cases star : ch = '*'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        Brace.rawError,MatchCLI.place,Decimal.syntaxValue,FrontendErrors.error,quantifierMessage]
    by_cases plus : ch = '+'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        Brace.rawError,MatchCLI.place,Decimal.syntaxValue,FrontendErrors.error,quantifierMessage]
    by_cases question : ch = '?'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        Brace.rawError,MatchCLI.place,Decimal.syntaxValue,FrontendErrors.error,quantifierMessage]
    by_cases brace : ch = '{'
    · subst ch
      refine ⟨_,by simp [leafSpec,read,leafTarget] <;> rfl,?_⟩
      simp [ParserSites.leafAt,leafNode,ParserSites.annotate,atomModelResult,sp,
        Brace.rawError,MatchCLI.place,Decimal.syntaxValue,FrontendErrors.error,quantifierMessage]
    have dispatch : leafTarget ch = 9 := by
      unfold leafTarget
      simp [charNatNot ch '(' 40 nongroup rfl,charNatNot ch '[' 91 nonclass rfl,charNatNot ch '.' 46 dot rfl,
        charNatNot ch '\\' 92 noEscape rfl,charNatNot ch '^' 94 aStart rfl,charNatNot ch '$' 36 aEnd rfl,
        charNatNot ch '*' 42 star rfl,charNatNot ch '+' 43 plus rfl,charNatNot ch '?' 63 question rfl,
        charNatNot ch '{' 123 brace rfl,charNatNot ch ')' 41 close rfl]
    refine ⟨_,by simp [leafSpec,read,dispatch] <;> rfl,?_⟩
    rw [ParserSites.leafAt,if_neg nonclass,if_neg noEscape,
      leafNode.eq_11 p input pos ch nonclass dot noEscape aStart aEnd star plus question brace close]
    by_cases test : (p.alphabet == .ascii && decide (127 < ch.toNat)) = true
    · have denied : acceptsChar p ch = false := by simp [EscapeLiteral.admitted_iff,test]
      simp [denied,ParserSites.annotate,atomModelResult,EscapeLiteral.literalOutput,test,sp]
      rfl
    · have admitted : acceptsChar p ch = true := by simp [EscapeLiteral.admitted_iff,test]
      simp [admitted,ParserSites.annotate,atomModelResult,EscapeLiteral.literalOutput,test,sp,
        EscapeLiteral.literalValue,Decimal.okVal,FrontendErrors.span,ClassParser.span,ok,modelValue,modelKind,
        RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,RustDebugChar.ofChar,Char.ofNat_toNat]

end RegexRel.OneReader.ParserAtomLeaves
