import RegexRel.OneReader.ParserAtomNextGroupSpec
import RegexRel.OneReader.ParserAtomNextSourceSimple

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (modelKind modelValue)
open RustParserStream
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed nextChar)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def altAnswerOfModel (result : ParserSites.Result Parsed) (errPos : Nat) : AltAnswer :=
  match result with
  | .ok x => .success (modelKind x.expr) x.expr.span.start x.expr.span.stop x.next
  | .error f => .failure (Brace.rawError f.report) errPos

/-- Source errors determine their raw diagnostic but do not expose a cursor.
Success determines the complete AST value and the exact consumed cursor. -/
def atomModelResult (result : ParserSites.Result Parsed) (out : Val) (next : Nat) : Prop :=
  match result with
  | .ok x => out = ok (modelValue x.expr) ∧ next = x.next
  | .error f => out = err (Brace.rawError f.report)

theorem modelValueWithSpan (e : Expr) (sp : Span) :
    modelValue (e.withSpan sp) = expr (modelKind e) sp.start sp.stop := by
  cases e <;> simp [modelValue,modelKind,Expr.withSpan,Expr.span,ParserGroup.expr,ParserGroup.span,
    ClassParser.expr,ClassParser.span]

theorem closeSpecModel (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (x : Parsed) :
    atomModelResult (ParserSites.groupEnd input pos x)
      (closeSpec input x.next e.offset (modelKind x.expr)).1
      (closeSpec input x.next e.offset (modelKind x.expr)).2 := by
  have opening := (bump_success input pos e read).2.2.1
  cases closing : peek input x.next with
  | none =>
    have finalOffset := (bump_refuses_end input input.toList.length (by omega)).2
    simp [ParserSites.groupEnd,nextChar,closing,closeSpec,atomModelResult,Brace.rawError,
      Decimal.syntaxValue,FrontendErrors.error,MatchCLI.place,sourceSpan,←opening,finalOffset]
  | some closer =>
    have off := (bump_success input x.next closer closing).2.2.1
    have finish := (bump_success input x.next closer closing).2.2.2.1
    by_cases isClose : closer.character = ')'
    · have width : closer.character.utf8Size = 1 := by rw [isClose]; rfl
      simp [ParserSites.groupEnd,nextChar,closing,isClose,closeSpec,atomModelResult,
        modelValueWithSpan,sourceSpan,←opening,finish,width,show ')'.utf8Size = 1 by rfl]
    · simp [ParserSites.groupEnd,nextChar,closing,isClose,closeSpec,atomModelResult,Brace.rawError,
        Decimal.syntaxValue,FrontendErrors.error,MatchCLI.place,sourceSpan,←off,finish,closeMessage]

/-- Exact correspondence of the entire independent group-local spec to
the existing ParserSites group result, including success payload, replacement
span, bubbling an inner error, unsupported isPrefix and closing diagnostics.
The only parameter is the old model result of the direct inner alternation. -/
theorem groupBranchSpecModel (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (inner : Nat → ParserSites.Result Parsed) (errPos : Nat) :
    atomModelResult (ParserSites.groupAt input inner pos)
      (groupBranchSpec (altAnswerOfModel (inner (pos+1)) errPos) input (pos+1) e).1
      (groupBranchSpec (altAnswerOfModel (inner (pos+1)) errPos) input (pos+1) e).2 := by
  by_cases isPrefix : nextChar input (pos+1) = some '?'
  · obtain ⟨q,readQ,question⟩ := Option.map_eq_some_iff.mp isPrefix
    have natQ : q.character.toNat = 63 := by rw [question]; rfl
    have width : q.character.utf8Size = 1 := by rw [question]; rfl
    have opening := (bump_success input pos e read).2.2.1
    have finish := (bump_success input (pos+1) q readQ).2.2.2.1
    simp [ParserSites.groupAt,isPrefix,groupBranchSpec,readQ,natQ,atomModelResult,
      ParserSites.decline,Brace.rawError,FrontendErrors.error,MatchCLI.place,sourceSpan,←opening,
      show pos+2 = pos+1+1 by omega,finish,width,show '?'.utf8Size = 1 by rfl,groupPrefixMessage,groupPrefixHint,MatchCLI.hint]
  · have notNat : ((peek input (pos+1)).map fun t => t.character.toNat) ≠ some 63 := by
      intro h
      obtain ⟨q,readQ,question⟩ := Option.map_eq_some_iff.mp h
      have ch : q.character = '?' := Char.toNat_inj.mp (by simpa using question)
      exact isPrefix (by simp [nextChar,readQ,ch])
    cases parsed : inner (pos+1) with
    | error f => simp [ParserSites.groupAt,isPrefix,groupBranchSpec,notNat,parsed,altAnswerOfModel,
        atomModelResult,Except.bind,bind,AltAnswer.out]
    | ok x =>
      simpa [ParserSites.groupAt,isPrefix,groupBranchSpec,notNat,parsed,altAnswerOfModel,Except.bind,bind] using
        closeSpecModel input pos e read x

end RegexRel.OneReader.ParserAtomLeaves
