import RegexRel.OneReader.ParserAtomNextSource
import RegexRel.OneReader.GroupSccRepeatOldModel

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (code56131 modelValue modelKind)
open RustParserStream
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

/-- Actual atom execution for anchor or dot equals the source parser's
full encoded AST (constructor, charset payload where relevant, and span). -/
theorem runLeafAnchorDotModel {img : Array String} (gate : readyCheck img = true)
    (p : Policy) (a b c : Val) (rest : List Val) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (special : e.character = '^' ∨ e.character = '$' ∨ e.character = '.')
    (len : (charIndices input).length < 2^64) (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64) :
    ∃ result fuel, RustParserRecursive.leafNode p input pos e.character = .ok result ∧
      ∀ extra, runLeafAtom img 0 0 (fuel+extra) (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) =
        some (ok (modelValue result.expr),ownerValue input result.next) := by
  let g := ready_of_check gate
  have sp : sourceSpan input pos (pos+1) = ⟨e.offset,e.offset+e.character.utf8Size⟩ := by
    have h := bump_success input pos e read
    simp [sourceSpan,←h.2.2.1,h.2.2.2.1]
  rcases special with char|char|char
  · let result : RustParserRecursive.Parsed := ⟨.anchorStart (sourceSpan input pos (pos+1)),pos+1⟩
    have dispatch : leafTarget e.character = 13 := by rw [char]; rfl
    obtain ⟨fuel,done⟩ := runLeafFromTail g 0 0 input pos
      (leafCfg p.alphabet a b c p.dotMatchesNewline rest) e _ (pos+1) read len fits bytes
      (fun s held => by rw [dispatch]; exact anchorStartTail g 0 0 s input (pos+1) _ e held)
    refine ⟨result,fuel,by simp [RustParserRecursive.leafNode,char,result],?_⟩
    intro extra
    simpa [result,sp,modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,ClassParser.expr,ClassParser.span] using done extra
  · let result : RustParserRecursive.Parsed := ⟨.anchorEnd (sourceSpan input pos (pos+1)),pos+1⟩
    have dispatch : leafTarget e.character = 12 := by rw [char]; rfl
    obtain ⟨fuel,done⟩ := runLeafFromTail g 0 0 input pos
      (leafCfg p.alphabet a b c p.dotMatchesNewline rest) e _ (pos+1) read len fits bytes
      (fun s held => by rw [dispatch]; exact anchorEndTail g 0 0 s input (pos+1) _ e held)
    refine ⟨result,fuel,by simp [RustParserRecursive.leafNode,char,result],?_⟩
    intro extra
    simpa [result,sp,modelValue,modelKind,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,ClassParser.expr,ClassParser.span] using done extra
  · let result : RustParserRecursive.Parsed := ⟨RustParserRecursive.dotNode p (sourceSpan input pos (pos+1)),pos+1⟩
    have dispatch : leafTarget e.character = 15 := by rw [char]; rfl
    obtain ⟨fuel,done⟩ := runLeafFromTail g 0 0 input pos
      (leafCfg p.alphabet a b c p.dotMatchesNewline rest) e _ (pos+1) read len fits bytes
      (fun s held => by rw [dispatch]; exact dotTail g 0 0 s input (pos+1) p.alphabet a b c p.dotMatchesNewline rest e held)
    refine ⟨result,fuel,by simp [RustParserRecursive.leafNode,char,result],?_⟩
    intro extra
    simpa [result,sp,RustParserRecursive.dotNode,modelValue,modelKind,RustAstAdapter.Expr.span,
      ParserGroup.expr,ParserGroup.span,ClassParser.expr,ClassParser.span,EscapeLiteral.Adjacent.anyOut] using done extra

end RegexRel.OneReader.ParserAtomLeaves
