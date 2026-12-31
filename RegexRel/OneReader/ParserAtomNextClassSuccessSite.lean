import RegexRel.OneReader.ParserAtomNextGroupSource

namespace RegexRel.OneReader.ParserAtomLeaves
open ClassParser
open ParserGroup (modelKind modelValue)
open RustParserStream
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- For a successful old classAt result the original compiled class-source
proof is reinstated inside the full group-capable actual atom world. -/
theorem runAtomClassSuccessModel {img : Array String} (gate : groupCheck img = true)
    (p : Policy) (a b c : Val) (rest : List Val) (input : String) (pos : Nat) (e : Entry)
    (read : peek input pos = some e) (isClass : e.character = '[')
    (len : (charIndices input).length < 2^64) (scalarFits : input.toList.length+2 < 2^64)
    (fits : pos < 2^64) (bytes : input.utf8ByteSize < 2^64)
    (x : Parsed) (parsed : ParserSites.classAt p input pos = .ok x) (alt : AltCall) :
    ∃ clip classFuel fuel,
      ∀ extra, runAtomWithAlt img clip classFuel (fuel+extra) alt (ownerValue input pos)
        (leafCfg p.alphabet a b c p.dotMatchesNewline rest) =
          some (ok (modelValue x.expr),ownerValue input x.next) := by
  have g : readyCheck img = true := by simp only [groupCheck,Bool.and_eq_true] at gate; exact gate.1.1
  unfold ParserSites.classAt at parsed
  split at parsed
  · contradiction
  next ranges stop classified =>
    have rust : RustParserClass.parseClass p input pos = .ok (ranges,stop) := by
      have same := ParserSites.bracket_eq p input pos
      rw [classified] at same
      exact same.symm
    obtain ⟨clip,classFuel,fuel,ran⟩ := runLeafClassModel g p a b c rest input pos e read isClass
      len scalarFits fits bytes ranges stop rust
    have eq := Except.ok.inj parsed
    subst x
    refine ⟨clip,classFuel,fuel,?_⟩
    have actual := leafIntoGroup gate clip classFuel fuel alt _ _ _ _ (by simpa using ran 0)
    intro extra
    simpa [modelKind,modelValue,RustAstAdapter.Expr.span,ParserGroup.expr,ParserGroup.span,ClassParser.expr,
      ClassParser.span,sourceSpan] using actual extra

end RegexRel.OneReader.ParserAtomLeaves
