import RegexRel.OneReader.RelocateGroupTable

/-! The portable part of the parser's by-value calls. Each law applies
only after the old captured run has succeeded. -/
namespace RegexRel.OneReader.Relocate
open ValueMemory
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def SyntaxName (n : String) : Prop :=
  n = "FrontendError::syntax::<&str>" ∨ n = "FrontendError::syntax::<std::string::String>"

def UnsupportedName (n : String) : Prop :=
  n = "FrontendError::unsupported::<&str>" ∨ n = "FrontendError::unsupported::<std::string::String>"

structure FrontendOn (img : Array String) (call : Call) : Prop where
  join : ∀ l r v s, ClassParser.runSpanJoin img l r = some v →
    call "Span::join" [l,r] s = some (v,s)
  syntaxError : ∀ n msg sp v s, SyntaxName n → FrontendErrors.syntaxError img msg sp = some v →
    call n [.str msg,sp] s = some (v,s)
  unsupported : ∀ n msg sp v s, UnsupportedName n → FrontendErrors.unsupported img msg sp = some v →
    call n [.str msg,sp] s = some (v,s)
  hint : ∀ e msg v drop s, FrontendErrors.withHint img e msg = some (v,drop) →
    call "FrontendError::with_hint::<&str>" [e,.str msg] s = some (v,s)

end RegexRel.OneReader.Relocate
