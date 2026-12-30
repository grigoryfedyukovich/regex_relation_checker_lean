import RegexRel.OneReader.GroupSccRepeatBrace

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr)
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
inductive SimpleQuantifier
  | star | plus | question

def SimpleQuantifier.character : SimpleQuantifier → Char
  | .star => '*'
  | .plus => '+'
  | .question => '?'
def SimpleQuantifier.low : SimpleQuantifier → Nat
  | .plus => 1
  | _ => 0
def SimpleQuantifier.high : SimpleQuantifier → Option Nat
  | .question => some 1
  | _ => none

theorem noSuffixModel (input : String) (pos : Nat) (plain : NoQuantifierLook (peek input pos)) :
    ParserSites.suffixAt input pos = none := by
  cases h : peek input pos with
  | none => simp [ParserSites.suffixAt,RustParserRecursive.nextChar,h]
  | some e =>
    rw [h] at plain
    obtain ⟨a,b,c,d⟩ := plain
    have a' : e.character ≠ '*' := by intro h; apply a; rw [h]; decide
    have b' : e.character ≠ '+' := by intro h; apply b; rw [h]; decide
    have c' : e.character ≠ '?' := by intro h; apply c; rw [h]; decide
    have d' : e.character ≠ '{' := by intro h; apply d; rw [h]; decide
    unfold ParserSites.suffixAt RustParserRecursive.nextChar
    simp only [h,Option.map_some]
    split <;> simp_all

theorem simpleQuantModel (policy : Policy) (input : String) (pos off : Nat) (q : SimpleQuantifier)
    (atQuant : peek input pos = some ⟨off,q.character⟩) :
    ParserSites.quant policy input pos = .ok (some ⟨q.low,q.high,pos+1,false⟩) := by
  cases q <;> simp [ParserSites.quant,RustParserRecursive.nextChar,atQuant,
    SimpleQuantifier.character,SimpleQuantifier.low,SimpleQuantifier.high]

/-- Independent parser's simple repetition result, not an interpreter-
defined reference function. -/
theorem repeatSimple_model (policy : Policy) (input : String) (body : Expr) (pos off : Nat)
    (q : SimpleQuantifier) (atQuant : peek input pos = some ⟨off,q.character⟩)
    (plain : NoQuantifierLook (peek input (pos+1))) :
    ParserSites.repeatAt policy input body pos =
      .ok (RustParserRepeat.repeated input body ⟨q.low,q.high,pos+1,false⟩,pos+1) := by
  simp [ParserSites.repeatAt,simpleQuantModel policy input pos off q atQuant,
    noSuffixModel input (pos+1) plain,Except.bind,Except.pure,bind,pure]

theorem repeatBraced_model (policy : Policy) (input : String) (body : Expr) (pos off : Nat)
    (bounds : RustParserRepeat.Bounds) (atQuant : peek input pos = some ⟨off,'{'⟩)
    (brace : ParserSites.braces policy input pos = .ok bounds)
    (plain : NoQuantifierLook (peek input bounds.next)) :
    ParserSites.repeatAt policy input body pos =
      .ok (RustParserRepeat.repeated input body bounds,bounds.next) := by
  simp [ParserSites.repeatAt,ParserSites.quant,RustParserRecursive.nextChar,atQuant,brace,Except.map,
    noSuffixModel input bounds.next plain,Except.bind,Except.pure,bind,pure]

theorem repeatBraced_modelError (policy : Policy) (input : String) (body : Expr) (pos off : Nat)
    (err : ParserSites.Fault) (atQuant : peek input pos = some ⟨off,'{'⟩)
    (brace : ParserSites.braces policy input pos = .error err) :
    ParserSites.repeatAt policy input body pos = .error err := by
  simp [ParserSites.repeatAt,ParserSites.quant,RustParserRecursive.nextChar,atQuant,brace,Except.map,
    Except.bind,Except.pure,bind,pure]


end RegexRel.OneReader.ParserGroup
