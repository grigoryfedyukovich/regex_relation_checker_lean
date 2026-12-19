module

public import RegexRel.ParserSites

@[expose] public section
namespace RegexRel.MatchRelB2

open RegexSourceLanguage (Policy Form PatternLanguage interpret)
open RustParserRecursive (Parsed)
open RustParserAnchors (eraseAnchors checkedWhole)
open ParserSites (parse parse_ok)

/-- Every independently admitted interpretation of the whole text has the
    language of the executable parser result. Width hypotheses enter graph
    admission after this language comparison. -/
theorem independent_interpretation_exact (policy : Policy) (pattern : String)
    (form : Form) (meaning : PublicAst CharClass) (tree : Parsed)
    (spelling : form.spelling = pattern.toList)
    (boundary : form.boundary.atRoot = true) (interpreted : interpret policy form = .ok meaning)
    (parsed : parse policy pattern = .ok tree) :
    tree.expr.denote = meaning.denote (CharClass.test policy.alphabet) := by
  obtain ⟨other, checked, _, denotation⟩ :=
    RustParserSound.admitted_form_parses policy pattern form meaning spelling boundary interpreted
  obtain rfl := Except.ok.inj (checked.symm.trans ((parse_ok ..).mp parsed))
  exact denotation

theorem parsed_denotation_without_width (policy : Policy) (pattern : String) (tree : Parsed)
    (parsed : parse policy pattern = .ok tree) :
    (eraseAnchors tree.expr).denote = PatternLanguage policy pattern.toList := by
  rw [RustParserAnchors.erasure_denotes]
  ext word
  refine ⟨fun h => RustParserSound.parsed_language_contained policy pattern tree
    ((parse_ok ..).mp parsed) word h, ?_⟩
  rintro ⟨form, meaning, spelling, boundary, interpreted, member⟩
  exact (independent_interpretation_exact policy pattern form meaning tree spelling boundary
    interpreted parsed).symm ▸ member

theorem admitted_derivations_agree (policy : Policy) (pattern : String)
    (left right : Form) (leftMeaning rightMeaning : PublicAst CharClass)
    (leftText : left.spelling = pattern.toList) (rightText : right.spelling = pattern.toList)
    (leftRoot : left.boundary.atRoot = true) (rightRoot : right.boundary.atRoot = true)
    (leftChecked : interpret policy left = .ok leftMeaning)
    (rightChecked : interpret policy right = .ok rightMeaning) :
    leftMeaning.denote (CharClass.test policy.alphabet) =
      rightMeaning.denote (CharClass.test policy.alphabet) := by
  obtain ⟨tree, checked, _, leftMeaningExact⟩ :=
    RustParserSound.admitted_form_parses policy pattern left leftMeaning leftText leftRoot leftChecked
  have parsed := (parse_ok ..).mpr checked
  exact leftMeaningExact.symm.trans
    (independent_interpretation_exact policy pattern right rightMeaning tree rightText rightRoot
      rightChecked parsed)

end RegexRel.MatchRelB2
