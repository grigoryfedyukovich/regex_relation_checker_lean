module

public import RegexRel.MatchRelB2MirGrammarCaptured
public import RegexRel.MatchRelB2MirParseControls

@[expose] public section
namespace RegexRel.MatchRelB2MirGrammarRefine

open MatchRelB2MirGrammar MatchRelB2MirGrammarCaptured
open RegexSourceLanguage (Policy)
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed Sequence nextChar)
open RustParserRepeat (Bounds)
open RustParserStream (currentOffset sourceSpan)
open ParserSites

theorem standard_stops (input : String) (i : Nat) :
    standard.stops input i = RustParserRecursive.stopsConcat input i := by
  unfold Grammar.stops RustParserRecursive.stopsConcat
  cases read : nextChar input i with
  | none => rfl
  | some c =>
    by_cases close : c = ')'
    · subst c; rfl
    by_cases alt : c = '|'
    · subst c; rfl
    simp [standard, close, alt]

theorem suffix_exact (input : String) (i : Nat) : rejectSuffix input i = suffixAt input i := by
  unfold rejectSuffix suffixAt
  cases read : nextChar input i with
  | none => rfl
  | some c =>
    by_cases ask : c = '?'
    · subst c; rfl
    by_cases plus : c = '+'
    · subst c; rfl
    by_cases star : c = '*'
    · subst c; rfl
    by_cases brace : c = '{'
    · subst c; rfl
    simp only [ask, plus, star, brace, or_self, ↓reduceIte]
    split <;> simp_all

theorem repeat_exact (p : Policy) (input : String) (atom : Parsed) :
    standard.repeat p input atom = (repeatAt p input atom.expr atom.next).map fun (e, i) => ⟨e, i⟩ := by
  rw [Grammar.repeat, repeatAt, show standard.quant p input atom.next = quant p input atom.next from rfl]
  cases quant p input atom.next with
  | error _ => rfl
  | ok found =>
    cases found with
    | none => rfl
    | some bounds =>
      simp only [Bind.bind, Except.bind]
      rw [suffix_exact]
      cases suffixAt input bounds.next <;> rfl

theorem concat_exact (p : Policy) (input : String) (atom : Nat → Result Parsed)
    (tail : Nat → Result Sequence) :
    standard.concat p input atom tail = concatStep p input atom tail := by
  funext i
  rw [Grammar.concat, concatStep, standard_stops]
  split
  · rfl
  · cases atom i with
    | error _ => rfl
    | ok parsed =>
      simp only [Bind.bind, Except.bind, repeat_exact]
      cases rest : repeatAt p input parsed.expr parsed.next with
      | error _ => rfl
      | ok result => cases result; rfl

theorem branches_exact (input : String) (concat rest : Nat → Result Sequence) :
    standard.branches input concat rest = branchesStep input concat rest := rfl

/-- This replaces all four functions at every model fuel level, with atom and
    braced-repeat calls still implemented by the existing lower callbacks. -/
theorem grammar_layer_exact (p : Policy) (input : String) (fuel : Nat) :
    captured.layer p input fuel = ParserSites.layer p input fuel := by
  rw [captured_grammar]
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [Grammar.layer, ParserSites.layer, ih]
    simp only [concat_exact, branches_exact]
    rfl

def grammarAltWith (q : Grammar) : MatchRelB2MirParse.Alt := fun p =>
  (q.layer p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

def grammarAlt : MatchRelB2MirParse.Alt := grammarAltWith captured

theorem grammar_alt_exact : grammarAlt = MatchRelB2MirParse.parserSitesAlt := by
  funext p
  unfold grammarAlt grammarAltWith MatchRelB2MirParse.parserSitesAlt
  rw [grammar_layer_exact]

theorem grammar_replaces_entry (policy : Policy) (input : String) :
    MatchRelB2MirCaptured.captured.run grammarAlt policy input =
      match ParserSites.parse policy input with
      | .ok x => .ok x.expr
      | .error f => .error (MatchRelB2MirParseRefine.detailedError f) := by
  rw [grammar_alt_exact]
  exact MatchRelB2MirParseRefine.captured_parse policy input

/-- The emitted `Span::join` takes min and max. For a following well-ordered
    quantifier the model's start and post-cursor end are the same coordinates. -/
theorem repeat_span_bridge (input : String) (body : Expr) (start : Nat) (bounds : Bounds)
    (starts : body.span.start ≤ currentOffset input start)
    (ends : body.span.stop ≤ currentOffset input bounds.next) :
    (⟨min body.span.start (currentOffset input start), max body.span.stop (currentOffset input bounds.next)⟩ : Span) =
      (RustParserRepeat.repeated input body bounds).span := by
  rw [min_eq_left starts, max_eq_right ends]
  rfl

def runWith (q : Grammar) (s : String) : Except MatchRelB2MirParse.Error Expr :=
  MatchRelB2MirCaptured.captured.run (grammarAltWith q) MatchRelB2MirParseRefine.ascii s

def reportedBounds : Except MatchRelB2MirParse.Error Expr → Option (Nat × Option Nat)
  | .ok (.repeat _ lo hi _) => some (lo, hi)
  | _ => none

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
theorem grammar_mutations :
    (runWith captured "a|b").isOk = true ∧
    MatchRelB2MirParseRefine.errorKind (runWith delimiterChanged "a|b") = some .syntax ∧
    (runWith captured "(a)").isOk = true ∧
    MatchRelB2MirParseRefine.errorKind (runWith stopChanged "(a)") = some .syntax ∧
    reportedBounds (runWith captured "a+") = some (1, none) ∧
    reportedBounds (runWith plusChanged "a+") = some (0, none) ∧
    reportedBounds (runWith optionChanged "a?") = some (0, some 2) ∧
    MatchRelB2MirParseRefine.errorKind (runWith captured "a*?") = some .unsupported ∧
    MatchRelB2MirParseRefine.errorKind (runWith captured "a**") = some .syntax ∧
    MatchRelB2MirParseRefine.errorKind (runWith captured "a{17}") = some .unsupported := by
  cbv


end RegexRel.MatchRelB2MirGrammarRefine
