module

public import RegexRel.MatchRelB2MirAtomCaptured

@[expose] public section
namespace RegexRel.MatchRelB2MirAtomRefine

open MatchRelB2MirAtom MatchRelB2MirAtomCaptured ParserSites
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)

theorem captured_atom_step (policy : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    captured.run policy input inner i = atomStep policy input inner i := by
  rw [captured_atom_operands, AtomPlan.run, atomStep]
  cases h : nextChar input i with
  | none => rfl
  | some c =>
    by_cases left : c = '('
    · subst c; exact standard_group input inner i
    by_cases dot : c = '.'
    · subst c; rfl
    simp [dot, standard]

def layer (a : AtomPlan) (q : MatchRelB2MirGrammar.Grammar) (policy : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer a q policy input fuel
    ⟨a.run policy input prev.alt, q.concat policy input prev.leaf prev.cat,
      q.branches input prev.cat prev.branches, MatchRelB2MirGrammar.alternate input prev.cat prev.branches⟩

theorem captured_layer (policy : Policy) (input : String) (fuel : Nat) :
    layer captured MatchRelB2MirGrammarCaptured.captured policy input fuel =
      MatchRelB2MirGrammarCaptured.captured.layer policy input fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [layer, MatchRelB2MirGrammar.Grammar.layer, ih]
    dsimp only
    rw [show captured.run policy input
        (MatchRelB2MirGrammarCaptured.captured.layer policy input n).alt =
        atomStep policy input (MatchRelB2MirGrammarCaptured.captured.layer policy input n).alt from
      funext (captured_atom_step policy input _)]

def atomGrammarAlt : MatchRelB2MirParse.Alt := fun p =>
  (layer captured MatchRelB2MirGrammarCaptured.captured p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem atom_grammar_alt_exact : atomGrammarAlt = MatchRelB2MirParse.parserSitesAlt := by
  rw [← MatchRelB2MirGrammarRefine.grammar_alt_exact]
  funext p
  unfold atomGrammarAlt MatchRelB2MirGrammarRefine.grammarAlt MatchRelB2MirGrammarRefine.grammarAltWith
  rw [captured_layer]

theorem atom_grammar_entry (policy : Policy) (input : String) :
    MatchRelB2MirCaptured.captured.run atomGrammarAlt policy input =
    match ParserSites.parse policy input with
    | .ok x => .ok x.expr
    | .error f => .error (MatchRelB2MirParseRefine.detailedError f) := by
  rw [atom_grammar_alt_exact]
  exact MatchRelB2MirParseRefine.captured_parse policy input

def runAtom (a : AtomPlan) (p : Policy) (input : String) : Result Parsed :=
  a.run p input (ParserSites.layer p input (6 * (input.toList.length + 1))).alt 0

def isCharset : Result Parsed → Bool
  | .ok ⟨.charSet _ _, _⟩ => true
  | _ => false

def isUnsupported : Result Parsed → Bool
  | .error f => decide (MatchCLI.severity f.report = .unsupported)
  | _ => false

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem atom_image_controls :
    isCharset (runAtom captured MatchRelB2MirParseRefine.ascii ".") = true ∧
    isCharset (runAtom dotChanged MatchRelB2MirParseRefine.ascii ".") = false ∧
    isCharset (runAtom dotChanged MatchRelB2MirParseRefine.ascii "@") = true ∧
    isUnsupported (runAtom captured MatchRelB2MirParseRefine.ascii "(?a)") = true ∧
    isUnsupported (runAtom prefixChanged MatchRelB2MirParseRefine.ascii "(?a)") = false ∧
    isUnsupported (runAtom prefixChanged MatchRelB2MirParseRefine.ascii "(!a)") = true := by
  cbv


end RegexRel.MatchRelB2MirAtomRefine
