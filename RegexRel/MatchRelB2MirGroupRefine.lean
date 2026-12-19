module

public import RegexRel.MatchRelB2MirGroupCaptured

@[expose] public section
namespace RegexRel.MatchRelB2MirGroupRefine

open ParserSites
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (sourceSpan)
open RustAstAdapter (Expr)

def group (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar input (i + 1) = some MatchRelB2MirAtomCaptured.captured.specialGroupPrefix then
    .error (decline .groupPrefix (sourceSpan input i (i + 2))
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group)
  else inner (i + 1) >>= MatchRelB2MirGroupCaptured.captured.run input i

theorem group_exact (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    group input inner i = groupAt input inner i := by
  simp only [group, groupAt, MatchRelB2MirAtomCaptured.captured_atom_operands,
    MatchRelB2MirGroupCaptured.captured_group_end]
  have run := funext (MatchRelB2MirGroup.close_exact input i)
  rw [run]
  rfl

def atom (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar input i = some '(' then group input inner i
  else MatchRelB2MirFullParser.atom p input inner i

theorem atom_exact (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    atom p input inner i = MatchRelB2MirFullParser.atom p input inner i := by
  unfold atom
  by_cases next : nextChar input i = some '('
  · rw [ite_eq_left next, group_exact, MatchRelB2MirFullParser.atom_exact,
      MatchRelB2MirClassRefine.atom_exact, MatchRelB2MirEscapeRefine.atom_exact,
      MatchRelB2MirAtomRefine.captured_atom_step]
    simp [atomStep, next]
  · rw [ite_eq_right next]

def layer (p : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer p input fuel
    let grammar := MatchRelB2MirGrammarCaptured.captured
    let count := MatchRelB2MirCountCaptured.captured
    ⟨atom p input prev.alt, MatchRelB2MirCountRefine.concatWith count grammar p input prev.leaf prev.cat,
      grammar.branches input prev.cat prev.branches, MatchRelB2MirGrammar.alternate input prev.cat prev.branches⟩

theorem layer_exact (p : Policy) (input : String) (fuel : Nat) :
    layer p input fuel = MatchRelB2MirFullParser.layer p input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirFullParser.layer, ih]
    dsimp only
    congr 1
    funext i
    exact atom_exact p input _ i

def alt : MatchRelB2MirParse.Alt := fun p =>
  (layer p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem alt_exact : alt = MatchRelB2MirFullParser.fullAlt := by
  funext p
  unfold alt MatchRelB2MirFullParser.fullAlt
  rw [layer_exact]

def parse (p : Policy) (input : String) : Except MatchRelB2MirParse.Error Expr :=
  let entry := MatchRelB2MirCaptured.captured
  match MatchRelB2MirAnchorWalk.inner entry alt p input with
  | .ok x => .ok x.expr
  | .error f => .error (entry.withDefaultHint (MatchRelB2MirWire.nativeError f))

theorem parse_exact (p : Policy) (input : String) :
    parse p input = MatchRelB2MirFullParser.parse p input := by
  unfold parse
  rw [alt_exact]
  exact MatchRelB2MirAnchorWalk.checked_parser_exact p input

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem closer_mutation :
    let inner : Parsed := ⟨.anchorStart ⟨1, 2⟩, 2⟩
    MatchRelB2MirGroupCaptured.captured.run "(^]" 0 inner =
      .error ⟨⟨.unmatchedGroup, ⟨0, 2⟩⟩,
        .invalid ⟨⟨2, 3⟩, "expected ')', found " ++ MatchCLI.showChar ']', .general⟩⟩ ∧
    MatchRelB2MirGroupCaptured.differentCloser.run "(^]" 0 inner =
      .ok ⟨.anchorStart ⟨0, 3⟩, 3⟩ := by
  cbv


end RegexRel.MatchRelB2MirGroupRefine
