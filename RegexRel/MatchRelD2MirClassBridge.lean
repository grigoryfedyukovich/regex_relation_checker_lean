module

public import RegexRel.MatchRelD2MirCharsetBounds
public import RegexRel.MatchRelB2MirClassRefine
public import RegexRel.MatchRelA3CharsetSetOpsRefine

@[expose] public section
namespace RegexRel.MatchRelD2MirClassBridge

open RegexSourceLanguage (Policy ClassItem)
open RustParserClass (ClassWalk)
open RustParserRecursive (Parsed nextChar)
open MatchRelB2MirClass (ClassPlan)
open MatchRelB2MirClassCaptured (captured)
open MatchRelA3Charset (prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect captured_class_exact)
open ParserSites (Result Layer bracketAt)

def finishCaptured (policy : Policy) (negated : Bool) (entries : List (ClassItem × CharClass)) : List Interval :=
  (prepareCapturedClass pinnedUnion pinnedSubtract pinnedIntersect policy.alphabet negated
    (entries.map (fun entry => RustCharsetAlphabet.encodeClass policy.alphabet entry.2))).toOption.getD []

/-- The ordered class trace establishes the only per-item precondition of
    captured union and clip or complement. All intermediate widths follow
    from the normalized interval invariants. -/
theorem source_class_finish_exact (policy : Policy) (input : String) (start : Nat)
    (negated : Bool) (scan : ClassWalk) (read : captured.entries policy input start = .ok (negated, scan)) :
    finishCaptured policy negated scan.entries = RustParserClass.finish policy negated scan.entries := by
  have valid := (MatchRelB2MirClassRefine.captured_class_entries policy input start negated scan read).2
  unfold finishCaptured
  rw [captured_class_exact policy negated scan.entries valid]
  rfl

theorem source_class_bracket_exact (policy : Policy) (input : String) (start : Nat) :
    captured.bracket finishCaptured policy input start = bracketAt policy input start := by
  rw [← MatchRelB2MirClassRefine.bracket_exact policy input start]
  unfold ClassPlan.bracket
  cases entries : captured.entries policy input start with
  | error fault => rfl
  | ok pair =>
    obtain ⟨negated, scan⟩ := pair
    simp [bind, Except.bind, source_class_finish_exact policy input start negated scan entries]

def classNode (policy : Policy) (input : String) (start : Nat) : Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy input start (captured.bracket finishCaptured policy input start)
    (source_class_bracket_exact policy input start)

theorem class_node_with_set_ops (policy : Policy) (input : String) (start : Nat) :
    classNode policy input start = MatchRelB2MirClassRefine.classNode policy input start := by
  rw [classNode, MatchRelB2MirClassRefine.classNode, MatchRelB2MirClassRefine.decode_class_exact,
    MatchRelB2MirClassRefine.decode_class_exact]

def atom (policy : Policy) (input : String) (inner : Nat → Result Parsed) (cursor : Nat) : Result Parsed :=
  if nextChar input cursor = some '[' then classNode policy input cursor
  else MatchRelB2MirEscapeRefine.atom policy input inner cursor

def layer (policy : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (ParserSites.abortAt input i), fun i => .error (ParserSites.abortAt input i),
      fun i => .error (ParserSites.abortAt input i), fun i => .error (ParserSites.abortAt input i)⟩
  | fuel + 1 =>
    let prior := layer policy input fuel
    let grammar := MatchRelB2MirGrammarCaptured.captured
    let count := MatchRelB2MirCountCaptured.captured
    ⟨atom policy input prior.alt,
      MatchRelB2MirCountRefine.concatWith count grammar policy input prior.leaf prior.cat,
      grammar.branches input prior.cat prior.branches, MatchRelB2MirGrammar.alternate input prior.cat prior.branches⟩

/-- The whole recursive parser retains its exact bracket success and
    diagnostic behavior while invoking decoded charset set operations. -/
theorem layer_with_set_ops (policy : Policy) (input : String) (fuel : Nat) :
    layer policy input fuel = MatchRelB2MirClassRefine.layer policy input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirClassRefine.layer, ih]
    dsimp only
    congr 1
    funext cursor
    simp only [atom, MatchRelB2MirClassRefine.atom, class_node_with_set_ops]

def classAlt : MatchRelB2MirParse.Alt := fun parser =>
  (layer parser.policy parser.input (6 * (parser.input.toList.length + 1))).alt parser.pos

theorem class_alt_with_set_ops : classAlt = MatchRelB2MirClassRefine.classAlt := by
  funext parser
  unfold classAlt MatchRelB2MirClassRefine.classAlt
  rw [layer_with_set_ops]

end RegexRel.MatchRelD2MirClassBridge
