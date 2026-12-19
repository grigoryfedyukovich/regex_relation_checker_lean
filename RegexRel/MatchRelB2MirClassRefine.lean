module

public import RegexRel.MatchRelB2MirClassCaptured

@[expose] public section
namespace RegexRel.MatchRelB2MirClassRefine

open MatchRelB2MirClass MatchRelB2MirClassCaptured ParserSites
open RegexSourceLanguage (Policy)
open RustParserClass (ClassWalk)
open RustParserRecursive (Parsed nextChar)
open RustParserStream (peek sourceSpan)

theorem item_exact (input : String) (i : Nat) :
    captured.item input i = RustParserClass.readItem input i := by rw [captured_class_operands]; rfl

theorem walk_exact (p : Policy) (input : String) (start fuel : Nat) (seen : Bool) (i : Nat) :
    captured.walk p input start fuel seen i = walkAt p input start fuel seen i := by
  induction fuel generalizing seen i with
  | zero => rfl
  | succ fuel ih =>
    rw [ClassPlan.walk, walkAt]
    cases read : peek input i with
    | none => rfl
    | some e =>
      simp only [item_exact, ih]
      rfl

theorem bracket_exact (p : Policy) (input : String) (i : Nat) :
    captured.bracket RustParserClass.finish p input i = bracketAt p input i := by
  have negated : captured.isNegated input i = RustParserClass.startsNegated input i := by
    rw [captured_class_operands]
    rfl
  rw [ClassPlan.bracket, ClassPlan.entries, negated, bracketAt]
  simp only [walk_exact, Bind.bind, Except.bind]
  cases walkAt p input i (input.toList.length + 1) false
    (i + if RustParserClass.startsNegated input i then 2 else 1) <;> rfl

/-- A successfully scanned class exposes the original ordered items and a
    checkable admission precondition for each Charset normalization call. -/
theorem captured_class_entries (p : Policy) (input : String) (i : Nat) (negated : Bool)
    (scan : ClassWalk) (ok : captured.entries p input i = .ok (negated, scan)) :
    negated = RustParserClass.startsNegated input i ∧
    ∀ entry ∈ scan.entries, RustCharsetAlphabet.Encodable entry.2 := by
  have neg : captured.isNegated input i = RustParserClass.startsNegated input i := by
    rw [captured_class_operands]; rfl
  rw [ClassPlan.entries, neg] at ok
  dsimp only at ok
  rw [walk_exact] at ok
  cases read : walkAt p input i (input.toList.length + 1) false
      (i + if RustParserClass.startsNegated input i then 2 else 1) with
  | error f => rw [read] at ok; cases ok
  | ok scanned =>
    rw [read] at ok
    change Except.ok (RustParserClass.startsNegated input i, scanned) = .ok (negated, scan) at ok
    cases ok
    have raw := (walk_eq p input i (input.toList.length + 1) false
      (i + if RustParserClass.startsNegated input i then 2 else 1)).symm.trans
        (congrArg forget read)
    exact ⟨rfl, RustParserClass.trace_fits (RustParserClass.walk_trace _ _ _ _ _ _ _ raw)⟩

def decodeClass (p : Policy) (input : String) (i : Nat) (out : Result (List Interval × Nat)) :
    (out = bracketAt p input i) → Result Parsed :=
  match out with
  | .error f => fun _ => .error f
  | .ok (ranges, stop) => fun same =>
    let normal := normalized p input i stop ranges same.symm
    .ok ⟨.charSet ⟨ranges, normal.wellFormed, normal.separated⟩ (sourceSpan input i stop), stop⟩

def classNode (p : Policy) (input : String) (i : Nat) : Result Parsed :=
  decodeClass p input i (captured.bracket RustParserClass.finish p input i) (bracket_exact p input i)

theorem decode_class_exact (p : Policy) (input : String) (i : Nat) (out : Result (List Interval × Nat))
    (same : out = bracketAt p input i) : decodeClass p input i out same = classAt p input i := by
  cases out with
  | error f =>
    unfold classAt
    split
    all_goals
      rename_i read
      have fields := same.trans read
      first | (cases fields; rfl) | cases fields
  | ok pair =>
    rcases pair with ⟨ranges, stop⟩
    unfold classAt
    split
    all_goals
      rename_i read
      have fields := same.trans read
      first | (cases fields; rfl) | cases fields

theorem class_node_exact (p : Policy) (input : String) (i : Nat) : classNode p input i = classAt p input i :=
  decode_class_exact p input i _ _

def atom (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar input i = some '[' then classNode p input i
  else MatchRelB2MirEscapeRefine.atom p input inner i

theorem atom_exact (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    atom p input inner i = MatchRelB2MirEscapeRefine.atom p input inner i := by
  unfold atom
  split
  · rename_i read
    rw [class_node_exact, MatchRelB2MirEscapeRefine.atom_exact, MatchRelB2MirAtomRefine.captured_atom_step,
      atomStep, read]
    rfl
  · rfl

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
    layer p input fuel = MatchRelB2MirEscapeRefine.layer p input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirEscapeRefine.layer, ih]
    dsimp only
    congr 1
    funext i
    exact atom_exact p input _ i

def classAlt : MatchRelB2MirParse.Alt := fun p =>
  (layer p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem class_alt_exact : classAlt = MatchRelB2MirEscapeRefine.escapeAlt := by
  funext p
  unfold classAlt MatchRelB2MirEscapeRefine.escapeAlt
  rw [layer_exact]

def publicParse (p : Policy) (input : String) : Except MatchRelB2MirParse.Error RustAstAdapter.Expr :=
  match MatchRelB2MirCaptured.captured.inner classAlt p input with
  | .ok x => .ok x.expr
  | .error f => .error (MatchRelB2MirCaptured.captured.withDefaultHint (MatchRelB2MirWire.nativeError f))

theorem full_wire_exact (p : Policy) (input : String) : publicParse p input = MatchRelB2MirWire.parse p input := by
  rw [publicParse, class_alt_exact]
  exact (MatchRelB2MirEscapeRefine.escape_wire_exact p input).trans (MatchRelB2MirCountRefine.combined_wire_exact p input)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem class_controls :
    ((captured.entries MatchRelB2MirParseRefine.ascii "[^a]" 0).toOption.map Prod.fst) = some true ∧
    ((negationChanged.entries MatchRelB2MirParseRefine.ascii "[^a]" 0).toOption.map Prod.fst) = some false ∧
    ((captured.entries MatchRelB2MirParseRefine.ascii "[a-z]" 0).toOption.map (fun a => a.2.entries.length)) = some 1 ∧
    ((rangeChanged.entries MatchRelB2MirParseRefine.ascii "[a-z]" 0).toOption.map (fun a => a.2.entries.length)) = some 3 ∧
    ((rangeChanged.entries MatchRelB2MirParseRefine.ascii "[a~z]" 0).toOption.map (fun a => a.2.entries.length)) = some 1 := by
  cbv


end RegexRel.MatchRelB2MirClassRefine
