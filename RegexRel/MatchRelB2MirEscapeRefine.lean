module

public import RegexRel.MatchRelB2MirEscapeCaptured

@[expose] public section
namespace RegexRel.MatchRelB2MirEscapeRefine

open MatchRelB2MirEscape MatchRelB2MirEscapeCaptured ParserSites
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed nextChar)
open RustParserLeaves (ReadLeaf Failure)

theorem captured_read (p : Policy) (insideClass : Bool) (input : String) (cursor : Nat) :
    captured.read p insideClass input cursor = RustParserLeaves.parseEscape p insideClass input cursor := by
  rw [captured_escape_operands, EscapePlan.read, RustParserLeaves.parseEscape]
  cases RustParserStream.peek input cursor with
  | none => rfl
  | some e => simp only [standard_dispatch]; rfl

def decodeLeaf (p : Policy) (input : String) (slash : Nat) (out : Except Failure ReadLeaf) :
    (out = RustParserLeaves.parseEscape p false input (slash + 1)) → Except Failure Parsed :=
  match out with
  | .error f => fun _ => .error f
  | .ok ⟨.literal value, span, next⟩ => fun _ => .ok ⟨.literal (RustDebugChar.ofChar value) span, next⟩
  | .ok ⟨.charSet set, span, next⟩ => fun source =>
    let admissible := RustParserLeaves.parsed_escape_set_fits p false input (slash + 1) set span next source.symm
    let valid := (RustCharsetAlphabet.encode_class_correct p.alphabet set admissible).2.1
    .ok ⟨.charSet ⟨RustCharsetAlphabet.encodeClass p.alphabet set, valid.wellFormed, valid.separated⟩ span, next⟩

def build (p : Policy) (input : String) (slash : Nat) : Except Failure Parsed :=
  decodeLeaf p input slash (captured.read p false input (slash + 1)) (captured_read p false input (slash + 1))

theorem decodeLeaf_exact (p : Policy) (input : String) (slash : Nat) (out : Except Failure ReadLeaf)
    (source : out = RustParserLeaves.parseEscape p false input (slash + 1)) :
    decodeLeaf p input slash out source = RustParserRecursive.escapeNode p input slash := by
  cases out with
  | error f =>
    unfold RustParserRecursive.escapeNode
    split
    all_goals
      rename_i observed
      have result := source.trans observed
      first | (cases result; rfl) | cases result
  | ok value =>
    rcases value with ⟨lexical, span, next⟩
    cases lexical <;> unfold RustParserRecursive.escapeNode <;> split
    all_goals
      rename_i observed
      have result := source.trans observed
      first | (cases result; rfl) | cases result

theorem build_exact (p : Policy) (input : String) (slash : Nat) :
    build p input slash = RustParserRecursive.escapeNode p input slash :=
  decodeLeaf_exact p input slash _ _

def escapeNode (p : Policy) (input : String) (slash : Nat) : Result Parsed :=
  annotate (fun error => lexical error.reason error.span ((nextChar input (slash + 1)).getD '\\'))
    (build p input slash)

theorem escape_node_exact (p : Policy) (input : String) (slash : Nat) :
    escapeNode p input slash = escapeAt p input slash := by
  rw [escapeNode, escapeAt, build_exact]

def atom (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  if nextChar input i = some '\\' then escapeNode p input i
  else MatchRelB2MirAtomCaptured.captured.run p input inner i

theorem atom_exact (p : Policy) (input : String) (inner : Nat → Result Parsed) (i : Nat) :
    atom p input inner i = MatchRelB2MirAtomCaptured.captured.run p input inner i := by
  unfold atom
  split
  · rename_i read
    rw [escape_node_exact, MatchRelB2MirAtomRefine.captured_atom_step, atomStep, read]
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
    layer p input fuel = MatchRelB2MirCountRefine.combinedLayer MatchRelB2MirCountCaptured.captured
      MatchRelB2MirGrammarCaptured.captured MatchRelB2MirAtomCaptured.captured p input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirCountRefine.combinedLayer, ih]
    dsimp only
    congr 1
    funext i
    exact atom_exact p input _ i

def escapeAlt : MatchRelB2MirParse.Alt := fun p =>
  (layer p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

theorem escape_alt_exact : escapeAlt = MatchRelB2MirCountRefine.combinedAlt := by
  funext p
  unfold escapeAlt MatchRelB2MirCountRefine.combinedAlt
  rw [layer_exact]

def publicParse (p : Policy) (input : String) : Except MatchRelB2MirParse.Error RustAstAdapter.Expr :=
  match MatchRelB2MirCaptured.captured.inner escapeAlt p input with
  | .ok x => .ok x.expr
  | .error f => .error (MatchRelB2MirCaptured.captured.withDefaultHint (MatchRelB2MirWire.nativeError f))

theorem escape_wire_exact (p : Policy) (input : String) :
    publicParse p input = MatchRelB2MirCountRefine.publicParse p input := by
  rw [publicParse, MatchRelB2MirCountRefine.publicParse, escape_alt_exact]
  rfl

def valueOf : Except Failure ReadLeaf → Option Char
  | .ok ⟨.literal c, _, _⟩ => some c
  | _ => none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem escape_mutations :
    valueOf (captured.read MatchRelB2MirParseRefine.ascii false "\\n" 1) = some '\n' ∧
    valueOf (newlineChanged.read MatchRelB2MirParseRefine.ascii false "\\n" 1) = none ∧
    valueOf (newlineChanged.read MatchRelB2MirParseRefine.ascii false "\\x" 1) = some '\n' ∧
    valueOf (captured.read MatchRelB2MirParseRefine.ascii true "\\b" 1) = some (Char.ofNat 8) ∧
    valueOf (backspaceChanged.read MatchRelB2MirParseRefine.ascii true "\\q" 1) = some (Char.ofNat 8) ∧
    valueOf (captured.read MatchRelB2MirParseRefine.ascii false "\\b" 1) = none := by
  cbv


end RegexRel.MatchRelB2MirEscapeRefine
