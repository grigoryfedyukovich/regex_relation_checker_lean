module

public import RegexRel.ParserSites

@[expose] public section
namespace RegexRel.MatchRelB2MirParse

open ParserSites
open RegexSourceLanguage (Policy ErrorCategory)
open RustAstAdapter (Expr Span)
open RustParserRecursive (Parsed)
open RustParserAnchors (AnchorError AnchorErrorKind)
open RustParserStream (Entry charIndices peek sourceSpan)

structure Plan where
  initialPos : Nat
  firstAnchorIndex : Nat
  trailingAnchorOffset : Nat
  defaultHint : String
  trailingMessage : String
  startMessage : String
  finishMessage : String
  nestedMessage : String

def standard : Plan :=
  ⟨0, 0, 1, MatchCLI.fallback, "unexpected character ",
    "'^' is only supported at the beginning of the whole regex",
    "'$' is only supported at the end of the whole regex",
    "anchors are only supported at the outer full-expression boundary"⟩

structure Parser where
  input : String
  chars : List Entry
  pos : Nat
  policy : Policy

def Plan.new (p : Plan) (input : String) (policy : Policy) : Parser :=
  ⟨input, charIndices input, p.initialPos, policy⟩

def Parser.peek (p : Parser) : Option Entry := p.chars[p.pos]?

/-- This is the lower recursive parser call. It receives the complete original
    input and policy and returns the AST together with the advanced cursor. -/
abbrev Alt := Parser → Result Parsed

def parserSitesAlt : Alt := fun p => (layer p.policy p.input (6 * (p.input.toList.length + 1))).alt p.pos

def Plan.complete (p : Plan) (parser : Parser) (x : Parsed) : Result Parsed :=
  match ({ parser with pos := x.next } : Parser).peek with
  | none => .ok x
  | some e => .error (bad .unmatchedGroup ⟨e.offset, e.offset + e.character.utf8Size⟩
      (p.trailingMessage ++ MatchCLI.showChar e.character))

def Plan.checkPart (p : Plan) (length : Nat) (item : Expr × Nat) : Option AnchorError :=
  match item.1 with
  | .anchorStart span => if item.2 = p.firstAnchorIndex then none else some ⟨.start, span⟩
  | .anchorEnd span => if item.2 + p.trailingAnchorOffset = length then none else some ⟨.finish, span⟩
  | expr => RustParserAnchors.nested expr

def Plan.findAnchorError (p : Plan) : Expr → Option AnchorError
  | .anchorStart _ | .anchorEnd _ => none
  | .concat pieces _ => pieces.zipIdx.findSome? (p.checkPart pieces.length)
  | expr => RustParserAnchors.nested expr

def Plan.anchorMessage (p : Plan) : AnchorErrorKind → String
  | .start => p.startMessage
  | .finish => p.finishMessage
  | .nested => p.nestedMessage

def Plan.anchor (p : Plan) (x : Parsed) : Result Parsed :=
  match p.findAnchorError x.expr with
  | none => .ok x
  | some err => .error (decline .anchorPosition err.span (p.anchorMessage err.kind))

def Plan.inner (p : Plan) (alt : Alt) (policy : Policy) (input : String) : Result Parsed := do
  let parser := p.new input policy
  let parsed ← alt parser
  let complete ← p.complete parser parsed
  p.anchor complete

structure Error where
  kind : ErrorCategory
  message : String
  span : Span
  hint : Option String
  deriving DecidableEq

def initialHint (f : Fault) : Option String :=
  match f.report with
  | .invalid e => if e.advice = .general then none else some (MatchCLI.help e.advice)
  | .declined e => if e.tip = .general then none else some (MatchCLI.hint e.tip)

def Error.ofFault (f : Fault) : Error :=
  ⟨MatchCLI.severity f.report, MatchCLI.messageOf f.report, f.raw.span, initialHint f⟩

def Plan.withDefaultHint (p : Plan) (e : Error) : Error :=
  if e.hint.isNone then { e with hint := some p.defaultHint } else e

def Plan.run (p : Plan) (alt : Alt) (policy : Policy) (input : String) : Except Error Expr :=
  match p.inner alt policy input with
  | .ok x => .ok x.expr
  | .error f => .error (p.withDefaultHint (Error.ofFault f))

theorem parser_preserves_policy (p : Plan) (policy : Policy) (input : String) :
    (p.new input policy).policy = policy ∧ (p.new input policy).input = input ∧
      (p.new input policy).chars = charIndices input := ⟨rfl, rfl, rfl⟩

theorem trailing_span_exact (input : String) (pos : Nat) (e : Entry) (h : peek input pos = some e)
    (bytes : input.utf8ByteSize < 2^64) :
    (⟨e.offset, e.offset + e.character.utf8Size⟩ : Span) = sourceSpan input pos (pos + 1) ∧
      e.offset + e.character.utf8Size < 2^64 := by
  have observed := RustParserStream.bump_success input pos e h
  have stop := observed.2.2.2.1
  refine ⟨?_, ?_⟩
  · simp only [sourceSpan, observed.2.2.1, stop]
  · rw [← stop]
    exact (RustParserStream.offset_bounded input (pos + 1)).trans_lt bytes

theorem anchor_index_safe (index length : Nat) (bound : index < length) (width : length < 2^64) :
    index + standard.trailingAnchorOffset < 2^64 := by
  change index + 1 < 2^64
  omega

theorem default_hint_preserves (p : Plan) (e : Error) (hint : String) (present : e.hint = some hint) :
    p.withDefaultHint e = e := by simp [Plan.withDefaultHint, present]


end RegexRel.MatchRelB2MirParse
