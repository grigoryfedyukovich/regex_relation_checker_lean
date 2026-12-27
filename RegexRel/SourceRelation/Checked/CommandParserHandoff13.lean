module

public import RegexRel.SourceRelation.Checked.CommandParser13
public import RegexRel.SourceRelation.Checked.NestedOperands
public import RegexRel.SourceMatch.Trust.ParserHandoff13

/-! Use the composed parser result at the public diagnostic boundary and
at the funded handoff of the command's actual online allocation plan.
All decoded images and resource gates come from the same command. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.CommandParserHandoff13

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (defaultAddress)
open RustParserRecursive (Parsed)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)

variable {pin : Canonical.Capture}

def publicResult (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String) :
    Option (Except FrontendError Parsed) :=
  if text.utf8ByteSize < 2^64 then
    (ParserIntegration13.execute (CommandParser13.integration c defaultAddress)
      c.semantic.entry c.semantic.anchors cfg.policy text).map (·.mapError (ParserBoundary13.diagnostic c.semantic.boundary))
  else none

theorem public_exact (c : Command42.Certificate pin) (cfg : NativeConfig)
    (text : String) (width : text.utf8ByteSize < 2^64) :
    publicResult c cfg text = some (Parse.run cfg text) := by
  simp only [publicResult,width,ite_true,CommandParser13.integrated_parse_exact c defaultAddress cfg.policy text width,
    Option.map_some,Parse.run,Parse.execute_exact,
    show ParserBoundary13.diagnostic c.semantic.boundary = Parse.diagnostic from
      funext (ParserBoundary13.diagnostic_exact c.semantic.boundary)]

theorem public_outside (c : Command42.Certificate pin) (cfg : NativeConfig)
    (text : String) (wide : ¬text.utf8ByteSize < 2^64) :
    publicResult c cfg text = none := by
  rw [publicResult,ite_eq_right wide]

theorem nested_exact (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String) :
    publicResult c cfg text = NestedOperands.parse c.matcher.live.parser.frame cfg text := by
  by_cases width : text.utf8ByteSize < 2^64
  · rw [public_exact c cfg text width,NestedOperands.parse_exact _ cfg text width]
  · rw [public_outside c cfg text width,NestedOperands.parse_outside _ cfg text width]

/-- Apply the existing reached call-site switch to the actual composed
    parser result, not to a separately supplied success/error tag. -/
def parseAt {pg : CommandTrace.Program pin} (c : Command42.Certificate pin)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side)
    (text : String) : Option (Except FrontendError Parsed) := do
  let parsed ← publicResult c cfg text
  let (failed, unsupported, expected) := match parsed with
    | .ok _ => (false, false, match side with
      | .regex => 5 | .left => 14 | .right => 23)
    | .error error =>
      let unsupported := decide (error.kind = .unsupported)
      (true, unsupported, match side with
        | .regex => if unsupported then 7 else 8
        | .left => if unsupported then 16 else 17
        | .right => if unsupported then 25 else 26)
  guard (CallRoute.parsePC p.selection.calls side failed unsupported == some expected)
  return parsed

theorem parse_at_exact {pg : CommandTrace.Program pin} (c : Command42.Certificate pin)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side) (text : String) :
    parseAt c p cfg side text = NestedOperands.parseAt c.matcher.live.parser.frame p cfg side text := by
  simp only [parseAt,NestedOperands.parseAt,nested_exact]
  rfl

def read {pg : CommandTrace.Program pin} (c : Command42.Certificate pin)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty text => do
    match ← parseAt c p cfg .regex text with
    | .error error => return .error (frontendFailure .regex error)
    | .ok tree => return .ok (.single (.source text tree.expr))
  | .pair kind left right => do
    match ← parseAt c p cfg .left left with
    | .error error => return .error (frontendFailure .left error)
    | .ok first =>
      match ← parseAt c p cfg .right right with
      | .error error => return .error (frontendFailure .right error)
      | .ok second => return .ok (.paired kind (.source left first.expr) (.source right second.expr))

theorem read_exact {pg : CommandTrace.Program pin} (c : Command42.Certificate pin)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) (x : Request) :
    read c p cfg x = TextPreparation.read p cfg x := by
  have h : read c p cfg x = NestedOperands.read c.matcher.live.parser.frame p cfg x := by
    cases x <;> simp only [read,NestedOperands.read,parse_at_exact] <;> rfl
  rw [h,NestedOperands.read_exact]

theorem left_failure {pg : CommandTrace.Program pin} (c : Command42.Certificate pin)
    (p : TextPreparation.Image pg) (cfg : NativeConfig) (kind)
    (left right : String) (width : left.utf8ByteSize < 2^64) {e : FrontendError}
    (bad : Parse.run cfg left = .error e) :
    read c p cfg (.pair kind left right) = some (.error (frontendFailure .left e)) := by
  rw [read_exact, ← NestedOperands.read_exact c.matcher.live.parser.frame p cfg]
  exact NestedOperands.left_failure _ p cfg kind left right width bad

theorem cursor_init (c : Command42.Certificate pin) (text : String) :
    ParserBoundary13.init c.semantic.boundary (CommandParser13.cursor c) text =
      some (Parser.Cursor.init Parser.Cursor.canonical text) :=
  ParserBoundary13.init_exact _ _ _

theorem cursor_bump (c : Command42.Certificate pin) (s : CursorRoute.State) :
    ParserBoundary13.bump c.semantic.boundary (CommandParser13.cursor c) s =
      CursorRoute.bump (CommandParser13.cursor c).program s :=
  ParserBoundary13.bump_exact _ _ _

def execute (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :=
  ParserHandoff13.execute (CommandParser13.integration c defaultAddress)
    c.semantic.entry c.semantic.anchors c.semantic.boundary c.callers.braces c.matcher.live.guards.scan
    c.matcher.live.parser.parser cfg text width room held

theorem exact_run (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    execute c cfg text width room held =
      ParserHandoff11.execute c.callers.braces c.matcher.live.guards.scan
        c.matcher.live.parser.parser cfg text width room held :=
  ParserHandoff13.exact_run _ _ _ _ _ _ _ _ _ _ _ _

theorem canonical (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    execute c cfg text width room held =
      some (match ParserHandoff11.stopped c.matcher.live.parser.parser cfg text width room held with
      | some bytes => .error bytes
      | none => .ok (Guarded.parse cfg text)) :=
  ParserHandoff13.canonical _ _ _ _ _ _ _ _ _ _ _ _

theorem refused (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held bytes : Nat)
    (refusedAt : ParserHandoff11.stopped c.matcher.live.parser.parser cfg text width room held = some bytes) :
    execute c cfg text width room held = some (.error bytes) :=
  ParserHandoff13.refused _ _ _ _ _ _ _ _ _ _ _ _ _ refusedAt

theorem admitted (c : Command42.Certificate pin) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat)
    (funded : ParserHandoff11.stopped c.matcher.live.parser.parser cfg text width room held = none) :
    execute c cfg text width room held = some (.ok (Guarded.parse cfg text)) :=
  ParserHandoff13.admitted _ _ _ _ _ _ _ _ _ _ _ _ funded

end RegexRel.SourceRelation.Checked.CommandParserHandoff13
