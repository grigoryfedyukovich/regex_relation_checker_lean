module

public import RegexRel.SourceMatch.Trust.ParserSequence13
public import RegexRel.SourceMatch.Trust.AnchorBridge12

/-! Normal-return entry projection for parse_inner: alternative error
propagation, lookahead of the same returned cursor, trailing scalar
diagnostic, and the anchor validator called only at end of input. The
formatting and live-allocation contracts remain separate. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserEntry13

open PublicPin (Body pin53732)
open CharsetGraph12 (bodyFor certify)
open RustParserRecursive (Parsed)
open RustParserStream (Entry sourceSpan)

structure Code where
  alt : RepeatGuard10.Switch
  trailing : RepeatGuard10.Switch
  anchors : RepeatGuard10.Switch
  spanOrder : SpanOperands13.Order
  deriving DecidableEq, Repr

def canonical : Code := ⟨⟨[(0,5),(1,6)],4⟩,⟨[(1,8),(0,17)],4⟩,⟨[(0,20),(1,21)],4⟩,.forward⟩

def spanSite : SpanOperands13.Site := ⟨pin53732,14,"26","copy _14","move _27","15"⟩

def plumbing : List (Nat × List String × String) :=
  [(0,[],"_3 = Parser::<'_>::new(copy _1, copy _2) -> [return: bb1, unwind unreachable];"),
   (1,["_7 = &mut _3;"],"_6 = Parser::<'_>::parse_alt(move _7) -> [return: bb2, unwind unreachable];"),
   (2,[],"_5 = <Result<Expr, FrontendError> as Try>::branch(move _6) -> [return: bb3, unwind unreachable];"),
   (4,[],"unreachable;"),
   (5,["_10 = move ((_5 as Continue).0: ast::Expr);","_4 = move _10;","_12 = &_3;"],
      "_11 = Parser::<'_>::peek(move _12) -> [return: bb7, unwind unreachable];"),
   (6,["_9 = move ((_5 as Break).0: std::result::Result<!, parser::FrontendError>);"],
      "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _9) -> [return: bb23, unwind unreachable];"),
   (8,["_14 = copy (((_11 as Some).0: (usize, char)).0: usize);","_15 = copy (((_11 as Some).0: (usize, char)).1: char);",
        "_21 = &_15;","_20 = (move _21,);","_36 = no_retag copy (_20.0: &char);"],
      "_23 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _36) -> [return: bb9, unwind unreachable];"),
   (9,["_22 = [move _23];",r###"_24 = const b"\x15unexpected character \xc0\x00";"###,"_25 = &_22;"],
      "_19 = Arguments::<'_>::new::<24, 1>(move _24, copy _25) -> [return: bb10, unwind unreachable];"),
   (10,[],"_18 = format(move _19) -> [return: bb11, unwind unreachable];"),
   (11,[],"_17 = must_use::<std::string::String>(move _18) -> [return: bb12, unwind unreachable];"),
   (12,[],"_28 = char::methods::<impl char>::len_utf8(copy _15) -> [return: bb13, unwind unreachable];"),
   (13,["_29 = AddWithOverflow(copy _14, copy _28);"],
      "assert(!move (_29.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _14, move _28) -> [success: bb14, unwind unreachable];"),
   (15,[],"_16 = FrontendError::syntax::<std::string::String>(move _17, move _26) -> [return: bb16, unwind unreachable];"),
   (16,["_0 = Result::<Expr, FrontendError>::Err(move _16);"],"goto -> bb22;"),
   (17,["_32 = &_4;"],"_31 = validate_anchors(copy _32) -> [return: bb18, unwind unreachable];"),
   (18,[],"_30 = <Result<(), FrontendError> as Try>::branch(move _31) -> [return: bb19, unwind unreachable];"),
   (20,["_35 = move _4;","_0 = Result::<Expr, FrontendError>::Ok(move _35);"],
      "drop(_3) -> [return: bb24, unwind unreachable];"),
   (21,["_34 = move ((_30 as Break).0: std::result::Result<!, parser::FrontendError>);"],
      "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _34) -> [return: bb22, unwind unreachable];"),
   (22,[],"drop(_4) -> [return: bb23, unwind unreachable];"),
   (23,[],"drop(_3) -> [return: bb24, unwind unreachable];"),
   (24,[],"return;")]

def read (body : Body) : Option Code := do
  guard (body.blocks.length == 25 && ParserSequence13.checkBlocks body plumbing)
  let a ← body.blocks[3]?
  let t ← body.blocks[7]?
  let s ← body.blocks[14]?
  let v ← body.blocks[19]?
  guard (a.statements == ["_8 = discriminant(_5);"] && t.statements == ["_13 = discriminant(_11);"] &&
    s.statements == ["_27 = move (_29.0: usize);"] && v.statements == ["_33 = discriminant(_30);"])
  return ⟨← ParserControls13.readSwitch a.terminator "switchInt(move _8) -> [",
    ← ParserControls13.readSwitch t.terminator "switchInt(move _13) -> [",
    ← ParserControls13.readSwitch v.terminator "switchInt(move _33) -> [",
    ← spanSite.read body⟩

def decodeBodies (bs : List Body) : Option {c : Code // c = canonical} :=
  (bodyFor pin53732 bs).bind fun b => certify canonical (read b)

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  code : {c : Code // c = canonical}
  body : Body
  selected : bodyFor pin53732 Fix04.PublicPin.pinBodies = some body
  decoded : read body = some code.val
  bound : PublicPin.Bound body rows

def load (rows : List String) : Option (Image rows) := do
  match hs : bodyFor pin53732 Fix04.PublicPin.pinBodies with
  | none => none
  | some b =>
    match hc : certify canonical (read b) with
    | none => none
    | some c => if hb : b.check rows = true then
        some ⟨c,b,hs,CharsetGraph12.certify_read hc,Body.check_iff.mp hb⟩ else none

def run {mir : String} (c : Code) (cursor : CursorRoute.Image mir)
    (anchor : AnchorBridge12.Image (Artifact.rows mir)) (s : CursorRoute.State)
    (parsed : ParserSites.Result Parsed) : Option (ParserSites.Result Parsed) := do
  let tag := match parsed with | .ok _ => 0 | .error _ => 1
  match c.alt.target tag, parsed with
  | 6,.error e => return .error e
  | 5,.ok x =>
    let item ← CursorRoute.peek cursor.program {s with pos := x.next}
    match c.trailing.target (if item.isSome then 1 else 0), item with
    | 8,some e =>
      let endpoint ← CursorRoute.checked .add e.offset e.character.utf8Size
      let place := c.spanOrder.run e.offset endpoint
      return .error (ParserSites.bad .unmatchedGroup place ("unexpected character " ++ MatchCLI.showChar e.character))
    | 17,none =>
      let check ← AnchorBridge12.validate anchor.code x.expr
      match c.anchors.target (if check.isSome then 1 else 0),check with
      | 20,none => return .ok x
      | 21,some e => return .error (ParserSites.decline .anchorPosition e.span (MatchCLI.anchorText e.kind))
      | _,_ => none
    | _,_ => none
  | _,_ => none

theorem Image.exact {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (anchor : AnchorBridge12.Image (Artifact.rows mir))
    (s : CursorRoute.State) (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (parsed : ParserSites.Result Parsed) :
    run im.code.val cursor anchor s parsed =
      some (parsed >>= fun x => ParserSites.complete s.input x >>= ParserSites.anchor) := by
  rw [im.code.property]
  cases parsed with
  | error e => rfl
  | ok x =>
    simp [run,canonical,RepeatGuard10.Switch.target,List.lookup,Bind.bind,Except.bind]
    rw [CursorRoute.peek_exact cursor s entries]
    unfold ParserSites.complete RustParserRecursive.nextChar
    cases seen : RustParserStream.peek s.input x.next with
    | none =>
      simp only [Option.bind_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      rw [AnchorBridge12.validate_exact]
      unfold ParserSites.anchor
      cases RustParserAnchors.validateAnchors x.expr <;> rfl
    | some e =>
      have fit := Parser.trailing_stop_fits s.input x.next e width seen
      have step := RustParserStream.bump_success s.input x.next e seen
      change e.offset + e.character.utf8Size < 18446744073709551616 at fit
      simp [CursorRoute.checked,fit,SpanOperands13.Order.run,sourceSpan,step.2.2.2.1,← step.2.2.1]

/-- Construction and the initial alternative call consume the cursor
state returned by the admitted constructor. Native recursive service
execution is still supplied as a callback. -/
def execute {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (anchor : AnchorBridge12.Image (Artifact.rows mir))
    (input : String) (altService : CursorRoute.State → ParserSites.Result Parsed) :
    Option (ParserSites.Result Parsed) := do
  let initial ← CursorRoute.init cursor.program input
  run im.code.val cursor anchor initial (altService initial)

def layerService (p : RegexSourceLanguage.Policy) (s : CursorRoute.State) : ParserSites.Result Parsed :=
  (ParserSites.layer p s.input (6*(s.input.toList.length+1))).alt s.pos

theorem Image.parse_exact {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (anchor : AnchorBridge12.Image (Artifact.rows mir))
    (p : RegexSourceLanguage.Policy) (input : String) (width : input.utf8ByteSize < 2^64) :
    execute im cursor anchor input (layerService p) = some (ParserSites.parse p input) := by
  unfold execute
  rw [CursorRoute.init_exact cursor input]
  let initial := Parser.Cursor.init Parser.Cursor.canonical input
  change run im.code.val cursor anchor initial (layerService p initial) = _
  rw [im.exact cursor anchor initial rfl width]
  unfold initial layerService Parser.Cursor.init Parser.Cursor.canonical ParserSites.parse ParserSites.whole
  cases (ParserSites.layer p input (6*(input.toList.length+1))).alt 0 <;> rfl

end RegexRel.SourceMatch.Trust.ParserEntry13
