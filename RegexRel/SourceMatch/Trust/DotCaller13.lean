module

public import RegexRel.SourceMatch.Trust.CharsetAnyBridge13
public import RegexRel.SourceMatch.Trust.ParserSequence13

/-! The dot arm of parse_atom uses the scalar just consumed by bump, the
two Config fields at the actual call site, and the same span endpoints.
This bridges the admitted dot constructor into the reached parser arm.
The Config and native allocation representations remain environmental
or first-party obligations; the projection returns logical rows and span. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.DotCaller13

open PublicPin (Body pin56131)
open CharsetGraph12 (bodyFor certify)
open RustAstAdapter (Span)
open RustParserStream (Entry sourceSpan)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)

structure Code where
  dispatch : RepeatGuard10.Switch
  order : SpanOperands13.Order
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨[(40,17),(91,16),(46,15),(92,14),(94,13),(36,12),(42,11),(43,11),
      (63,11),(123,11),(41,10)],9⟩,.forward⟩

def site : SpanOperands13.Site :=
  ⟨pin56131,54,"66","copy _2","copy _11","55"⟩

def read (b : Body) : Option Code := do
  guard (ParserSequence13.checkBlocks b
    [(0,[],"_6 = Parser::<'_>::bump(copy _1) -> [return: bb1, unwind unreachable];"),
     (5,["_10 = copy ((_4 as Continue).0: (usize, char));","_2 = copy (_10.0: usize);","_3 = copy (_10.1: char);"],
      "_12 = char::methods::<impl char>::len_utf8(copy _3) -> [return: bb7, unwind unreachable];"),
     (7,["_13 = AddWithOverflow(copy _2, copy _12);"],
      "assert(!move (_13.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _2, move _12) -> [success: bb8, unwind unreachable];"),
     (15,["_90 = no_retag copy ((*_1).3: &config::Config);","_64 = copy ((*_90).0: config::Alphabet);",
           "_91 = no_retag copy ((*_1).3: &config::Config);","_65 = copy ((*_91).4: bool);"],
      "_63 = CharSet::any(move _64, move _65) -> [return: bb54, unwind unreachable];"),
     (55,[],"_61 = Expr::new(move _62, move _66) -> [return: bb56, unwind unreachable];"),
     (56,["_0 = Result::<Expr, FrontendError>::Ok(move _61);"],"goto -> bb71;"),
     (71,[],"return;")])
  let branch ← b.blocks[8]?
  let kind ← b.blocks[54]?
  guard (branch.statements == ["_11 = move (_13.0: usize);"] &&
    kind.statements == ["_62 = ExprKind::CharSet(move _63);"])
  return ⟨← ParserControls13.readSwitch branch.terminator "switchInt(copy _3) -> [", ← site.read b⟩

def decodeBodies (bodies : List Body) : Option {c : Code // c = canonical} := do
  certify canonical (read (← bodyFor pin56131 bodies))

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

structure Image (rows : List String) where
  code : {c : Code // c = canonical}
  body : Body
  selected : bodyFor pin56131 Fix04.PublicPin.pinBodies = some body
  decoded : read body = some code.val
  bound : PublicPin.Bound body rows

def load (rows : List String) : Option (Image rows) := do
  match hs : bodyFor pin56131 Fix04.PublicPin.pinBodies with
  | none => none
  | some b =>
    match hc : certify canonical (read b) with
    | none => none
    | some c =>
      if hb : b.check rows = true then
        some ⟨c,b,hs,CharsetGraph12.certify_read hc,Body.check_iff.mp hb⟩ else none

structure Receipt where
  rows : List Interval
  span : Span
  next : Nat
  deriving DecidableEq

def run {mir : String} (c : Code) (dot : CharsetAny13.Image (Artifact.rows mir))
    (chars : CharsetMatch.Image mir) (cursor : CursorRoute.Image mir)
    (a : Address) (setProgram : CharsetAdmission12.Program)
    (p : Policy) (s : CursorRoute.State) (i : Nat) : Option Receipt := do
  let consumed ← CursorRoute.bump cursor.program {s with pos := i}
  let e ← consumed.item
  guard (c.dispatch.target e.character.toNat = 15)
  let extent ← CursorRoute.atomExtent cursor.program e
  let values ← CharsetAny13.run (CharsetAnyBridge13.calls chars a setProgram)
    dot.code.val p.alphabet p.dotMatchesNewline 9 0 {}
  return ⟨values,c.order.run extent.start extent.stop,consumed.next⟩

theorem Image.exact {mir : String} (im : Image (Artifact.rows mir))
    (dot : CharsetAny13.Image (Artifact.rows mir)) (chars : CharsetMatch.Image mir)
    (cursor : CursorRoute.Image mir) (a : Address) (setProgram : CharsetAdmission12.Program)
    (p : Policy) (s : CursorRoute.State) (i : Nat) (e : Entry)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (seen : RustParserStream.peek s.input i = some e) (isDot : e.character = '.') :
    run im.code.val dot chars cursor a setProgram p s i =
      some ⟨RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline,
        sourceSpan s.input i (i+1),i+1⟩ := by
  rw [im.code.property]
  unfold run
  rw [CursorRoute.bump_exact cursor s entries width, seen]
  simp only [Bind.bind,Option.bind_some,isDot]
  change (do
      guard (canonical.dispatch.target '.'.toNat = 15)
      let extent ← CursorRoute.atomExtent cursor.program e
      let values ← CharsetAny13.run (CharsetAnyBridge13.calls chars a setProgram)
        dot.code.val p.alphabet p.dotMatchesNewline (9+0) 0 {}
      return Receipt.mk values (canonical.order.run extent.start extent.stop) (i+1)) = _
  rw [CharsetAnyBridge13.Image_exact, CursorRoute.atom_extent_exact cursor s.input i e width seen]
  rfl

end RegexRel.SourceMatch.Trust.DotCaller13
