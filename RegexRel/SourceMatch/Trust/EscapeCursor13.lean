module

public import RegexRel.SourceMatch.Trust.ParserSequence13

/-! The escape parser reads the preceding tuple (saturating_sub, get,
map, unwrap_or 0) before consuming an escaped scalar. The fallback is
not the general model's EOF offset. Prove equality only on reached
escape calls, where the preceding backslash was successfully consumed.
This covers both the trailing-backslash diagnostic and normal scalar
span; literal/shorthand classification is a separate admitted service. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.EscapeCursor13

open PublicPin (Body pin56705 pin57145)
open CharsetGraph12 (bodyFor certify)
open RustAstAdapter (Span)
open RustParserStream (Entry sourceSpan currentOffset)

inductive Projection where
  | byte | charTag
  deriving DecidableEq, Repr

def Projection.run (p : Projection) (e : Entry) : Nat :=
  match p with | .byte => e.offset | .charTag => e.character.toNat

structure Code where
  previous : Nat
  fallback : Nat
  project : Projection
  branch : RepeatGuard10.Switch
  presentOrder : SpanOperands13.Order
  absentOrder : SpanOperands13.Order
  deriving DecidableEq, Repr

def canonical : Code := ⟨1,0,.byte,⟨[(1,10),(0,11)],64⟩,.forward,.forward⟩

def presentSite : SpanOperands13.Site :=
  ⟨pin56705,13,"17","copy _3","move _18","14"⟩

def absentSite : SpanOperands13.Site :=
  ⟨pin56705,6,"11","copy _3","move _12","7"⟩

def plumbing : List (Nat × List String × String) :=
  [(0,["_7 = &((*_1).1: std::vec::Vec<(usize, char)>);"],"_6 = <Vec<(usize, char)> as Deref>::deref(move _7) -> [return: bb1, unwind unreachable];"),
   (2,[],"_5 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _6, move _8) -> [return: bb3, unwind unreachable];"),
   (3,[],"_4 = std::option::Option::<&(usize, char)>::map::<usize, {closure@src/parser.rs:359:18: 359:31}>(move _5, const ZeroSized: {closure@src/parser.rs:359:18: 359:31}) -> [return: bb4, unwind unreachable];"),
   (5,[],"_15 = Parser::<'_>::bump(copy _1) -> [return: bb9, unwind unreachable];"),
   (7,[],"_10 = FrontendError::syntax::<&str>(const \"trailing backslash\", move _11) -> [return: bb8, unwind unreachable];"),
   (8,["_0 = Result::<Expr, FrontendError>::Err(move _10);"],"goto -> bb63;"),
   (10,["_13 = copy (((_15 as Some).0: (usize, char)).0: usize);","_14 = copy (((_15 as Some).0: (usize, char)).1: char);"],
     "_19 = char::methods::<impl char>::len_utf8(copy _14) -> [return: bb12, unwind unreachable];"),
   (11,["_60 = no_retag copy ((*_1).0: &str);"],"_12 = core::str::<impl str>::len(copy _60) -> [return: bb6, unwind unreachable];"),
   (12,["_20 = AddWithOverflow(copy _13, copy _19);"],
     "assert(!move (_20.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _13, move _19) -> [success: bb13, unwind unreachable];"),
   (63,[],"return;")]

def readProjection (b : Body) : Option Projection := do
  let [bb] := b.blocks | none
  guard (bb.terminator == "return;" && b.occurrences == 1)
  if bb.statements == ["_3 = &((*_2).0: usize);","_0 = copy (*_3);"] then return .byte
  else none

def read (b closure : Body) : Option Code := do
  guard (ParserSequence13.checkBlocks b plumbing)
  let prior ← b.blocks[1]?
  let fallback ← b.blocks[4]?
  let skipped ← b.blocks[6]?
  let branch ← b.blocks[9]?
  let span ← b.blocks[13]?
  guard (prior.statements == ["_9 = copy ((*_1).2: usize);"] && fallback.statements.isEmpty &&
    skipped.statements.isEmpty && branch.statements == ["_16 = discriminant(_15);"] &&
    span.statements == ["_18 = move (_20.0: usize);"])
  let sub ← RepeatGuard10.enclosed prior.terminator "_8 = core::num::<impl usize>::saturating_sub(move _9, const "
    "_usize) -> [return: bb2, unwind unreachable];"
  let defaultByte ← RepeatGuard10.enclosed fallback.terminator "_3 = std::option::Option::<usize>::unwrap_or(move _4, const "
    "_usize) -> [return: bb5, unwind unreachable];"
  return ⟨← sub.toNat?,← defaultByte.toNat?,← readProjection closure,
    ← ParserControls13.readSwitch branch.terminator "switchInt(move _16) -> [",
    ← presentSite.read b,← absentSite.read b⟩

def decodeBodies (bs : List Body) : Option {c : Code // c = canonical} := do
  certify canonical (read (← bodyFor pin56705 bs) (← bodyFor pin57145 bs))

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

def previousByte (c : Code) (s : CursorRoute.State) (i : Nat) : Nat :=
  (s.entries[i-c.previous]?.map c.project.run).getD c.fallback

/-- No preceding tuple is manufactured from the byte length: the proof
uses the actual successful read of the already-consumed slash. -/
theorem previous_exact (s : CursorRoute.State) (entries : s.entries = RustParserStream.charIndices s.input)
    (slash : Nat) (e : Entry) (seen : RustParserStream.peek s.input slash = some e) :
    previousByte canonical s (slash+1) = currentOffset s.input slash := by
  unfold previousByte
  simp only [canonical, Nat.add_sub_cancel]
  rw [entries]
  change (RustParserStream.peek s.input slash |>.map Projection.byte.run).getD 0 = _
  rw [seen]
  exact (RustParserStream.bump_success s.input slash e seen).2.2.1

structure Receipt where
  item : Option Char
  span : Span
  next : Nat
  deriving DecidableEq

def run {mir : String} (c : Code) (cursor : CursorRoute.Image mir)
    (s : CursorRoute.State) (i : Nat) : Option Receipt := do
  let initial := previousByte c s i
  let consumed ← CursorRoute.bump cursor.program {s with pos := i}
  match c.branch.target (if consumed.item.isSome then 1 else 0),consumed.item with
  | 11,none => return ⟨none,c.absentOrder.run initial s.input.utf8ByteSize,consumed.next⟩
  | 10,some entry =>
    let stop ← CursorRoute.checked .add entry.offset entry.character.utf8Size
    return ⟨some entry.character,c.presentOrder.run initial stop,consumed.next⟩
  | _,_ => none

structure Image (rows : List String) where
  code : {c : Code // c = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : [pin56705,pin57145].all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some c =>
    if hb : [pin56705,pin57145].all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨c,h,hb⟩ else none

theorem Image.exact {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (slash : Nat) (e : Entry)
    (seen : RustParserStream.peek s.input slash = some e) :
    run im.code.val cursor s (slash+1) =
      some (match RustParserStream.peek s.input (slash+1) with
        | none => ⟨none,sourceSpan s.input slash (slash+1),slash+1⟩
        | some next => ⟨some next.character,sourceSpan s.input slash (slash+1+1),slash+1+1⟩) := by
  rw [im.code.property]
  unfold run
  rw [previous_exact s entries slash e seen, CursorRoute.bump_exact cursor s entries width]
  cases found : RustParserStream.peek s.input (slash+1) with
  | none =>
    simp [canonical,RepeatGuard10.Switch.target,List.lookup,SpanOperands13.Order.run,sourceSpan,currentOffset,found]
  | some next =>
    have fit := Parser.trailing_stop_fits s.input (slash+1) next width found
    have step := RustParserStream.bump_success s.input (slash+1) next found
    change next.offset + next.character.utf8Size < 18446744073709551616 at fit
    simp [canonical,RepeatGuard10.Switch.target,List.lookup,SpanOperands13.Order.run,sourceSpan,CursorRoute.checked,
      fit,step.2.2.2.1]

end RegexRel.SourceMatch.Trust.EscapeCursor13
