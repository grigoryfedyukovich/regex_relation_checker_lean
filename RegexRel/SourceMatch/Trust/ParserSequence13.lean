module

public import RegexRel.SourceMatch.Trust.ParserSpanInvariant13
public import RegexRel.SourceMatch.Trust.ParserControls13
public import RegexRel.SourceMatch.Trust.ParserBranch12
public import RegexRel.SourceMatch.Trust.SpanOperands13
public import RegexRel.SourceMatch.Trust.CursorRoute

/-! Normal-return finalization of parse_concat and parse_alt. Read the
initial current_offset call, last/map/unwrap_or path, captured closure
projection, vector length branch, constructor and span operands. The
span invariant eliminates the extra assumption that the last child ends
at the cursor. Recursive calls and vector representation remain outside
this projection. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserSequence13

open PublicPin (Body Block pin54102 pin54401 pin54411 pin54647)
open CharsetGraph12 (bodyFor certify)
open RustAstAdapter (Expr Span)
open RustParserStream (currentOffset sourceSpan)
open RustParserRecursive (Sequence Parsed concatNode altNode)
open ParserSpanInvariant13
open SpanOperands13 (Order)

inductive Project where
  | start | stop
  deriving DecidableEq, Repr

def Project.run (p : Project) (e : Expr) : Nat :=
  match p with | .start => e.span.start | .stop => e.span.stop

def readProjection (b : Body) : Option Project := do
  let [bb] := b.blocks | none
  let [stmt] := bb.statements | none
  guard (bb.terminator == "return;" && b.occurrences == 1)
  if stmt == "_0 = copy (((*_2).1: ast::Span).0: usize);" then return .start
  else if stmt == "_0 = copy (((*_2).1: ast::Span).1: usize);" then return .stop
  else none

def checkBlocks (b : Body) (ss : List (Nat × List String × String)) : Bool :=
  ss.all fun (i,stmts,term) =>
    (b.blocks[i]?).any fun bb => bb.statements == stmts && bb.terminator == term

def altPlumbing : List (Nat × List String × String) :=
  [(0,["_40 = const false;","_3 = &(*_1);"],"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"),
   (23,["_28 = &_4;"],"_27 = <Vec<Expr> as Deref>::deref(move _28) -> [return: bb24, unwind unreachable];"),
   (24,[],"_26 = core::slice::<impl [Expr]>::last(copy _27) -> [return: bb25, unwind unreachable];"),
   (25,[],"_25 = std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:123:39: 123:45}>(move _26, const ZeroSized: {closure@src/parser.rs:123:39: 123:45}) -> [return: bb26, unwind unreachable];"),
   (26,[],"_24 = std::option::Option::<usize>::unwrap_or(move _25, copy _2) -> [return: bb27, unwind unreachable];"),
   (27,["_31 = &_4;"],"_30 = Vec::<Expr>::len(move _31) -> [return: bb28, unwind unreachable];"),
   (29,["_34 = &mut _4;"],"_33 = Vec::<Expr>::pop(move _34) -> [return: bb30, unwind unreachable];"),
   (30,["_35 = const \"one branch\";"],"_32 = std::option::Option::<Expr>::expect(move _33, move _35) -> [return: bb31, unwind unreachable];"),
   (31,["_0 = Result::<Expr, FrontendError>::Ok(move _32);"],"goto -> bb35;"),
   (33,[],"_36 = Expr::new(move _37, move _39) -> [return: bb34, unwind unreachable];"),
   (34,["_0 = Result::<Expr, FrontendError>::Ok(move _36);"],"goto -> bb35;")]

def concatPlumbing : List (Nat × List String × String) :=
  [(0,["_35 = const false;","_3 = &(*_1);"],"_2 = Parser::<'_>::current_offset(move _3) -> [return: bb1, unwind unreachable];"),
   (16,["_21 = &_4;"],"_20 = <Vec<Expr> as Deref>::deref(move _21) -> [return: bb17, unwind unreachable];"),
   (17,[],"_19 = core::slice::<impl [Expr]>::last(copy _20) -> [return: bb18, unwind unreachable];"),
   (18,[],"_18 = std::option::Option::<&Expr>::map::<usize, {closure@src/parser.rs:140:36: 140:42}>(move _19, const ZeroSized: {closure@src/parser.rs:140:36: 140:42}) -> [return: bb19, unwind unreachable];"),
   (19,[],"_17 = std::option::Option::<usize>::unwrap_or(move _18, copy _2) -> [return: bb20, unwind unreachable];"),
   (20,["_23 = &_4;"],"_22 = Vec::<Expr>::len(move _23) -> [return: bb21, unwind unreachable];"),
   (23,["_29 = &mut _4;"],"_28 = Vec::<Expr>::pop(move _29) -> [return: bb27, unwind unreachable];"),
   (24,["_25 = ExprKind::Empty;"],"_26 = Span::new(copy _2, copy _2) -> [return: bb25, unwind unreachable];"),
   (25,[],"_24 = Expr::new(move _25, move _26) -> [return: bb26, unwind unreachable];"),
   (26,["_0 = Result::<Expr, FrontendError>::Ok(move _24);"],"goto -> bb31;"),
   (27,["_30 = const \"one part\";"],"_27 = std::option::Option::<Expr>::expect(move _28, move _30) -> [return: bb28, unwind unreachable];"),
   (28,["_0 = Result::<Expr, FrontendError>::Ok(move _27);"],"goto -> bb31;"),
   (29,[],"_31 = Expr::new(move _32, move _34) -> [return: bb30, unwind unreachable];"),
   (30,["_0 = Result::<Expr, FrontendError>::Ok(move _31);"],"goto -> bb31;")]

def altSite : SpanOperands13.Site :=
  ⟨pin54102,32,"39","copy _2","copy _24","33"⟩

def concatSite : SpanOperands13.Site :=
  ⟨pin54411,22,"34","copy _2","copy _17","29"⟩

structure Code where
  altProjection : Project
  concatProjection : Project
  altOrder : Order
  concatOrder : Order
  altCount : ParserBranch12.Threshold
  concatCount : RepeatGuard10.Switch
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨.stop,.stop,.forward,.forward,⟨⟨.eq,32,29⟩,1⟩,⟨[(0,24),(1,23)],22⟩⟩

def read (alt altMap concat concatMap : Body) : Option Code := do
  guard (checkBlocks alt altPlumbing && checkBlocks concat concatPlumbing)
  let ab ← alt.blocks[32]?
  let cb ← concat.blocks[22]?
  guard (ab.statements == ["_40 = const false;","_38 = move _4;","_37 = ExprKind::Alt(move _38);"] &&
    cb.statements == ["_35 = const false;","_33 = move _4;","_32 = ExprKind::Concat(move _33);"])
  let count ← concat.blocks[21]?
  guard count.statements.isEmpty
  return ⟨← readProjection altMap,← readProjection concatMap,
    ← altSite.read alt,← concatSite.read concat,
    ← ParserBranch12.readRight alt 28 "_29" "move _30" ParserBranch12.natConst,
    ← ParserControls13.readSwitch count.terminator "switchInt(copy _22) -> ["⟩

def templates : List Body := [pin54102,pin54401,pin54411,pin54647]

def decodeBodies (bodies : List Body) : Option {c : Code // c = canonical} := do
  let a ← bodyFor pin54102 bodies
  let am ← bodyFor pin54401 bodies
  let c ← bodyFor pin54411 bodies
  let cm ← bodyFor pin54647 bodies
  certify canonical (read a am c cm)

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

def endByte (p : Project) (start : Nat) (xs : List Expr) : Nat :=
  (xs.getLast?.map p.run).getD start

/-- pop/expect on a singleton returns its existing expression, rather than
constructing or changing its span. In the other arms the decoded
projection determines the final span byte. -/
def finishConcat (c : Code) (start : Nat) (xs : List Expr) : Option Expr :=
  match c.concatCount.target xs.length with
  | 24 => some (.empty ⟨start,start⟩)
  | 23 => xs.getLast?
  | 22 => some (.concat xs (c.concatOrder.run start (endByte c.concatProjection start xs)))
  | _ => none

def finishAlt (c : Code) (start : Nat) (first : Expr) (later : List Expr) : Option Expr :=
  let xs := first :: later
  match c.altCount.branch.run xs.length c.altCount.value with
  | 29 => xs.getLast?
  | 32 => some (.alt xs (c.altOrder.run start (endByte c.altProjection start xs)))
  | _ => none

theorem finish_concat (input : String) (start : Nat) (xs : Sequence)
    (ends : End input start xs) :
    finishConcat canonical (currentOffset input start) xs.expressions =
      some (concatNode input start xs.next xs.expressions) := by
  rcases xs with ⟨pieces,next⟩
  cases pieces with
  | nil => rfl
  | cons first later =>
    cases later with
    | nil => rfl
    | cons second tail =>
      change some (Expr.concat (first::second::tail)
        ⟨currentOffset input start,lastEnd (currentOffset input start) (first::second::tail)⟩) =
        some (Expr.concat (first::second::tail) (sourceSpan input start next))
      rw [show lastEnd (currentOffset input start) (first::second::tail) = currentOffset input next from ends]
      rfl

theorem finish_alt (input : String) (start mid : Nat) (first : Expr) (tail : Sequence)
    (firstEnd : first.span.stop = currentOffset input mid) (ends : End input mid tail) :
    finishAlt canonical (currentOffset input start) first tail.expressions =
      some (altNode input start tail.next first tail.expressions) := by
  have finished := cons_end input start mid tail.next first tail.expressions firstEnd ends
  rcases tail with ⟨xs,next⟩
  cases xs with
  | nil => rfl
  | cons x xs =>
    change some (Expr.alt (first::x::xs)
      ⟨currentOffset input start,lastEnd (currentOffset input start) (first::x::xs)⟩) =
      some (Expr.alt (first::x::xs) (sourceSpan input start next))
    rw [finished]; rfl

def bound (rows : List String) (bodies : List Body) : Bool :=
  templates.all fun t => (bodyFor t bodies).any (·.check rows)

structure Image (rows : List String) where
  code : {c : Code // c = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  checked : bound rows Fix04.PublicPin.pinBodies = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some c => if hb : bound rows Fix04.PublicPin.pinBodies = true then some ⟨c,h,hb⟩ else none

theorem Image.body_bound (im : Image rows) {body template : Body}
    (used : template ∈ templates) (selected : bodyFor template Fix04.PublicPin.pinBodies = some body) :
    PublicPin.Bound body rows := by
  have h := List.all_eq_true.mp im.checked template used
  change (bodyFor template Fix04.PublicPin.pinBodies).any (·.check rows) = true at h
  rw [selected] at h
  exact Body.check_iff.mp h

/-- The byte start is produced by the same admitted cursor image, while
the final byte follows from the proved recursive sequence invariant. -/
theorem Image.concat_run {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (state : CursorRoute.State)
    (entries : state.entries = RustParserStream.charIndices state.input)
    (p : RegexSourceLanguage.Policy) (fuel start : Nat) (out : Sequence)
    (ran : RustParserRecursive.concatenating p state.input fuel start = .ok out) :
    (CursorRoute.offset cursor.program {state with pos := start}).bind
      (fun initial => finishConcat im.code.val initial out.expressions) =
      some (concatNode state.input start out.next out.expressions) := by
  rw [CursorRoute.offset_exact cursor state entries, im.code.property]
  exact finish_concat state.input start out ((phases_extent p state.input fuel).2.1 start out ran).2

theorem Image.alt_run {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (state : CursorRoute.State)
    (entries : state.entries = RustParserStream.charIndices state.input)
    (p : RegexSourceLanguage.Policy) (fuel start : Nat) (first tail : Sequence)
    (began : RustParserRecursive.concatenating p state.input fuel start = .ok first)
    (ended : RustParserRecursive.alternatives p state.input fuel first.next = .ok tail) :
    (CursorRoute.offset cursor.program {state with pos := start}).bind
      (fun initial => finishAlt im.code.val initial
        (concatNode state.input start first.next first.expressions) tail.expressions) =
      some (altNode state.input start tail.next
        (concatNode state.input start first.next first.expressions) tail.expressions) := by
  rw [CursorRoute.offset_exact cursor state entries, im.code.property]
  have phases := phases_extent p state.input fuel
  have h := phases.2.1 start first began
  exact finish_alt state.input start first.next _ tail
    (congrArg Span.stop (concat_extent state.input start first h.1 h.2))
    (phases.2.2.1 first.next tail ended)

/-- The diagnostic parser layer used by the checked frontend uses the
same successful syntax values. This is a transfer theorem, not an
additional premise about expression spans. -/
theorem Image.concat_layer {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (state : CursorRoute.State)
    (entries : state.entries = RustParserStream.charIndices state.input)
    (p : RegexSourceLanguage.Policy) (fuel start : Nat) (out : Sequence)
    (ran : (ParserSites.layer p state.input fuel).cat start = .ok out) :
    (CursorRoute.offset cursor.program {state with pos := start}).bind
      (fun initial => finishConcat im.code.val initial out.expressions) =
      some (concatNode state.input start out.next out.expressions) := by
  apply im.concat_run cursor state entries p fuel
  rw [← (ParserSites.layer_eq p state.input fuel).2.1 start, ran]
  rfl

theorem Image.alt_layer {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (state : CursorRoute.State)
    (entries : state.entries = RustParserStream.charIndices state.input)
    (p : RegexSourceLanguage.Policy) (fuel start : Nat) (first tail : Sequence)
    (began : (ParserSites.layer p state.input fuel).cat start = .ok first)
    (ended : (ParserSites.layer p state.input fuel).branches first.next = .ok tail) :
    (CursorRoute.offset cursor.program {state with pos := start}).bind
      (fun initial => finishAlt im.code.val initial
        (concatNode state.input start first.next first.expressions) tail.expressions) =
      some (altNode state.input start tail.next
        (concatNode state.input start first.next first.expressions) tail.expressions) := by
  apply im.alt_run cursor state entries p fuel
  · rw [← (ParserSites.layer_eq p state.input fuel).2.1 start, began]; rfl
  · rw [← (ParserSites.layer_eq p state.input fuel).2.2.1 first.next, ended]; rfl

end RegexRel.SourceMatch.Trust.ParserSequence13
