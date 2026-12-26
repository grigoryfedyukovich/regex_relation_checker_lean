module

public import RegexRel.SourceMatch.Trust.ParserSequence13
public import RegexRel.SourceMatch.Trust.ParserChoiceBridge13

/-! The two parser sequence loops: normal value and error flow through
the actual calls, Try split, and vector push. The callbacks stand for the
recursive parser services; the theorem instantiates them with the model
services and proves the result as a function of the loop's starting
cursor and accumulator. Fuel is the finite model's recursion budget,
not a claim about a stored Rust fuel variable. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserLoop13

open RustParserRecursive (Parsed Sequence atom concatenating alternatives fuelRefusal)
open RustParserLeaves (Failure)
open RustAstAdapter (Expr)
open RegexSourceLanguage (Policy)
open PublicPin (Body pin54102 pin54411)
open CharsetGraph12 (bodyFor)

def altCalls : List (Nat × List String × String) :=
  [(2,[],"_8 = Parser::<'_>::parse_concat(copy _1) -> [return: bb3, unwind unreachable];"),
   (3,[],"_7 = <Result<Expr, FrontendError> as Try>::branch(move _8) -> [return: bb4, unwind unreachable];"),
   (4,["_9 = discriminant(_7);"],"switchInt(move _9) -> [0: bb6, 1: bb7, otherwise: bb5];"),
   (7,["_10 = move ((_7 as Break).0: std::result::Result<!, parser::FrontendError>);"],
      "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _10) -> [return: bb8, unwind unreachable];"),
   (16,[],"_16 = Parser::<'_>::bump(copy _1) -> [return: bb17, unwind unreachable];"),
   (17,["_18 = &mut _4;"],"_20 = Parser::<'_>::parse_concat(copy _1) -> [return: bb18, unwind unreachable];"),
   (18,[],"_19 = <Result<Expr, FrontendError> as Try>::branch(move _20) -> [return: bb19, unwind unreachable];"),
   (19,["_21 = discriminant(_19);"],"switchInt(move _21) -> [0: bb20, 1: bb21, otherwise: bb5];"),
   (20,["_23 = move ((_19 as Continue).0: ast::Expr);"],"_17 = Vec::<Expr>::push(move _18, copy _23) -> [return: bb10, unwind unreachable];"),
   (21,["_22 = move ((_19 as Break).0: std::result::Result<!, parser::FrontendError>);"],
      "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _22) -> [return: bb22, unwind unreachable];")]

def concatCalls : List (Nat × List String × String) :=
  [(1,[],"_4 = Vec::<Expr>::new() -> [return: bb2, unwind unreachable];"),
   (2,["_35 = const true;"],"goto -> bb3;"),
   (9,["_11 = &mut _4;"],"_13 = Parser::<'_>::parse_repeat(copy _1) -> [return: bb10, unwind unreachable];"),
   (10,[],"_12 = <Result<Expr, FrontendError> as Try>::branch(move _13) -> [return: bb11, unwind unreachable];"),
   (11,["_14 = discriminant(_12);"],"switchInt(move _14) -> [0: bb13, 1: bb14, otherwise: bb12];"),
   (13,["_16 = move ((_12 as Continue).0: ast::Expr);"],"_10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];"),
   (14,["_15 = move ((_12 as Break).0: std::result::Result<!, parser::FrontendError>);"],
      "_0 = <Result<Expr, FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _15) -> [return: bb15, unwind unreachable];")]

def admit (bs : List Body) : Bool :=
  ((bodyFor pin54102 bs).any (fun b => ParserSequence13.checkBlocks b altCalls)) &&
  ((bodyFor pin54411 bs).any (fun b => ParserSequence13.checkBlocks b concatCalls))

structure Image (rows : List String) where
  admitted : admit Fix04.PublicPin.pinBodies = true
  altBody : Body
  concatBody : Body
  altSelected : bodyFor pin54102 Fix04.PublicPin.pinBodies = some altBody
  concatSelected : bodyFor pin54411 Fix04.PublicPin.pinBodies = some concatBody
  altBound : PublicPin.Bound altBody rows
  concatBound : PublicPin.Bound concatBody rows

def load (rows : List String) : Option (Image rows) := do
  if accepted : admit Fix04.PublicPin.pinBodies = true then
    match ha : bodyFor pin54102 Fix04.PublicPin.pinBodies, hc : bodyFor pin54411 Fix04.PublicPin.pinBodies with
    | some a, some c =>
      if ab : a.check rows = true then
        if cb : c.check rows = true then
          some ⟨accepted,a,c,ha,hc,Body.check_iff.mp ab,Body.check_iff.mp cb⟩
        else none
      else none
    | _,_ => none
  else none

abbrev Service := Nat → Nat → Except Failure Parsed

def repeatService (p : Policy) (input : String) : Service := fun fuel i => do
  let x ← atom p input fuel i
  let (out,next) ← RustParserRepeat.parseRepeat p input x.expr x.next
  pure ⟨out,next⟩

/-- Native accumulation appends the produced node immediately, before
the next loop-head cursor test. No successful call is skipped. -/
def runConcat {mir : String} (code : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State) (step : Service) :
    Nat → Nat → List Expr → Option (Except Failure Sequence)
  | 0,i,_ => some (.error (fuelRefusal s.input i))
  | fuel+1,i,acc => do
    let destination ← (ParserChoiceBridge13.read cursor s i).map code.code.val.concat.run
    match destination with
    | 16 => return .ok ⟨acc,i⟩
    | 9 =>
      match step fuel i with
      | .error err => return .error err
      | .ok x => runConcat code cursor s step fuel x.next (acc ++ [x.expr])
    | _ => none

def prepend (acc : List Expr) (out : Except Failure Sequence) : Except Failure Sequence :=
  out.map fun seq => ⟨acc ++ seq.expressions,seq.next⟩

theorem runConcat_exact {mir : String} (code : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (p : Policy) (fuel i : Nat) (acc : List Expr) :
    runConcat code cursor s (repeatService p s.input) fuel i acc =
      some (prepend acc (concatenating p s.input fuel i)) := by
  induction fuel generalizing i acc with
  | zero => simp [runConcat,concatenating,prepend,Except.map]
  | succ fuel ih =>
    rw [runConcat, ParserChoiceBridge13.concatenation code cursor s entries, concatenating]
    cases stop : RustParserRecursive.stopsConcat s.input i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind_some]
      cases firstRead : atom p s.input fuel i with
      | error e => simp [repeatService,firstRead,bind,Except.bind,prepend,Except.map]
      | ok first =>
        simp only [repeatService,firstRead,Bind.bind,Except.bind]
        cases adjusted : RustParserRepeat.parseRepeat p s.input first.expr first.next with
        | error err => simp [adjusted,prepend,Except.map]
        | ok pair =>
          obtain ⟨x,next⟩ := pair
          simp only [adjusted,Except.pure, Pure.pure]
          rw [ih]
          cases rest : concatenating p s.input fuel next <;>
            simp [prepend,Except.map,rest,List.append_assoc]
    · simp [prepend,Except.map]

def concatService (p : Policy) (input : String) : Service := fun fuel i => do
  let out ← concatenating p input fuel i
  pure ⟨RustParserRecursive.concatNode input i out.next out.expressions,out.next⟩

def runAlternatives {mir : String} (code : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State) (cat : Service) :
    Nat → Nat → List Expr → Option (Except Failure Sequence)
  | 0,i,_ => some (.error (fuelRefusal s.input i))
  | fuel+1,i,acc => do
    let destination ← (ParserChoiceBridge13.read cursor s i).map code.code.val.alt.run
    match destination with
    | 23 => return .ok ⟨acc,i⟩
    | 16 =>
      let bumped ← CursorRoute.bump cursor.program {s with pos := i}
      match cat fuel bumped.next with
      | .error err => return .error err
      | .ok x => runAlternatives code cursor s cat fuel x.next (acc ++ [x.expr])
    | _ => none

theorem runAlternatives_exact {mir : String} (code : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (p : Policy) (fuel i : Nat) (acc : List Expr) :
    runAlternatives code cursor s (concatService p s.input) fuel i acc =
      some (prepend acc (alternatives p s.input fuel i)) := by
  induction fuel generalizing i acc with
  | zero => simp [runAlternatives,alternatives,prepend,Except.map]
  | succ fuel ih =>
    rw [runAlternatives, ParserChoiceBridge13.alternative code cursor s entries, alternatives]
    by_cases bar : RustParserRecursive.nextChar s.input i = some '|'
    · rw [ite_eq_left bar, ite_eq_left bar]
      obtain ⟨e,seen,_⟩ := Option.map_eq_some_iff.mp bar
      simp only [Bind.bind,Option.bind_some]
      rw [CursorRoute.bump_exact cursor s entries width,seen]
      simp only [Option.bind_some]
      cases cat : concatenating p s.input fuel (i+1) with
      | error err => simp [concatService,cat,bind,Except.bind,prepend,Except.map]
      | ok first =>
        simp only [concatService,cat,Bind.bind,Except.bind,Pure.pure,Except.pure]
        rw [ih]
        cases later : alternatives p s.input fuel first.next <;>
          simp [prepend,Except.map,later,List.append_assoc]
    · rw [ite_eq_right bar, ite_eq_right bar]; simp [prepend,Except.map]

/-- An admitted loop and its control image share the same capture. The
bound-body receipt and the executable projection's equality are returned
together. Recursive call/return equivalence to native service effects
remains a separate obligation. -/
theorem Image.concat_exact {mir : String} (im : Image (Artifact.rows mir))
    (code : ParserControls13.Image (Artifact.rows mir)) (cursor : CursorRoute.Image mir)
    (s : CursorRoute.State) (entries : s.entries = RustParserStream.charIndices s.input)
    (p : Policy) (fuel i : Nat) (acc : List Expr) :
    PublicPin.Bound im.concatBody (Artifact.rows mir) ∧
    runConcat code cursor s (repeatService p s.input) fuel i acc =
      some (prepend acc (concatenating p s.input fuel i)) :=
  ⟨im.concatBound,runConcat_exact code cursor s entries p fuel i acc⟩

theorem Image.alt_exact {mir : String} (im : Image (Artifact.rows mir))
    (code : ParserControls13.Image (Artifact.rows mir)) (cursor : CursorRoute.Image mir)
    (s : CursorRoute.State) (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (p : Policy) (fuel i : Nat) (acc : List Expr) :
    PublicPin.Bound im.altBody (Artifact.rows mir) ∧
    runAlternatives code cursor s (concatService p s.input) fuel i acc =
      some (prepend acc (alternatives p s.input fuel i)) :=
  ⟨im.altBound,runAlternatives_exact code cursor s entries width p fuel i acc⟩

end RegexRel.SourceMatch.Trust.ParserLoop13
