module

public import RegexRel.SourceMatch.Trust.ParserBranch12
public import RegexRel.SourceMatch.Trust.RepeatCode11
public import RegexRel.MatchRelB2MirAnchorWalk

/-!
A normal-return projection of validate_anchors and reject_nested_anchor.
The decoder reads the actual discriminant switches and both outer position
comparisons. Every other block is checked against its field/call/return
schema. In particular the enumerator produces (index, part) from the same
Concat vector as the length operand, the nested call receives that part, and
Continue resumes the iterator while Break retains the returned diagnostic.
The nested walk follows the indicated Concat/Alt vectors and Repeat body.

The execution below uses the already existing contracts for Rust references,
ExprKind/Option/ControlFlow discriminants, vectors, ordered iterators, Box
projection, checked arithmetic, diagnostics, and Try/FromResidual. It is a
partial abstract interpreter of the admitted regions, not a raw-memory
machine semantics. Unrecognized continuations yield an absent result rather
than success. E9 still includes any unproved provenance of those runtime
representations/calls (and their full MIR/command composition).
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.AnchorBridge12

open PublicPin (Body Block Bound)
open RepeatGuard10 (Switch readSwitch)
open RepeatCode11 (matchesBlocks)
open RustAstAdapter (Expr Span)
open RustParserAnchors (AnchorError)
open ParserBranch12 (Threshold Branch)

def starts : List Nat := [58181,58374]

/-- Decoded destinations (including error propagation), the index
comparison and threshold, and the overflow-checked end increment. -/
structure Program where
  root : Switch
  next : Switch
  part : Switch
  first : Threshold
  last : Branch
  increment : Nat
  pass : Switch
  nested : Switch
  child : Switch
  resume : Switch
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨[(3,3),(6,2),(7,2)],1⟩,
   ⟨[(0,12),(1,11)],10⟩,
   ⟨[(6,15),(7,14)],13⟩,
   ⟨⟨.eq,16,8⟩,0⟩, ⟨.eq,19,8⟩, 1,
   ⟨[(0,8),(1,24)],10⟩,
   ⟨[(3,4),(4,3),(5,2),(6,5),(7,5)],1⟩,
   ⟨[(0,13),(1,12)],11⟩,
   ⟨[(0,9),(1,16)],11⟩⟩

/-- Require the statements supplying the discriminant as well as decoding
the actual switch terminator. -/
def switchAt (b : Body) (pc reg : Nat) (statements : List String) : Option Switch := do
  let bb ← b.blocks[pc]?
  guard (bb.statements == statements)
  readSwitch bb.terminator reg

/-- The remaining blocks: these schemas explicitly name the copied fields,
callee arguments, return destinations, and diagnostic strings. -/
def outerSchema : List (Nat × Block) := [
  (1, ⟨[], r###"_0 = reject_nested_anchor(copy _1) -> [return: bb25, unwind unreachable];"###⟩),
  (2, ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb25;"###⟩),
  (3, ⟨[r###"_4 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"_8 = <Vec<Expr> as Deref>::deref(copy _4) -> [return: bb4, unwind unreachable];"###⟩),
  (4, ⟨[], r###"_7 = core::slice::<impl [Expr]>::iter(copy _8) -> [return: bb5, unwind unreachable];"###⟩),
  (5, ⟨[], r###"_6 = <std::slice::Iter<'_, Expr> as Iterator>::enumerate(move _7) -> [return: bb6, unwind unreachable];"###⟩),
  (6, ⟨[], r###"_5 = <Enumerate<std::slice::Iter<'_, Expr>> as IntoIterator>::into_iter(move _6) -> [return: bb7, unwind unreachable];"###⟩),
  (7, ⟨[r###"_9 = move _5;"###], r###"goto -> bb8;"###⟩),
  (8, ⟨[r###"_11 = &mut _9;"###], r###"_10 = <Enumerate<std::slice::Iter<'_, Expr>> as Iterator>::next(copy _11) -> [return: bb9, unwind unreachable];"###⟩),
  (10, ⟨[], r###"unreachable;"###⟩),
  (12, ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb25;"###⟩),
  (13, ⟨[], r###"_27 = reject_nested_anchor(copy _14) -> [return: bb22, unwind unreachable];"###⟩),
  (16, ⟨[r###"_23 = copy ((*_14).1: ast::Span);"###], r###"_22 = FrontendError::unsupported::<&str>(const "'^' is only supported at the beginning of the whole regex", move _23) -> [return: bb20, unwind unreachable];"###⟩),
  (19, ⟨[r###"_25 = copy ((*_14).1: ast::Span);"###], r###"_24 = FrontendError::unsupported::<&str>(const "'$' is only supported at the end of the whole regex", move _25) -> [return: bb21, unwind unreachable];"###⟩),
  (20, ⟨[r###"_0 = Result::<(), FrontendError>::Err(move _22);"###], r###"goto -> bb25;"###⟩),
  (21, ⟨[r###"_0 = Result::<(), FrontendError>::Err(move _24);"###], r###"goto -> bb25;"###⟩),
  (22, ⟨[], r###"_26 = <Result<(), FrontendError> as Try>::branch(move _27) -> [return: bb23, unwind unreachable];"###⟩),
  (24, ⟨[r###"_29 = move ((_26 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _29) -> [return: bb25, unwind unreachable];"###⟩),
  (25, ⟨[], r###"return;"###⟩)
]

/-- The remaining blocks: these schemas explicitly name the copied fields,
callee arguments, return destinations, and diagnostic strings. -/
def nestedSchema : List (Nat × Block) := [
  (1, ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb17;"###⟩),
  (2, ⟨[r###"_18 = &(((*_2) as Repeat).0: std::boxed::Box<ast::Expr>);"###, r###"_20 = no_retag copy (*_18);"###, r###"_21 = copy (_20.0: std::ptr::Unique<ast::Expr>) as *const ast::Expr (BoxDerefTransmute);"###, r###"_22 = copy _21 as *const () (PtrToPtr);"###, r###"_23 = copy _22 as usize (Transmute);"###, r###"_24 = Sub(const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, const 1_usize);"###, r###"_25 = BitAnd(copy _23, copy _24);"###, r###"_26 = Eq(copy _25, const 0_usize);"###], r###"assert(copy _26, "misaligned pointer dereference: address must be a multiple of {} but is {}", const <ast::Expr as std::mem::SizedTypeProperties>::ALIGN, copy _23) -> [success: bb18, unwind unreachable];"###⟩),
  (3, ⟨[r###"_6 = &(((*_2) as Alt).0: std::vec::Vec<ast::Expr>);"###], r###"goto -> bb7;"###⟩),
  (4, ⟨[r###"_6 = &(((*_2) as Concat).0: std::vec::Vec<ast::Expr>);"###], r###"goto -> bb7;"###⟩),
  (5, ⟨[r###"_5 = copy ((*_1).1: ast::Span);"###], r###"_4 = FrontendError::unsupported::<&str>(const "anchors are only supported at the outer full-expression boundary", move _5) -> [return: bb6, unwind unreachable];"###⟩),
  (6, ⟨[r###"_0 = Result::<(), FrontendError>::Err(move _4);"###], r###"goto -> bb17;"###⟩),
  (7, ⟨[r###"_8 = copy _6;"###], r###"_7 = <&Vec<Expr> as IntoIterator>::into_iter(move _8) -> [return: bb8, unwind unreachable];"###⟩),
  (8, ⟨[r###"_9 = move _7;"###], r###"goto -> bb9;"###⟩),
  (9, ⟨[r###"_11 = &mut _9;"###], r###"_10 = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _11) -> [return: bb10, unwind unreachable];"###⟩),
  (11, ⟨[], r###"unreachable;"###⟩),
  (12, ⟨[r###"_13 = copy ((_10 as Some).0: &ast::Expr);"###], r###"_15 = reject_nested_anchor(copy _13) -> [return: bb14, unwind unreachable];"###⟩),
  (13, ⟨[r###"_0 = Result::<(), FrontendError>::Ok(const ());"###], r###"goto -> bb17;"###⟩),
  (14, ⟨[], r###"_14 = <Result<(), FrontendError> as Try>::branch(move _15) -> [return: bb15, unwind unreachable];"###⟩),
  (16, ⟨[r###"_17 = move ((_14 as Break).0: std::result::Result<!, parser::FrontendError>);"###], r###"_0 = <Result<(), FrontendError> as FromResidual<Result<!, FrontendError>>>::from_residual(copy _17) -> [return: bb17, unwind unreachable];"###⟩),
  (17, ⟨[], r###"return;"###⟩),
  (18, ⟨[r###"_27 = copy _21 as *const () (PtrToPtr);"###, r###"_28 = copy _27 as usize (Transmute);"###, r###"_29 = Eq(copy _28, const 0_usize);"###, r###"_30 = BitAnd(copy _29, const true);"###, r###"_31 = Not(copy _30);"###], r###"assert(copy _31, "null reference produced") -> [success: bb19, unwind unreachable];"###⟩),
  (19, ⟨[r###"_19 = &(*_21);"###], r###"_0 = reject_nested_anchor(move _19) -> [return: bb17, unwind unreachable];"###⟩)
]

def select (bodies : List Body) (start : Nat) : Option Body := do
  let [b] := bodies.filter (·.first == start) | none
  guard (b.occurrences == 1)
  return b

def decodeBodies (bodies : List Body) : Option Program := do
  let outer ← select bodies 58181
  let inner ← select bodies 58374
  guard (outer.signature == "fn validate_anchors(_1: &Expr) -> Result<(), FrontendError> {" &&
    inner.signature == "fn reject_nested_anchor(_1: &Expr) -> Result<(), FrontendError> {")
  guard (outer.blocks.length == 26 && inner.blocks.length == 20 &&
    matchesBlocks outer outerSchema && matchesBlocks inner nestedSchema)
  let root ← switchAt outer 0 3 ["_2 = &((*_1).0: ast::ExprKind);", "_3 = discriminant((*_2));"]
  let next ← switchAt outer 9 12 ["_12 = discriminant(_10);"]
  let part ← switchAt outer 11 16 [
    "_13 = copy (((_10 as Some).0: (usize, &ast::Expr)).0: usize);",
    "_14 = copy (((_10 as Some).0: (usize, &ast::Expr)).1: &ast::Expr);",
    "_15 = &((*_14).0: ast::ExprKind);", "_16 = discriminant((*_15));"]
  let first ← ParserBranch12.readRight outer 15 "_17" "copy _13" ParserBranch12.natConst
  let (last,left,right) ← ParserBranch12.atBranch outer 18 "_18"
  guard (left == "move _19" && right == "move _21")
  let inc ← ParserBranch12.readEndStep outer
  let pass ← switchAt outer 23 28 ["_28 = discriminant(_26);"]
  let nested ← switchAt inner 0 3 ["_2 = &((*_1).0: ast::ExprKind);", "_3 = discriminant((*_2));"]
  let child ← switchAt inner 10 12 ["_12 = discriminant(_10);"]
  let resume ← switchAt inner 15 16 ["_16 = discriminant(_14);"]
  return ⟨root,next,part,first,last,inc,pass,nested,child,resume⟩

def admit (bodies : List Body) : Bool :=
  match decodeBodies bodies with
  | none => false
  | some code => decide (code = canonical)

structure Image (rows : List String) where
  code : Program
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  canonical : code = AnchorBridge12.canonical
  bound : GuardMir.check rows starts = true

def load (rows : List String) : Option (Image rows) := do
  if h : GuardMir.check rows starts = true then
    match eq : decodeBodies Fix04.PublicPin.pinBodies with
    | none => none
    | some p =>
      if hc : p = canonical then some ⟨p,eq,hc,h⟩ else none
  else none

theorem Image.selected (im : Image rows) (mem : first ∈ starts) :
    ∃ b, Fix04.PublicPin.pinBodies.find? (·.first == first) = some b ∧ Bound b rows :=
  GuardMir.selected im.bound mem

theorem Image.admitted (im : Image rows) : admit Fix04.PublicPin.pinBodies = true := by
  simp [admit, im.decoded, im.canonical]

/-- The logical tags follow the Rust ExprKind constructor order. Mapping
native storage/discriminants to these adapter values uses the representation
contract; the switch reader does not assume a specific raw byte layout. -/
def kindTag : Expr → Nat
  | .empty _ => 0
  | .literal _ _ => 1
  | .charSet _ _ => 2
  | .concat _ _ => 3
  | .alt _ _ => 4
  | .repeat _ _ _ _ => 5
  | .anchorStart _ => 6
  | .anchorEnd _ => 7

/-- Absence of the outer option means a non-interpreted control transfer.
Some none means a successful return; some (some err) means the precise
span-bearing diagnostic, not a Boolean refusal. -/
abbrev Run := Option (Option AnchorError)

def returned (target expected : Nat) (outcome : Option AnchorError) : Run :=
  if target = expected then some outcome else none

/- Model the nested iterator with left-to-right recursive calls. A
successful child traverses the Continue edge; a failing child traverses
the Break edge and stops at its original span. -/
mutual
  def visit (p : Program) : Expr → Run
    | .anchorStart s => returned (p.nested.target 6) 5 (some ⟨.nested,s⟩)
    | .anchorEnd s => returned (p.nested.target 7) 5 (some ⟨.nested,s⟩)
    | .concat xs _ => if p.nested.target 3 = 4 then children p xs else none
    | .alt xs _ => if p.nested.target 4 = 3 then children p xs else none
    | .repeat body _ _ _ => if p.nested.target 5 = 2 then visit p body else none
    | e => returned (p.nested.target (kindTag e)) 1 none
  def children (p : Program) : List Expr → Run
    | [] => returned (p.child.target 0) 13 none
    | e :: rest =>
      if p.child.target 1 = 12 then do
        let result ← visit p e
        match result with
        | none => if p.resume.target 0 = 9 then children p rest else none
        | some err => returned (p.resume.target 1) 16 (some err)
      else none
end

def relay (p : Program) (e : Expr) : Run := do
  let result ← visit p e
  match result with
  | none => returned (p.pass.target 0) 8 none
  | some err => returned (p.pass.target 1) 24 (some err)

def part (p : Program) (length : Nat) (item : Expr × Nat) : Run :=
  match item.1 with
  | .anchorStart s =>
    if p.part.target 6 = 15 then
      match p.first.branch.run item.2 p.first.value with
      | 8 => some none
      | 16 => some (some ⟨.start,s⟩)
      | _ => none
    else none
  | .anchorEnd s =>
    if p.part.target 7 = 14 then
      match p.last.run (item.2 + p.increment) length with
      | 8 => some none
      | 19 => some (some ⟨.finish,s⟩)
      | _ => none
    else none
  | e =>
    if p.part.target (kindTag e) = 13 then relay p e else none

/-- Elements are the normal outputs of the single enumerator, carrying the
index and part from the same vector. Keep that vector's length on each
step; only a successful part reaches the next iterator call. -/
def parts (p : Program) (length : Nat) : List (Expr × Nat) → Run
  | [] => returned (p.next.target 0) 12 none
  | item :: rest =>
    if p.next.target 1 = 11 then do
      let result ← part p length item
      match result with
      | none => parts p length rest
      | some err => some (some err)
    else none

def validate (p : Program) : Expr → Run
  | .anchorStart _ => returned (p.root.target 6) 2 none
  | .anchorEnd _ => returned (p.root.target 7) 2 none
  | .concat xs _ => if p.root.target 3 = 3 then parts p xs.length xs.zipIdx else none
  | e => if p.root.target (kindTag e) = 1 then visit p e else none

theorem visit_canonical (e : Expr) :
    visit canonical e = some (MatchRelB2MirAnchorWalk.visit e) := by
  induction e using Expr.rec (motive_2 := fun xs =>
    children canonical xs = some (MatchRelB2MirAnchorWalk.visitChildren xs)) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => rfl
  | concat xs s ih | alt xs s ih => exact ih
  | «repeat» body lo hi s ih => exact ih
  | nil => rfl
  | cons e es first tail =>
    rw [children, MatchRelB2MirAnchorWalk.visitChildren, first]
    cases MatchRelB2MirAnchorWalk.visit e with
    | none => exact tail
    | some _ => rfl

theorem nested_exact (im : Image rows) (e : Expr) :
    visit im.code e = some (RustParserAnchors.nested e) := by
  rw [im.canonical, visit_canonical, MatchRelB2MirAnchorWalk.recursive_exact]

theorem relay_canonical (e : Expr) :
    relay canonical e = some (RustParserAnchors.nested e) := by
  rw [relay, visit_canonical, MatchRelB2MirAnchorWalk.recursive_exact]
  cases RustParserAnchors.nested e <;> rfl

theorem part_canonical (length : Nat) (item : Expr × Nat) :
    part canonical length item = some (RustParserAnchors.checkPart length item) := by
  obtain ⟨e,i⟩ := item
  cases e with
  | anchorStart s =>
    by_cases h : i = 0 <;>
      simp [part, canonical,
        Branch.run, ParserBranch12.Compare.run, RustParserAnchors.checkPart, h] <;> rfl
  | anchorEnd s =>
    by_cases h : i+1 = length <;>
      simp [part, canonical,
        Branch.run, ParserBranch12.Compare.run, RustParserAnchors.checkPart, h] <;> rfl
  | _ => exact relay_canonical _

theorem part_exact (im : Image rows) (length : Nat) (item : Expr × Nat) :
    part im.code length item = some (RustParserAnchors.checkPart length item) := by
  rw [im.canonical, part_canonical]

theorem parts_canonical (length : Nat) (xs : List (Expr × Nat)) :
    parts canonical length xs = some (xs.findSome? (RustParserAnchors.checkPart length)) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [parts, List.findSome?_cons, part_canonical]
    cases RustParserAnchors.checkPart length e with
    | none => exact ih
    | some err => rfl

theorem validation_canonical (expr : Expr) :
    validate canonical expr = some (RustParserAnchors.validateAnchors expr) := by
  cases expr with
  | anchorStart _ | anchorEnd _ => rfl
  | concat xs s => exact parts_canonical xs.length xs.zipIdx
  | _ => exact (visit_canonical _).trans (congrArg some (MatchRelB2MirAnchorWalk.recursive_exact _))

theorem validate_exact (im : Image rows) (expr : Expr) :
    validate im.code expr = some (RustParserAnchors.validateAnchors expr) := by
  rw [im.canonical, validation_canonical]

theorem admitted_exact (im : Image rows) (expr : Expr) :
    validate im.code expr = some none ↔ RustParserAnchors.Admitted expr := by
  rw [validate_exact, Option.some.injEq, RustParserAnchors.validate_exact]

end RegexRel.SourceMatch.Trust.AnchorBridge12
