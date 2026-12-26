module
public import RegexRel.SourceMatch.Trust.CharsetGraph12
public import RegexRel.RustParserRecursive

/-! The wider audit exposed loop/guard Boolean constants outside the
Stage 12 class and comparison readers. The shared decision interpreter
here executes the actual selected true/false assignments, option/char
tests and branch destination. Recursive calls remain parameters, and
native cursor/value provenance is not claimed. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserControls13

open PublicPin (Body Block pin54102 pin54411 pin56131)
open CharsetGraph12 (bodyFor certify)
open RustParserRecursive (nextChar concatNode)
open RustAstAdapter (Expr)
open RepeatGuard10 (Switch enclosed)

structure Choice where
  tags : List Nat
  onMiss : Bool
  onHit : Bool
  onAbsent : Bool
  zero : Nat
  nonzero : Nat
  deriving DecidableEq, Repr

def Choice.test (c : Choice) : Option Nat → Bool
  | none => c.onAbsent
  | some tag => if c.tags.contains tag then c.onHit else c.onMiss

def Choice.run (c : Choice) (ch : Option Nat) : Nat :=
  if c.test ch then c.nonzero else c.zero

def readBool (b : Block) (slot destination : String) : Option Bool := do
  let [line] := b.statements | none
  guard (b.terminator == destination)
  let lit ← enclosed line (slot ++ " = const ") ";"
  if lit == "false" then return false else if lit == "true" then return true else none

def readSwitch (term lead : String) : Option Switch := do
  let labels ← enclosed term lead "];"
  let [arms,fallback] := labels.splitOn ", otherwise: bb" | none
  let cases ← (arms.splitOn ", ").mapM fun arm => do
    let [t,bb] := arm.splitOn ": bb" | none
    return (← t.toNat?,← bb.toNat?)
  return ⟨cases,← fallback.toNat?⟩

structure Shape where
  peekBlock : Nat
  peekStatements : List String
  peekTerm : String
  discBlock : Nat
  discStatements : List String
  discTerm : String
  charBlock : Nat
  charStatements : List String
  charLead : String
  missBlock : Nat
  hitBlock : Nat
  missTarget : Nat
  hitTarget : Nat
  boolSlot : String
  boolGoto : String
  boolBlock : Nat
  boolLead : String
  absentViaMiss : Bool
  absentValue : Bool

def readChoice (s : Shape) (body : Body) : Option Choice := do
  let peek ← body.blocks[s.peekBlock]?
  let disc ← body.blocks[s.discBlock]?
  let char ← body.blocks[s.charBlock]?
  guard (peek.statements == s.peekStatements && peek.terminator == s.peekTerm &&
    disc.statements == s.discStatements && disc.terminator == s.discTerm &&
    char.statements == s.charStatements)
  let tags ← readSwitch char.terminator s.charLead
  guard (tags.default == s.missTarget && tags.cases.all (fun a => a.2 == s.hitTarget))
  let f ← readBool (← body.blocks[s.missBlock]?) s.boolSlot s.boolGoto
  let t ← readBool (← body.blocks[s.hitBlock]?) s.boolSlot s.boolGoto
  let branch ← body.blocks[s.boolBlock]?
  guard branch.statements.isEmpty
  let b ← readSwitch branch.terminator s.boolLead
  let [(0,zero)] := b.cases | none
  return ⟨tags.cases.map Prod.fst,f,t,if s.absentViaMiss then f else s.absentValue,zero,b.default⟩

def altShape : Shape :=
  ⟨10,["_14 = &(*_1);"],"_13 = Parser::<'_>::peek(move _14) -> [return: bb11, unwind unreachable];",
   11,["_15 = discriminant(_13);"],"switchInt(move _15) -> [1: bb13, 0: bb12, otherwise: bb5];",
   13,[],"switchInt(copy (((_13 as Some).0: (usize, char)).1: char)) -> [",
   12,14,12,14,"_12","goto -> bb15;",15,"switchInt(move _12) -> [",true,false⟩

def concatShape : Shape :=
  ⟨3,["_6 = &(*_1);"],"_5 = Parser::<'_>::peek(move _6) -> [return: bb4, unwind unreachable];",
   4,["_7 = discriminant(_5);"],"switchInt(move _7) -> [1: bb5, 0: bb16, otherwise: bb12];",
   5,["_8 = copy (((_5 as Some).0: (usize, char)).1: char);"],"switchInt(copy _8) -> [",
   6,7,6,7,"_9","goto -> bb8;",8,"switchInt(move _9) -> [",false,true⟩

def atomShape : Shape :=
  ⟨17,["_16 = &(*_1);"],"_15 = Parser::<'_>::peek(move _16) -> [return: bb18, unwind unreachable];",
   18,["_17 = discriminant(_15);"],"switchInt(move _17) -> [1: bb20, 0: bb19, otherwise: bb4];",
   20,[],"switchInt(copy (((_15 as Some).0: (usize, char)).1: char)) -> [",
   19,21,19,21,"_14","goto -> bb22;",22,"switchInt(move _14) -> [",true,false⟩

structure Code where
  alt : Choice
  concat : Choice
  prefixTest : Choice
  count : Switch
  insideEscape : Bool
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨[124],false,true,false,23,16⟩,⟨[41,124],false,true,true,9,16⟩,
   ⟨[63],false,true,false,30,23⟩,⟨[(0,24),(1,23)],22⟩,false⟩

def read (alt concat atom : Body) : Option Code := do
  let countLoad ← concat.blocks[20]?
  guard (countLoad.statements == ["_23 = &_4;"] && countLoad.terminator ==
    "_22 = Vec::<Expr>::len(move _23) -> [return: bb21, unwind unreachable];")
  let countSwitch ← concat.blocks[21]?
  guard countSwitch.statements.isEmpty
  let escape ← atom.blocks[14]?
  guard escape.statements.isEmpty
  let lit ← enclosed escape.terminator "_0 = Parser::<'_>::parse_escape(copy _1, const "
    ") -> [return: bb71, unwind unreachable];"
  let flag ← if lit == "false" then some false else if lit == "true" then some true else none
  return ⟨← readChoice altShape alt,← readChoice concatShape concat,← readChoice atomShape atom,
    ← readSwitch countSwitch.terminator "switchInt(copy _22) -> [",flag⟩

def decodeBodies (bodies : List Body) : Option {code : Code // code = canonical} := do
  let a ← bodyFor pin54102 bodies
  let c ← bodyFor pin54411 bodies
  let t ← bodyFor pin56131 bodies
  certify canonical (read a c t)

def admit (bodies : List Body) : Bool := (decodeBodies bodies).isSome

theorem alt_exact (tag : Option Nat) :
    canonical.alt.run tag = if tag = some 124 then 16 else 23 := by
  cases tag with
  | none => rfl
  | some n => by_cases h : n = 124 <;> simp [Choice.run,Choice.test,canonical,h]

theorem concat_exact (tag : Option Nat) :
    canonical.concat.run tag = if tag = none ∨ tag = some 41 ∨ tag = some 124 then 16 else 9 := by
  cases tag with
  | none => rfl
  | some n =>
    by_cases a : n = 41 <;> by_cases b : n = 124 <;>
      simp [Choice.run,Choice.test,canonical,a,b] at *

theorem group_exact (tag : Option Nat) :
    canonical.prefixTest.run tag = if tag = some 63 then 23 else 30 := by
  cases tag with
  | none => rfl
  | some n => by_cases h : n = 63 <;> simp [Choice.run,Choice.test,canonical,h]

theorem concat_count (n : Nat) :
    canonical.count.target n = if n = 0 then 24 else if n = 1 then 23 else 22 := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

def finishConcat (code : Code) (input : String) (start stop : Nat) (pieces : List Expr) : Option Expr :=
  match code.count.target pieces.length with
  | 24 => some (.empty (RustParserStream.sourceSpan input start start))
  | 23 => pieces.head?
  | 22 => some (.concat pieces (RustParserStream.sourceSpan input start stop))
  | _ => none

theorem concat_node (input : String) (start stop : Nat) (pieces : List Expr) :
    finishConcat canonical input start stop pieces = some (concatNode input start stop pieces) := by
  cases pieces with
  | nil => rfl
  | cons a as => cases as <;> rfl

theorem escape_caller (p : RegexSourceLanguage.Policy) (input : String) (cursor : Nat) :
    RustParserLeaves.parseEscape p canonical.insideEscape input cursor =
      RustParserLeaves.parseEscape p false input cursor := rfl

def templates : List Body := [pin54102,pin54411,pin56131]
def bound (rows : List String) (bodies : List Body) : Bool :=
  templates.all (fun t => (bodyFor t bodies).any (·.check rows))

structure Image (rows : List String) where
  code : {code : Code // code = canonical}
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

theorem Image.concat_exact (im : Image rows) (input : String) (start stop : Nat) (pieces : List Expr) :
    finishConcat im.code.val input start stop pieces = some (concatNode input start stop pieces) := by
  rw [im.code.property]; exact concat_node input start stop pieces

end RegexRel.SourceMatch.Trust.ParserControls13
