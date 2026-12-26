module

public import RegexRel.SourceMatch.Trust.HintOwnership
public import RegexRel.SourceMatch.Trust.ParserIntegration13

/-! Extend the local admission test to the cursor constructor, bump,
owned default-hint transition and end-of-sequence drop switches. Existing
cursor and hint interpreters supply their semantic projections. The
cleanup decisions establish the selected drop destination for the given
flag, not an independent proof of every native ownership trace. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserBoundary13

open PublicPin (Body pin53651 pin53936 pin54020 pin54102 pin54411)
open CharsetGraph12 (bodyFor certify)
open MatchRelA4Unsupported (FrontendError)

structure Code where
  initial : Nat
  bump : RepeatGuard10.Switch
  hint : HintOwnership.Program
  altDrop : RepeatGuard10.Switch
  concatDrop : RepeatGuard10.Switch
  deriving DecidableEq

def canonical : Code :=
  ⟨0,⟨[(0,5)],3⟩,HintOwnership.pinned,⟨[(0,36)],39⟩,⟨[(0,32)],35⟩⟩

def readInit (b : Body) : Option Nat := do
  guard (b.blocks.length == 3 && EscapeValue13.wiring b pin53936 [0,1])
  let block ← b.blocks[2]?
  let [op] := block.statements | none
  guard (block.terminator == "return;")
  (← RepeatGuard10.enclosed op
    "_0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const "
    "_usize, config: copy _2 };").toNat?

def readSwitch (b ref : Body) (pc : Nat) (lead : String) (wiring : List Nat) :
    Option RepeatGuard10.Switch := do
  guard (b.blocks.length == ref.blocks.length && EscapeValue13.wiring b ref wiring)
  let block ← b.blocks[pc]?
  guard block.statements.isEmpty
  ParserControls13.readSwitch block.terminator lead

def read (bs : List Body) : Option Code := do
  let h ← bodyFor pin53651 bs
  guard (h.blocks.length == 6 && EscapeValue13.wiring h pin53651 [0,3,4,5])
  return ⟨← readInit (← bodyFor pin53936 bs),
    ← readSwitch (← bodyFor pin54020 bs) pin54020 2 "switchInt(move _3) -> [" [0,1,3,4,5],
    ← HintOwnership.read h.blocks,
    ← readSwitch (← bodyFor pin54102 bs) pin54102 35 "switchInt(copy _40) -> [" [32,33,34,36,37,38,39],
    ← readSwitch (← bodyFor pin54411 bs) pin54411 31 "switchInt(copy _35) -> [" [25,26,27,28,29,30,32,33,34,35]⟩

def templates : List Body := [pin53651,pin53936,pin54020,pin54102,pin54411]

def decodeBodies (bs : List Body) : Option {p : Code // p = canonical} := certify canonical (read bs)
def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  code : {p : Code // p = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some p => if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨p,h,hb⟩ else none

/-- Substitute the body-read constructor literal into the existing
    cursor interpreter; all other cursor operands remain checked. -/
def init {mir : String} (im : Image (Artifact.rows mir)) (cursor : CursorRoute.Image mir)
    (input : String) : Option CursorRoute.State :=
  CursorRoute.init {cursor.program with initial := im.code.val.initial} input

theorem init_exact {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (input : String) :
    init im cursor input = some (Parser.Cursor.init Parser.Cursor.canonical input) := by
  unfold init
  rw [im.code.property,cursor.expected]
  change CursorRoute.init CursorRoute.canonical input = _
  rw [← cursor.expected]
  exact CursorRoute.init_exact cursor input

/-- The option result selects the actual reached bump branch. -/
def bump {mir : String} (im : Image (Artifact.rows mir)) (cursor : CursorRoute.Image mir)
    (s : CursorRoute.State) : Option CursorRoute.Consumption :=
  CursorRoute.bump {cursor.program with bumpBranch :=
    (im.code.val.bump.cases.map fun (tag,pc) => (if tag = 0 then "0" else if tag = 1 then "1" else toString tag,pc)) ++
      [("otherwise",im.code.val.bump.default)]} s

theorem bump_exact {mir : String} (im : Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State) :
    bump im cursor s = CursorRoute.bump cursor.program s := by
  unfold bump
  rw [im.code.property,cursor.expected]
  rfl

def hint (im : Image rows) (e : FrontendError) : Option (FrontendError × List (Option String)) :=
  HintOwnership.apply im.code.val.hint e

theorem hint_exact (im : Image rows) (e : FrontendError) :
    hint im e = HintOwnership.apply HintOwnership.pinned e := by
  rw [hint,im.code.property]
  rfl

theorem hint_empty (im : Image rows) (e : FrontendError) (empty : e.hint = none) :
    hint im e = some ({e with hint := some HintOwnership.pinned.hint},[none]) := by
  rw [hint_exact,HintOwnership.replaced_empty_slot e empty]

theorem hint_explicit (im : Image rows) (e : FrontendError) (text : String)
    (given : e.hint = some text) : hint im e = some (e,[]) := by
  rw [hint_exact,HintOwnership.retained_explicit_hint e text given]

theorem hint_visible (im : Image rows) (e : FrontendError) :
    (hint im e).map Prod.fst = Parser.defaulted Parser.canonical e := by
  cases found : e.hint with
  | none =>
    rw [hint_empty im e found]
    simp [Parser.defaulted,found]
    rfl
  | some text =>
    rw [hint_explicit im e text found]
    simp [Parser.defaulted,found]
    rfl

def visible (im : Image rows) (f : ParserSites.Fault) : Option FrontendError :=
  (hint im (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError f))).map Prod.fst

theorem visible_exact (im : Image rows) (f : ParserSites.Fault) :
    visible im f = some (Parse.diagnostic f) := by
  rw [visible,hint_visible,Parser.default_error_exact]
  rfl

def diagnostic (im : Image rows) (f : ParserSites.Fault) : FrontendError :=
  (visible im f).get (by rw [visible_exact]; rfl)

theorem diagnostic_exact (im : Image rows) (f : ParserSites.Fault) :
    diagnostic im f = Parse.diagnostic f :=
  Option.get_of_eq_some _ (visible_exact im f)

def cleanup (im : Image rows) (alt live : Bool) : Nat :=
  (if alt then im.code.val.altDrop else im.code.val.concatDrop).target (if live then 1 else 0)

theorem cleanup_exact (im : Image rows) (alt live : Bool) :
    cleanup im alt live = if alt then (if live then 39 else 36) else (if live then 35 else 32) := by
  rw [cleanup,im.code.property]
  cases alt <;> cases live <;> rfl

end RegexRel.SourceMatch.Trust.ParserBoundary13
