module

public import RegexRel.SourceMatch.Trust.ClassSetBridge13
public import RegexRel.SourceMatch.Trust.ParserChoiceBridge13

/-! A reached opening-parenthesis caller. The byte start comes from the
opening cursor tuple, the prefix guard reads the resulting cursor, and
the closing bump uses the cursor returned by the recursive alternative
service. The child kind survives the successful span replacement.
Formatting and the recursive service remain explicit contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.GroupCaller13

open PublicPin (Body pin56131)
open CharsetGraph12 (bodyFor certify)
open RustParserStream (Entry currentOffset sourceSpan)
open RustParserRecursive (Parsed nextChar)
open RustAstAdapter (Span)
open ParserSites (Result abortAt decline)

structure Code where
  child : RepeatGuard10.Switch
  closing : RepeatGuard10.Switch
  different : RepeatGuard10.Switch
  closer : Char
  prefixAdd : Nat
  closeAdd : Nat
  prefixOrder : SpanOperands13.Order
  eofOrder : SpanOperands13.Order
  wrongOrder : SpanOperands13.Order
  closeOrder : SpanOperands13.Order
  deriving DecidableEq, Repr

def canonical : Code :=
  ⟨⟨[(0,33),(1,34)],4⟩,⟨[(1,39),(0,40)],4⟩,⟨[(0,50)],41⟩,')',1,1,
    .forward,.forward,.forward,.forward⟩

def prefixSite : SpanOperands13.Site := ⟨pin56131,26,"25","copy _2","move _26","27"⟩
def eofSite : SpanOperands13.Site := ⟨pin56131,35,"35","copy _2","move _36","36"⟩
def wrongSite : SpanOperands13.Site := ⟨pin56131,47,"52","copy _37","move _53","48"⟩
def closeSite : SpanOperands13.Site := ⟨pin56131,51,"58","copy _2","move _59","52"⟩

def read (b : Body) : Option Code := do
  guard (EscapeValue13.wiring b pin56131 [17,18,19,20,21,22,23,24,27,28,29,30,31,33,34,36,37,40,41,42,43,44,45,46,48,49,52,53,70,71])
  let pr ← b.blocks[25]?
  let closing ← b.blocks[50]?
  let p ← b.blocks[32]?
  let c ← b.blocks[38]?
  let different ← b.blocks[39]?
  let [off,chr,neq] := different.statements | none
  guard (off == "_37 = copy (((_39 as Some).0: (usize, char)).0: usize);" &&
    chr == "_38 = copy (((_39 as Some).0: (usize, char)).1: char);" &&
    p.statements == ["_31 = discriminant(_29);"] &&
    c.statements == ["_40 = discriminant(_39);"])
  let closer ← EscapeValue13.charValue (← ParserBranch12.between neq "_41 = Ne(copy _38, const '" "');")
  let [readOffset,plus] := pr.statements | none
  guard (readOffset == "_18 = copy (_19.0: usize);")
  let pc ← (← ParserBranch12.between plus "_27 = AddWithOverflow(copy _18, const " "_usize);").toNat?
  let [kind,plus] := closing.statements | none
  guard (kind == "_57 = move (_28.0: ast::ExprKind);")
  let cc ← (← ParserBranch12.between plus "_60 = AddWithOverflow(copy _37, const " "_usize);").toNat?
  guard (pr.terminator == ("assert(!move (_27.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _18, const " ++ toString pc ++ "_usize) -> [success: bb26, unwind unreachable];") &&
    closing.terminator == ("assert(!move (_60.1: bool), \"attempt to compute `{} + {}`, which would overflow\", copy _37, const " ++ toString cc ++ "_usize) -> [success: bb51, unwind unreachable];"))
  let b26 ← b.blocks[26]?
  let b51 ← b.blocks[51]?
  let b47 ← b.blocks[47]?
  guard (b26.statements == ["_26 = move (_27.0: usize);"] &&
    b51.statements == ["_59 = move (_60.0: usize);"] &&
    b47.statements == ["_53 = move (_55.0: usize);"])
  return ⟨← ParserControls13.readSwitch p.terminator "switchInt(move _31) -> [",
    ← ParserControls13.readSwitch c.terminator "switchInt(move _40) -> [",
    ← ParserControls13.readSwitch different.terminator "switchInt(move _41) -> [",
    closer,pc,cc,← prefixSite.read b,← eofSite.read b,← wrongSite.read b,← closeSite.read b⟩

def decodeBodies (bs : List Body) : Option {c : Code // c = canonical} :=
  do certify canonical (read (← bodyFor pin56131 bs))

def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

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

def endRun {mir : String} (c : Code) (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (openByte start : Nat) (child : Parsed) : Option (Result Parsed) := do
  let closed ← CursorRoute.bump cursor.program {s with pos := child.next}
  let old := RustParserLeaves.Failure.mk .unmatchedGroup (sourceSpan s.input start child.next)
  match c.closing.target (if closed.item.isSome then 1 else 0), closed.item with
  | 40,none => return .error ⟨old,.invalid ⟨MatchCLI.place (c.eofOrder.run openByte s.input.utf8ByteSize),
      "unterminated group",.general⟩⟩
  | 39,some last =>
    match c.different.target (if last.character = c.closer then 0 else 1) with
    | 50 =>
      let stop ← CursorRoute.checked .add last.offset c.closeAdd
      return .ok ⟨child.expr.withSpan (c.closeOrder.run openByte stop),closed.next⟩
    | 41 =>
      let extent ← CursorRoute.atomExtent cursor.program last
      return .error ⟨old,.invalid ⟨MatchCLI.place (c.wrongOrder.run extent.start extent.stop),
        "expected ')', found " ++ MatchCLI.showChar last.character,.general⟩⟩
    | _ => none
  | _,_ => none

theorem Image.end_exact {mir : String} (im : Image (Artifact.rows mir)) (cursor : CursorRoute.Image mir)
    (s : CursorRoute.State) (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (start : Nat) (child : Parsed) :
    endRun im.code.val cursor s (currentOffset s.input start) start child =
      some (ParserSites.groupEnd s.input start child) := by
  rw [im.code.property]
  unfold endRun ParserSites.groupEnd nextChar
  rw [CursorRoute.bump_exact cursor s entries width]
  cases seen : RustParserStream.peek s.input child.next with
  | none =>
    have eof := (RustParserStream.bump_refuses_end s.input s.input.toList.length (Nat.le_refl _)).2
    simp [canonical,RepeatGuard10.Switch.target,List.lookup,SpanOperands13.Order.run,sourceSpan,eof]
  | some last =>
    have step := RustParserStream.bump_success s.input child.next last seen
    have fit := Parser.trailing_stop_fits s.input child.next last width seen
    by_cases close : last.character = ')'
    · have one : last.character.utf8Size = 1 := by rw [close]; rfl
      rw [one] at fit step
      change last.offset + 1 < 18446744073709551616 at fit
      simp [canonical,RepeatGuard10.Switch.target,List.lookup,SpanOperands13.Order.run,sourceSpan,
        CursorRoute.checked,fit,close,step.2.2.2.1]
    · simp [canonical,RepeatGuard10.Switch.target,List.lookup,close,
        CursorRoute.atom_extent_exact cursor s.input child.next last width seen,
        SpanOperands13.Order.run,sourceSpan]

def run {mir : String} (im : Image (Artifact.rows mir)) (controls : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State) (alt : Nat → Result Parsed)
    (start : Nat) : Option (Result Parsed) := do
  let opening ← CursorRoute.bump cursor.program {s with pos := start}
  let entry ← opening.item
  guard (entry.character == '(')
  let dest ← (ParserChoiceBridge13.read cursor s opening.next).map controls.code.val.prefixTest.run
  let code := im.code.val
  match dest with
  | 23 =>
    let marked ← CursorRoute.peek cursor.program {s with pos := opening.next}
    let q ← marked
    let stop ← CursorRoute.checked .add q.offset code.prefixAdd
    return .error (decline .groupPrefix (code.prefixOrder.run entry.offset stop)
      "lookaround, inline flags, and non-capturing group prefixes are not supported" .group)
  | 30 =>
    match alt opening.next with
    | .error fault => if code.child.target 1 = 34 then some (.error fault) else none
    | .ok child => if code.child.target 0 = 33 then endRun code cursor s entry.offset start child else none
  | _ => none

theorem Image.exact {mir : String} (im : Image (Artifact.rows mir)) (controls : ParserControls13.Image (Artifact.rows mir))
    (cursor : CursorRoute.Image mir) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (alt : Nat → Result Parsed)
    (start : Nat) (e : Entry)
    (seen : RustParserStream.peek s.input start = some e) (opens : e.character = '(') :
    run im controls cursor s alt start = some (ParserSites.groupAt s.input alt start) := by
  have startByte := (RustParserStream.bump_success s.input start e seen).2.2.1
  unfold run
  rw [CursorRoute.bump_exact cursor s entries width,seen]
  simp only [Bind.bind,Option.bind_some,opens,beq_self_eq_true,guard,Pure.pure,ite_true]
  rw [ParserChoiceBridge13.group_prefix controls cursor s entries]
  rw [startByte]
  unfold ParserSites.groupAt
  by_cases marked : nextChar s.input (start+1) = some '?'
  · rw [ite_eq_left marked,ite_eq_left marked]
    unfold nextChar at marked
    rw [CursorRoute.peek_exact cursor s entries]
    cases found : RustParserStream.peek s.input (start+1) with
    | none => simp [found] at marked
    | some q =>
      have qmark : q.character = '?' := by simpa [found] using marked
      have fit := Parser.trailing_stop_fits s.input (start+1) q width found
      have step := RustParserStream.bump_success s.input (start+1) q found
      have one : q.character.utf8Size = 1 := by rw [qmark]; rfl
      rw [one] at fit step
      change q.offset + 1 < 18446744073709551616 at fit
      rw [im.code.property]
      simp [canonical,CursorRoute.checked,fit,SpanOperands13.Order.run,sourceSpan,step.2.2.2.1]
  · rw [ite_eq_right marked,ite_eq_right marked]
    cases h : alt (start+1) with
    | error fault =>
      rw [im.code.property]
      rfl
    | ok child =>
      have correct : im.code.val.child.target 0 = 33 := by rw [im.code.property]; rfl
      change (if im.code.val.child.target 0 = 33 then endRun im.code.val cursor s (currentOffset s.input start) start child
        else none) = some (ParserSites.groupEnd s.input start child)
      rw [ite_eq_left correct,im.end_exact cursor s entries width]

end RegexRel.SourceMatch.Trust.GroupCaller13
