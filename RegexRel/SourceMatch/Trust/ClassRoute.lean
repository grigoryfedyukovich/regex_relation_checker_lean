module

public import RegexRel.SourceMatch.Trust.CursorRoute

/-! Interpret the class scanner's cursor calls on the character index owned
by the recursive parser. The checked call projection includes the constant
distance in the range probe, both class-atom calls, delimiter and token
consumption, and the escape callee's cursor update. Class meaning and set
construction use the existing checked payload and interval operations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassRoute

open PublicPin (Body pin57282 pin57855 pin56705 pin57145)
open ParserSites (Result Layer abortAt)
open RustParserRecursive (Parsed)
open RustParserStream (Entry)
open RustParserClass (ClassWalk)
open RustAstAdapter (Span)
open RegexSourceLanguage (Policy ClassToken ClassItem)
open MatchRelB2MirEndpoint (Address)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)

structure Program where
  negPeek : Nat
  negBump : Nat
  headPeek : Nat
  closeBump : Nat
  firstAtom : Nat
  rangePeek : Nat
  rangeDistance : Nat
  rangeAhead : Nat
  dashBump : Nat
  dashExpect : Nat
  secondAtom : Nat
  tokenBump : Nat
  escapeBump : Nat
  slashBack : Nat
  slashBackReturn : Nat
  slashFallback : Nat
  slashFallbackReturn : Nat
  slashProjection : CursorRoute.Projection
  trailingLengthReturn : Nat
  trailingSpanReturn : Nat
  trailingSyntaxReturn : Nat
  trailingText : String
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨1, 7, 15, 20, 28, 33, 1, 39, 45, 46, 47, 1, 9, 1, 2, 0, 5, .offset,
    6, 7, 8, "trailing backslash"⟩

def bodies : List Body := [pin57282, pin57855, pin56705, pin57145]

def callConstant (lines : List String) (leading : String) : Option (Nat × Nat) := do
  let operands ← CursorRoute.operand lines ("        " ++ leading) ", unwind unreachable];"
  let [value, label] := operands.splitOn "_usize) -> [return: bb" | none
  return (← value.toNat?, ← label.toNat?)

def candidateRows (rows : List String) : Option Program := do
  let code := fun (body : Body) => Artifact.rows (body.codeAt rows)
  let cls := code pin57282
  let atom := code pin57855
  let esc := code pin56705
  let callback := code pin57145
  let (distance, ahead) ← callConstant cls "_46 = Parser::<'_>::peek_n(move _47, const "
  let (back, backEdge) ← callConstant esc "_8 = core::num::<impl usize>::saturating_sub(move _9, const "
  let (fallback, fallbackEdge) ← callConstant esc "_3 = std::option::Option::<usize>::unwrap_or(move _4, const "
  let field ← CursorRoute.operand callback "        _3 = &((*_2)." ");"
  let output ← CursorRoute.operand callback "        _0 = " ";"
  let projection : CursorRoute.Projection ←
    match field, output with
    | "0: usize", "copy (*_3)" => some .offset
    | "1: char", "copy (*_3) as usize (IntToInt)" => some .scalar
    | _, _ => none
  let text ← CursorRoute.operand esc "        _10 = FrontendError::syntax::<&str>(const \""
    ", unwind unreachable];"
  let [message, syntaxEdge] := text.splitOn "\", move _11) -> [return: bb" | none
  let edge := ClassEscape.continuation
  return ⟨← edge cls "_5 = Parser::<'_>::peek(move _6)",
    ← edge cls "_8 = Parser::<'_>::bump(copy _1)",
    ← edge cls "_16 = Parser::<'_>::peek(move _17)",
    ← edge cls "_21 = Parser::<'_>::bump(copy _1)",
    ← edge cls "_36 = Parser::<'_>::parse_class_atom(copy _1, copy _2, move _37)",
    ← edge cls "_42 = Parser::<'_>::peek(move _43)", distance, ahead,
    ← edge cls "_51 = Parser::<'_>::bump(copy _1)",
    ← edge cls "_50 = std::option::Option::<(usize, char)>::expect(move _51, move _52)",
    ← edge cls "_55 = Parser::<'_>::parse_class_atom(copy _1, copy _2, const true)",
    ← edge atom "_8 = Parser::<'_>::bump(copy _1)",
    ← edge esc "_15 = Parser::<'_>::bump(copy _1)",
    back, backEdge, fallback, fallbackEdge, projection,
    ← edge esc "_12 = core::str::<impl str>::len(copy _60)",
    ← edge esc "_11 = Span::new(copy _3, move _12)", ← syntaxEdge.toNat?, message⟩

def candidate (mir : String) : Option Program := candidateRows (Artifact.rows mir)

structure Image (mir : String) where
  cursor : CursorRoute.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  bound : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows mir)

def attach {mir : String} (base : CursorRoute.Image mir) : Option (Image mir) := do
  let rows := Artifact.rows mir
  let p ← match h : candidateRows rows with
    | none => none
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
  if expected : p.val = canonical then
    if checked : bodies.all (·.check rows) = true then
      return ⟨base, p.val, p.property, expected, fun body member =>
        PublicPin.Body.check_iff.mp (List.all_eq_true.mp checked body member)⟩
    else none
  else none

def decode (mir : String) : Option (Image mir) := (CursorRoute.decode mir).bind attach

def peek (cursor : CursorRoute.Program) (s : CursorRoute.State) (i : Nat) : Option Entry :=
  (CursorRoute.peek cursor {s with pos := i}).bind id

def ahead (cursor : CursorRoute.Program) (s : CursorRoute.State) (i distance : Nat) :
    Option Entry :=
  (CursorRoute.peekN cursor {s with pos := i} distance).bind id

def take (cursor : CursorRoute.Program) (s : CursorRoute.State) (i : Nat) :
    Option (Entry × Nat) := do
  let b ← CursorRoute.bump cursor {s with pos := i}
  let e ← b.item
  return (e, b.next)

def slashOffset (p : Program) (cursor : CursorRoute.Program) (s : CursorRoute.State)
    (afterSlash : Nat) : Option Nat := do
  guard (p.slashBackReturn = 2 ∧ p.slashFallbackReturn = 5)
  let item ← CursorRoute.peek cursor {s with pos := afterSlash - p.slashBack}
  let project := match p.slashProjection with
    | .offset => Entry.offset
    | .scalar => fun e : Entry => e.character.toNat
  return (item.map project).getD p.slashFallback

def rangeLook (p : Program) (cursor : CursorRoute.Program) (r : ClassLoop.Range)
    (s : CursorRoute.State) (i : Nat) : Bool :=
  let mark := match peek cursor s i with
    | none => r.peek.zero
    | some e => if r.peek.one = 35 then r.mark.edge e.character else 30
  let next := if mark = 36 then r.dash.one else r.dash.zero
  if p.rangePeek = 33 ∧ next = 38 ∧ p.rangeAhead = 39 then
    let stop := match ahead cursor s i p.rangeDistance with
      | none => r.ahead.zero
      | some e => if r.ahead.one = 41 then r.endChar.edge e.character else 30
    (if stop = 40 then r.extend.zero else r.extend.one) == 44
  else false

def token (p : Program) (cursor : CursorRoute.Program) (a : ClassLoop.Atom)
    (s : CursorRoute.State) (seen : Bool) (i : Nat) : Option (ClassToken × Nat) := do
  guard (p.tokenBump = 1 ∧ a.bump.zero = 5)
  let (e, next) ← take cursor s i
  match ClassLoop.atomEdge a seen e.character with
  | 11 => return (.raw ']', next)
  | 14 =>
    guard (p.escapeBump = 9)
    let (escaped, stop) ← take cursor s next
    return (.escaped escaped.character, stop)
  | 15 => return (.raw e.character, next)
  | _ => none

def item (p : Program) (cursor : CursorRoute.Program) (cfg : ClassLoop.Control)
    (s : CursorRoute.State) (seen : Bool) (i : Nat) : Option (ClassItem × Nat) := do
  guard (p.firstAtom = 28)
  let (first, j) ← token p cursor cfg.atom s seen i
  if rangeLook p cursor cfg.range s j then
    guard (p.dashBump = 45 ∧ p.dashExpect = 46 ∧ p.secondAtom = 47)
    let (_, afterDash) ← take cursor s j
    let (last, k) ← token p cursor cfg.atom s true afterDash
    return (.range first last, k)
  else return (.unit first, j)

def negate (p : Program) (cursor : CursorRoute.Program) (cfg : ClassLoop.Control)
    (s : CursorRoute.State) (i : Nat) : Option (Bool × Nat) := do
  guard (p.negPeek = 1)
  let start := i + 1
  let dest := match peek cursor s start with
    | none => cfg.negPeek.zero
    | some e => if cfg.negPeek.one = 3 then cfg.negChar.edge e.character else 30
  if (if dest = 4 then cfg.negBranch.one else cfg.negBranch.zero) == 6 then
    guard (p.negBump = 7)
    let (_, next) ← take cursor s start
    return (true, next)
  else return (false, start)

structure Ready where
  state : CursorRoute.State
  entries : state.entries = RustParserStream.charIndices state.input
  width : state.input.utf8ByteSize < 2^64

variable {mir : String}

theorem peek_exact (im : Image mir) (s : Ready) (i : Nat) :
    peek im.cursor.program s.state i = RustParserStream.peek s.state.input i := by
  rw [peek, CursorRoute.peek_exact im.cursor s.state s.entries]
  rfl

theorem ahead_exact (im : Image mir) (s : Ready) (i d : Nat) :
    ahead im.cursor.program s.state i d = RustParserStream.peekN s.state.input i d := by
  rw [ahead, CursorRoute.ahead_exact im.cursor s.state s.entries]
  by_cases fit : i + d < 2^64
  · rw [ite_eq_left fit]
    rfl
  · rw [ite_eq_right fit]
    change none = RustParserStream.peek s.state.input (i + d)
    symm
    apply (RustParserStream.end_of_input _ _).mpr
    exact (MatchRelB2MirSafety.scalar_count_input _).trans
      (Nat.le_trans s.width.le (Nat.le_of_not_gt fit))

theorem take_exact (im : Image mir) (s : Ready) (i : Nat) :
    take im.cursor.program s.state i =
      (RustParserStream.peek s.state.input i).map (fun e => (e, i + 1)) := by
  rw [take, CursorRoute.bump_exact im.cursor s.state s.entries s.width]
  cases RustParserStream.peek s.state.input i <;> rfl

theorem slash_offset_exact (im : Image mir) (s : Ready) (i : Nat) :
    slashOffset im.program im.cursor.program s.state (i + 1) =
      some (((RustParserStream.peek s.state.input i).map Entry.offset).getD 0) := by
  unfold slashOffset
  rw [im.expected]
  change (do
    let item ← CursorRoute.peek im.cursor.program {s.state with pos := i}
    return (item.map Entry.offset).getD 0) = _
  rw [CursorRoute.peek_exact im.cursor s.state s.entries]
  rfl

theorem range_look_exact (im : Image mir) (s : Ready) (r : ClassLoop.Range) (i : Nat) :
    rangeLook im.program im.cursor.program r s.state i =
      ClassLoop.look r s.state.input i := by
  unfold rangeLook ClassLoop.look
  rw [im.expected, peek_exact im s]
  rw [show canonical.rangeDistance = 1 from rfl, ahead_exact im s]
  simp [canonical]
  rfl

theorem token_exact (im : Image mir) (s : Ready) (seen : Bool) (i : Nat) :
    token im.program im.cursor.program ClassLoop.atomControl s.state seen i =
      ClassLoop.token ClassLoop.atomControl s.state.input seen i := by
  unfold token ClassLoop.token
  rw [take_exact im s, im.expected]
  cases loaded : RustParserStream.peek s.state.input i with
  | none => rfl
  | some e =>
    change (match ClassLoop.atomEdge ClassLoop.atomControl seen e.character with
      | 11 => _
      | 14 => _
      | 15 => _
      | _ => _) = _
    rw [take_exact im s (i + 1)]
    by_cases last : e.character = ']'
    · cases seen <;> simp [ClassLoop.atomControl, ClassLoop.atomEdge, last]
    · by_cases escaped : e.character = '\\'
      · simp [ClassLoop.atomControl, ClassLoop.atomEdge, escaped, canonical, guard,
          RustParserStream.peekN]
        cases RustParserStream.peek s.state.input (i + 1) <;> rfl
      · simp [ClassLoop.atomControl, ClassLoop.atomEdge, last, escaped]

theorem item_exact (im : Image mir) (s : Ready) (seen : Bool) (i : Nat) :
    item im.program im.cursor.program ClassLoop.control s.state seen i =
      ClassLoop.item ClassLoop.control s.state.input seen i := by
  unfold item ClassLoop.item
  simp only [show ClassLoop.control.atom = ClassLoop.atomControl from rfl, token_exact im s,
    range_look_exact im s, take_exact im s]
  have first : im.program.firstAtom = 28 := by rw [im.expected]; rfl
  have dash : im.program.dashBump = 45 ∧ im.program.dashExpect = 46 ∧
      im.program.secondAtom = 47 := by rw [im.expected]; exact ⟨rfl, rfl, rfl⟩
  simp only [guard, ite_eq_left first, ite_eq_left dash, Bind.bind, Option.bind, Pure.pure]
  cases ClassLoop.token ClassLoop.atomControl s.state.input seen i with
  | none => rfl
  | some first =>
    rcases first with ⟨t, j⟩
    by_cases isRange : ClassLoop.look ClassLoop.control.range s.state.input j = true
    · have selected : MatchRelB2MirClassCaptured.captured.rangeLook s.state.input j = true :=
        (ClassLoop.look_exact _ _).symm.trans isRange
      cases hyphen : RustParserStream.peek s.state.input j with
      | none =>
        simp [MatchRelB2MirClass.ClassPlan.rangeLook, hyphen] at selected
      | some e => simp [isRange, hyphen]
    · simp [isRange]

theorem negate_exact (im : Image mir) (s : Ready) (i : Nat) :
    negate im.program im.cursor.program ClassLoop.control s.state i =
      let invert := ClassLoop.negated ClassLoop.control s.state.input i
      some (invert, i + if invert then 2 else 1) := by
  unfold negate ClassLoop.negated
  dsimp only
  rw [peek_exact im s, take_exact im s, im.expected]
  cases loaded : RustParserStream.peek s.state.input (i + 1) with
  | none => rfl
  | some e =>
    let dest := if ClassLoop.control.negPeek.one = 3 then
      ClassLoop.control.negChar.edge e.character else 30
    let selected := (if dest = 4 then ClassLoop.control.negBranch.one else ClassLoop.control.negBranch.zero) == 6
    change (if selected then some (true, i + 1 + 1) else some (false, i + 1)) =
      some (selected, i + if selected then 2 else 1)
    cases selected <;> rfl

def controls (im : Image mir) : ClassLoop.Control :=
  im.cursor.lexical.parser.base.atom.brackets.cfg

theorem controls_exact (im : Image mir) : controls im = ClassLoop.control :=
  im.cursor.lexical.parser.base.atom.brackets.supported

/-- On the missing-escape-scalar path the syntax constructor receives the
previous tuple's byte offset and the full input byte length. The abstract
end case uses the terminating input boundary for the unconsumed position. -/
def trailing (p : Program) (cursor : CursorRoute.Program)
    (s : CursorRoute.State) (i : Nat) : Option MatchCLI.Rejection := do
  guard (p.trailingLengthReturn = 6 ∧ p.trailingSpanReturn = 7 ∧ p.trailingSyntaxReturn = 8)
  let stop := s.input.utf8ByteSize
  let start ← match peek cursor s i with
    | some _ => slashOffset p cursor s (i + 1)
    | none => some stop
  return .invalid ⟨⟨start, stop⟩, p.trailingText, .general⟩

theorem trailing_exact (im : Image mir) (s : Ready) (i : Nat) :
    trailing im.program im.cursor.program s.state i = some (ParserSites.trailing s.state.input i) := by
  unfold trailing ParserSites.trailing RustParserStream.sourceSpan MatchCLI.place
  have endAt := (RustParserStream.bump_refuses_end s.state.input s.state.input.toList.length
    (Nat.le_refl _)).2
  rw [peek_exact im s, slash_offset_exact im s, endAt, im.expected]
  unfold RustParserStream.currentOffset
  cases RustParserStream.peek s.state.input i <;> rfl

def incomplete (im : Image mir) (policy : Policy) (s : Ready) (first : Bool) (i : Nat) :
    ParserSites.Fault :=
  let cls := im.cursor.lexical.parser
  let old := RustParserLeaves.Failure.mk .trailingBackslash
    (RustParserStream.sourceSpan s.state.input i s.state.input.toList.length)
  let fault := fun j =>
    (trailing im.program im.cursor.program s.state j).getD (abortAt s.state.input j).report
  match token im.program im.cursor.program (controls im).atom s.state (!first) i with
  | none => ⟨old, fault i⟩
  | some (a, j) =>
    match ClassEscape.inspect cls.routes cls.base.atom.escapes policy first a
        (RustParserStream.sourceSpan s.state.input i j) with
    | .error earlier => ⟨old, earlier.output⟩
    | .ok _ => ⟨old, fault (j + 1)⟩

theorem incomplete_exact (im : Image mir) (policy : Policy) (s : Ready) (first : Bool) (i : Nat) :
    incomplete im policy s first i =
      ClassEscape.incomplete im.cursor.lexical.parser.routes im.cursor.lexical.parser.base.atom.escapes
        (controls im) policy s.state.input first i := by
  have admitted : Parser.branchTarget im.cursor.lexical.parser.base.atom.escapes.bumpResult "0" =
      some 11 := by rw [ClassEscape.escape_program im.cursor.lexical.parser]; rfl
  simp only [incomplete, ClassEscape.incomplete, controls_exact,
    show ClassLoop.control.atom = ClassLoop.atomControl from rfl, token_exact im s,
    trailing_exact im s, admitted, ↓reduceIte, Option.getD_some]
  rfl

def walk (im : Image mir) (policy : Policy) (s : Ready) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0, _, i => .error (ParserSites.bad .unterminatedClass
      (RustParserStream.sourceSpan s.state.input start i) "unterminated character class")
  | n + 1, seen, i =>
    let p := im.program
    let cursor := im.cursor.program
    let cls := im.cursor.lexical.parser
    let cfg := controls im
    if p.headPeek = 15 then
      match ClassLoop.head cfg seen (peek cursor s.state i) with
      | 17 => .error (ParserSites.bad .unterminatedClass
          (RustParserStream.sourceSpan s.state.input start i) "unterminated character class")
      | 19 =>
        match take cursor s.state i with
        | some (_, next) =>
          if p.closeBump = 20 then .ok ⟨[], next⟩ else .error (abortAt s.state.input i)
        | none => .error (abortAt s.state.input i)
      | 27 =>
        match item p cursor cfg s.state seen i with
        | none => .error (incomplete im policy s (!seen) i)
        | some (tok, k) =>
          match ClassEscape.interpret cls.routes cls.base.atom.escapes cfg
              policy s.state.input (!seen) i k tok with
          | .error hit =>
            .error ⟨⟨hit.why, RustParserStream.sourceSpan s.state.input i k⟩, hit.output⟩
          | .ok value => (walk im policy s start n true k).map
              (fun tail => ⟨(tok, value) :: tail.entries, tail.stop⟩)
      | _ => .error (abortAt s.state.input i)
    else .error (abortAt s.state.input i)

theorem walk_exact (im : Image mir) (policy : Policy) (s : Ready)
    (start n : Nat) (seen : Bool) (i : Nat) :
    walk im policy s start n seen i =
      ClassEscape.walk im.cursor.lexical.parser policy s.state.input start n seen i := by
  induction n generalizing seen i with
  | zero => rfl
  | succ n ih =>
    rw [walk, ClassEscape.walk]
    simp only [controls_exact, im.cursor.lexical.parser.base.atom.brackets.supported,
      peek_exact im s, take_exact im s, item_exact im s, incomplete_exact im policy s, ih]
    have head : im.program.headPeek = 15 := by rw [im.expected]; rfl
    have close : im.program.closeBump = 20 := by rw [im.expected]; rfl
    simp only [head, close, ↓reduceIte]
    cases read : RustParserStream.peek s.state.input i with
    | none => rfl
    | some e =>
      rw [ClassLoop.head_present]
      by_cases last : (seen && e.character == ']') = true <;> simp only [last, ↓reduceIte] <;> rfl

def entries (im : Image mir) (policy : Policy) (s : Ready) (i : Nat) :
    Result (Bool × ClassWalk) := do
  match negate im.program im.cursor.program (controls im) s.state i with
  | none => .error (abortAt s.state.input i)
  | some (invert, index) =>
    let walked ← walk im policy s i (s.state.input.toList.length + 1) false index
    return (invert, walked)

theorem entries_exact (im : Image mir) (policy : Policy) (s : Ready) (i : Nat) :
    entries im policy s i = ClassEscape.entries im.cursor.lexical.parser policy s.state.input i := by
  unfold entries ClassEscape.entries
  simp only [controls_exact, negate_exact im s, walk_exact im policy s,
    im.cursor.lexical.parser.base.atom.brackets.supported]

def ranges (im : Image mir) (a : Address) (policy : Policy) (s : Ready) (i : Nat) :
    Result (List Interval × Nat) :=
  match read : entries im policy s i with
  | .error fault => .error fault
  | .ok (invert, walked) =>
    let same := (entries_exact im policy s i).symm.trans read
    .ok (ClassEscape.finish im.cursor.lexical.parser a policy s.state.input i invert walked same, walked.stop)

theorem ranges_exact (im : Image mir) (a : Address) (policy : Policy) (s : Ready) (i : Nat) :
    ranges im a policy s i = ClassEscape.ranges im.cursor.lexical.parser a policy s.state.input i := by
  unfold ranges ClassEscape.ranges
  split
  all_goals
    rename_i read
    have same := (entries_exact im policy s i).symm.trans read
    split <;> rename_i more <;> rw [more] at same <;> cases same
    rfl

def classNode (im : Image mir) (a : Address) (policy : Policy) (s : Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s.state.input i (ranges im a policy s i)
    ((ranges_exact im a policy s i).trans
      ((ClassEscape.ranges_exact im.cursor.lexical.parser a policy s.state.input i).trans
        (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i)))

theorem class_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : Ready) (i : Nat) :
    classNode im a policy s i = ClassEscape.classNode im.cursor.lexical.parser a policy s.state.input i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).symm

def dispatch (im : Image mir) (a : Address) (policy : Policy) (s : Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) : Result Parsed :=
  if im.cursor.lexical.parser.base.atom.select.target e.character = 16 then
    classNode im a policy s i
  else CursorRoute.dispatch im.cursor a policy s.state alt i next e

theorem dispatch_exact (im : Image mir) (a : Address) (policy : Policy) (s : Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) :
    dispatch im a policy s alt i next e = CursorRoute.dispatch im.cursor a policy s.state alt i next e := by
  unfold dispatch
  split
  · rename_i classArm
    have literalArm : im.cursor.lexical.parser.base.atom.select.target e.character ≠ 9 := by
      rw [classArm]
      decide
    rw [CursorRoute.dispatch, ite_eq_right literalArm, class_node_exact]
    unfold ClassEscape.dispatch
    dsimp only
    rw [classArm]
    rfl
  · rfl

def atom (im : Image mir) (a : Address) (policy : Policy) (s : Ready)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let program := im.cursor.lexical.parser.base.atom
  match CursorRoute.bump im.cursor.program {s.state with pos := i} with
  | some ⟨none, _, _⟩ =>
    if Parser.branchTarget program.initial "1" = some 6 then .error (Atom.missing s.state.input i)
    else .error (abortAt s.state.input i)
  | some ⟨some e, next, _⟩ =>
    if Parser.branchTarget program.initial "0" = some 5 then dispatch im a policy s alt i next e
    else .error (abortAt s.state.input i)
  | none => .error (abortAt s.state.input i)

theorem atom_exact (im : Image mir) (a : Address) (policy : Policy) (s : Ready)
    (alt : Nat → Result Parsed) :
    atom im a policy s alt = CursorRoute.atom im.cursor a policy s.state alt := by
  funext i
  simp only [atom, CursorRoute.atom, dispatch_exact im a policy s alt]
  cases CursorRoute.bump im.cursor.program {s.state with pos := i} with
  | none => rfl
  | some hit =>
    cases hit with
    | mk item next trace => cases item <;> rfl

def layer (im : Image mir) (a : Address) (policy : Policy) (s : Ready) : Nat → Layer
  | 0 => CursorRoute.layer im.cursor a policy s.state 0
  | n + 1 =>
    let prev := layer im a policy s n
    ⟨atom im a policy s prev.alt,
      CursorRoute.sequenceStep im.cursor policy s.state prev.leaf prev.cat,
      CursorRoute.branches im.cursor s.state prev.cat prev.branches,
      CursorRoute.alternate im.cursor s.state prev.cat prev.branches⟩

theorem all_depths (im : Image mir) (a : Address) (policy : Policy) (s : Ready) (n : Nat) :
    layer im a policy s n = CursorRoute.layer im.cursor a policy s.state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, CursorRoute.layer, ih]
    simp only [atom_exact im a policy s]

def recurse (im : Image mir) (a : Address) (policy : Policy) (s : Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Image mir) (a : Address) (policy : Policy) (s : Ready) :
    recurse im a policy s = CursorRoute.recurse im.cursor a policy s.state := by
  simp only [recurse, CursorRoute.recurse, all_depths im a policy s]
  rfl

def boot (im : Image mir) (input : String) (width : input.utf8ByteSize < 2^64) : Ready :=
  let got := CursorRoute.init im.cursor.program input
  let ok : got.isSome := by
    change (CursorRoute.init im.cursor.program input).isSome = true
    rw [CursorRoute.init_exact im.cursor input]
    rfl
  let state := got.get ok
  have same : state = Parser.Cursor.init Parser.Cursor.canonical input :=
    Option.get_of_eq_some ok (CursorRoute.init_exact im.cursor input)
  ⟨state, by rw [same]; rfl, by rw [same]; exact width⟩

theorem boot_exact (im : Image mir) (input : String) (width : input.utf8ByteSize < 2^64) :
    (boot im input width).state = Parser.Cursor.init Parser.Cursor.canonical input := by
  unfold boot
  exact Option.get_of_eq_some _ (CursorRoute.init_exact im.cursor input)

def inner (im : Image mir) (a : Address) (policy : Policy) (s : Ready) :
    Option (Except FrontendError Parsed) := do
  let parser := im.cursor.lexical.parser.base
  match recurse im a policy s with
  | .error e =>
    if Parser.branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if Parser.branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← CursorRoute.peek im.cursor.program {s.state with pos}
      match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Image mir) (a : Address) (policy : Policy) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    inner im a policy (boot im input width) = CursorRoute.inner im.cursor a policy input := by
  unfold inner CursorRoute.inner
  simp only [recurse_exact im a policy, boot_exact im input width, CursorRoute.init_exact im.cursor input,
    Bind.bind, Option.bind]
  rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy (boot im input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted im.cursor.lexical.parser.base.parser e)
  else none

theorem substitute (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = CursorRoute.parse im.cursor cfg input := by
  rw [parse, dite_eq_left width, inner_exact im _ _ input width, CursorRoute.parse]
  change input.utf8ByteSize < 18446744073709551616 at width
  simp [guard, width]
  cases CursorRoute.inner im.cursor MatchRelB2MirEndpoint.defaultAddress cfg.policy input with
  | none => rfl
  | some result => cases result <;> rfl

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (substitute im cfg input width).trans (CursorRoute.parse_exact im.cursor cfg input width)

open SourceRelation (FrontendFailure frontendFailure)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)
open SourceRelation.Checked.Observed (InRange)

def read (im : Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty input => do
    match ← parse im cfg input with
    | .error e => return .error (frontendFailure .regex e)
    | .ok result => return .ok (.single (.source input result.expr))
  | .pair query left right => do
    match ← parse im cfg left with
    | .error e => return .error (frontendFailure .left e)
    | .ok first =>
      match ← parse im cfg right with
      | .error e => return .error (frontendFailure .right e)
      | .ok second => return .ok (.paired query (.source left first.expr) (.source right second.expr))

theorem read_exact (im : Image mir) (cfg : NativeConfig) (x : Request) (width : InRange x) :
    read im cfg x = CursorRoute.read im.cursor cfg x := by
  cases x with
  | empty input =>
    simp only [read, CursorRoute.read, substitute im cfg input width]
    rfl
  | pair _ left right =>
    obtain ⟨leftWidth, rightWidth⟩ := width
    simp only [read, CursorRoute.read, substitute im cfg left leftWidth,
      substitute im cfg right rightWidth]
    rfl

end RegexRel.SourceMatch.Trust.ClassRoute
