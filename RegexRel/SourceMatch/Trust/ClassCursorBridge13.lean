module

public import RegexRel.SourceMatch.Trust.ClassAdmission12
public import RegexRel.SourceMatch.Trust.EscapeCursor13
public import RegexRel.SourceMatch.Trust.ClassRoute

/-! Compose the Stage 12 class control decoder with the admitted cursor
call results. In the slash arm, consume the exact escape projection from
Stage 13. No token is manufactured when a trailing backslash is reached.
Literal and shorthand interpretation and native allocation still use
their separate service contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassCursorBridge13

open RegexSourceLanguage (ClassToken)
open RustParserStream (Entry)
open ClassExec12 (optionTag)
open ClassCode12 (boolBranch)

variable {mir : String}

def head (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (s : ClassRoute.Ready) (seen : Bool) (pos : Nat) : Nat :=
  ClassExec12.head i.code.head seen (ClassRoute.peek route.cursor.program s.state pos)

theorem head_exact (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (s : ClassRoute.Ready) (seen : Bool) (pos : Nat) :
    head i route s seen pos = ClassLoop.head ClassLoop.control seen (RustParserStream.peek s.state.input pos) := by
  rw [head,ClassRoute.peek_exact route s,i.close_edge]

def look (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (s : ClassRoute.Ready) (pos : Nat) : Bool :=
  let code := i.code.probe
  let here := ClassRoute.peek route.cursor.program s.state pos
  let mark := code.peek.target (optionTag here)
  let mark := if mark = 35 then
      match here with | some e => code.dash.target e.character.toNat | none => 30
    else mark
  if boolBranch code.aheadEntry (mark == 36) = 38 then
    let next := ClassRoute.ahead route.cursor.program s.state pos route.program.rangeDistance
    let stop := code.ahead.target (optionTag next)
    let stop := if stop = 41 then
        match next with | some e => code.endChar.target e.character.toNat | none => 30
      else stop
    boolBranch code.extend (stop == 42) == 44
  else false

theorem look_exact (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (s : ClassRoute.Ready) (pos : Nat) :
    look i route s pos = ClassLoop.look ClassLoop.rangeControl s.state.input pos := by
  rw [look,ClassRoute.peek_exact route s,ClassRoute.ahead_exact route s,route.expected,i.canonical]
  exact ClassExec12.look_exact s.state.input pos

def token (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (s : ClassRoute.Ready)
    (seen : Bool) (pos : Nat) : Option (ClassToken × Nat) := do
  guard (route.program.tokenBump = 1)
  let (e,next) ← ClassRoute.take route.cursor.program s.state pos
  match ClassExec12.atomEdge i.code.atom seen e.character with
  | 11 => return (.raw ']', next)
  | 14 =>
    let receipt ← EscapeCursor13.run escape.code.val route.cursor s.state next
    let ch ← receipt.item
    return (.escaped ch,receipt.next)
  | 15 => return (.raw e.character,next)
  | _ => none

theorem token_exact (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (s : ClassRoute.Ready)
    (seen : Bool) (pos : Nat) :
    token i route escape s seen pos = ClassLoop.token ClassLoop.atomControl s.state.input seen pos := by
  unfold token
  rw [ClassRoute.take_exact route s,route.expected,i.canonical]
  rw [← ClassExec12.token_exact]
  unfold ClassExec12.token
  cases found : RustParserStream.peek s.state.input pos with
  | none => rfl
  | some e =>
    change (match ClassExec12.atomEdge ClassCode12.Atom.canonical seen e.character with
      | 11 => _
      | 14 => _
      | 15 => _
      | _ => _) = _
    rw [escape.exact route.cursor s.state s.entries s.width pos e found]
    simp only [Option.bind_some,Bind.bind]
    generalize h : ClassExec12.atomEdge ClassCode12.Atom.canonical seen e.character = n
    by_cases a : n = 11
    · rw [a]; rfl
    by_cases b : n = 14
    · rw [b]
      unfold RustParserStream.peekN
      cases RustParserStream.peek s.state.input (pos+1) <;> rfl
    by_cases c : n = 15
    · rw [c]; rfl
    split <;> simp_all

/-- Use the class negation decision on the actual decoded peek output.
The caret is consumed only along the admitted bump continuation. -/
def negate (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (s : ClassRoute.Ready) (pos : Nat) : Option (Bool × Nat) := do
  let code := i.code.negation
  guard (route.program.negPeek = 1)
  let start := pos + 1
  let item := ClassRoute.peek route.cursor.program s.state start
  let target := code.peek.target (optionTag item)
  let target := if target = 3 then
    match item with | some e => code.marker.target e.character.toNat | none => 30
    else target
  if boolBranch code.bump (target == 4) == 6 then
    guard (route.program.negBump = 7)
    let (_,next) ← ClassRoute.take route.cursor.program s.state start
    return (true,next)
  else return (false,start)

theorem negate_exact (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (s : ClassRoute.Ready) (pos : Nat) :
    negate i route s pos =
      let invert := ClassLoop.negated ClassLoop.control s.state.input pos
      some (invert,pos + if invert then 2 else 1) := by
  unfold negate
  dsimp only
  rw [ClassRoute.peek_exact route s,ClassRoute.take_exact route s,route.expected,i.canonical,
    ← ClassExec12.negated_exact]
  unfold ClassExec12.negated
  cases found : RustParserStream.peek s.state.input (pos+1) with
  | none => rfl
  | some e =>
    let selected := boolBranch ClassCode12.Negation.canonical.bump
      ((ClassCode12.Negation.canonical.marker.target e.character.toNat) == 4) == 6
    change (if selected then some (true,pos+1+1) else some (false,pos+1)) =
      some (selected,pos + if selected then 2 else 1)
    cases selected <;> rfl

/-- Both endpoints use the same checked token cursor and the distance
decoded by the range probe. The second caller's seen flag is true. -/
def item (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (s : ClassRoute.Ready)
    (seen : Bool) (pos : Nat) : Option (RegexSourceLanguage.ClassItem × Nat) := do
  guard (route.program.firstAtom = 28)
  let (first,j) ← token i route escape s seen pos
  if look i route s j then
    guard (route.program.dashBump = 45 ∧ route.program.dashExpect = 46 ∧ route.program.secondAtom = 47)
    let (_,afterDash) ← ClassRoute.take route.cursor.program s.state j
    let (last,k) ← token i route escape s true afterDash
    return (.range first last,k)
  else return (.unit first,j)

theorem item_exact (i : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (s : ClassRoute.Ready)
    (seen : Bool) (pos : Nat) :
    item i route escape s seen pos = ClassLoop.item ClassLoop.control s.state.input seen pos := by
  unfold item
  rw [← ClassRoute.item_exact route s seen pos]
  unfold ClassRoute.item
  simp only [token_exact, ClassRoute.token_exact, look_exact, ClassRoute.range_look_exact,
    show ClassLoop.control.atom = ClassLoop.atomControl from rfl,
    show ClassLoop.control.range = ClassLoop.rangeControl from rfl]

/-- Reassemble the entire finite class walk with the new cursor/control
projections. Token interpretation still uses the normal-return payload
service, but both endpoints and the range lookahead are now actual calls. -/
def walk (im : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (p : RegexSourceLanguage.Policy)
    (s : ClassRoute.Ready) (start : Nat) : Nat → Bool → Nat → ParserSites.Result RustParserClass.ClassWalk
  | 0, _, i => .error (ParserSites.bad .unterminatedClass
      (RustParserStream.sourceSpan s.state.input start i) "unterminated character class")
  | n+1, seen, i =>
    match head im route s seen i with
    | 17 => .error (ParserSites.bad .unterminatedClass
        (RustParserStream.sourceSpan s.state.input start i) "unterminated character class")
    | 19 =>
      match ClassRoute.take route.cursor.program s.state i with
      | some (_,next) => .ok ⟨[],next⟩
      | none => .error (ParserSites.abortAt s.state.input i)
    | 27 =>
      match item im route escape s seen i with
      | none => .error (ParserSites.incomplete p s.state.input (!seen) i)
      | some (tok,k) =>
        match ClassExec12.interpret im.code.range p s.state.input (!seen) i k tok with
        | .error hit => .error ⟨⟨hit.why,RustParserStream.sourceSpan s.state.input i k⟩,hit.output⟩
        | .ok set => (walk im route escape p s start n true k).map
            (fun tail => ⟨(tok,set)::tail.entries,tail.stop⟩)
    | _ => .error (ParserSites.abortAt s.state.input i)

theorem walk_exact (im : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (p : RegexSourceLanguage.Policy)
    (s : ClassRoute.Ready) (start fuel : Nat) (seen : Bool) (pos : Nat) :
    walk im route escape p s start fuel seen pos = im.walk p s.state.input start fuel seen pos := by
  rw [im.walk_exact]
  induction fuel generalizing seen pos with
  | zero => rfl
  | succ n ih =>
    rw [walk,ClassLoop.walk]
    simp only [head_exact,item_exact,ClassRoute.take_exact route s,im.canonical,
      show ClassAdmission12.Code.canonical.range = ClassCode12.Range.canonical from rfl,
      ClassExec12.interpret_exact,ih]
    cases found : RustParserStream.peek s.state.input pos with
    | none => rfl
    | some e =>
      rw [ClassLoop.head_present]
      by_cases closing : (seen && e.character == ']') = true <;>
        simp only [closing,↓reduceIte] <;> rfl

def entries (im : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (p : RegexSourceLanguage.Policy)
    (s : ClassRoute.Ready) (start : Nat) : ParserSites.Result (Bool × RustParserClass.ClassWalk) := do
  match negate im route s start with
  | none => .error (ParserSites.abortAt s.state.input start)
  | some (invert,pos) =>
    let scanned ← walk im route escape p s start (s.state.input.toList.length+1) false pos
    return (invert,scanned)

theorem entries_exact (im : ClassAdmission12.Image (Artifact.rows mir)) (route : ClassRoute.Image mir)
    (escape : EscapeCursor13.Image (Artifact.rows mir)) (p : RegexSourceLanguage.Policy)
    (s : ClassRoute.Ready) (start : Nat) :
    entries im route escape p s start = im.entries p s.state.input start := by
  unfold entries ClassAdmission12.Image.entries
  simp only [negate_exact,walk_exact,im.canonical,
    show ClassAdmission12.Code.canonical.negation = ClassCode12.Negation.canonical from rfl,
    ClassExec12.negated_exact]

end RegexRel.SourceMatch.Trust.ClassCursorBridge13
