module

public import RegexRel.SourceMatch.Trust.LexicalRoute
public import RegexRel.SourceMatch.ParseCursor

/-! The checked cursor projection executes construction, tuple copy, indexed
lookahead, conditional consumption and the offset callback on the same
materialized UTF-8 index. The grammar uses the resulting atom position,
concatenation selector and alternation delimiter position. It builds a
literal's span from the consumed tuple and the checked UTF-8 width addition.
The alternation start byte and the trailing check reuse the index.

Character-index collection and slice reads use the UTF-8, logical
storage and normal-return contracts. The interpreted class range probe
has its own refinement theorem. The full grammar delegates its class,
escape and repetition interiors to the existing checked parser routes. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CursorRoute

open _root_.RegexRel.SourceMatch.Trust.Parser
  (branchTarget branchPairs literalBetween uniqueLine)
open PublicPin (Body pin53936 pin53957 pin53984 pin54020 pin54060 pin54090 pin56131)
open RustParserStream (Entry)
open RustParserRecursive (Parsed Sequence)
open RustAstAdapter (Span)
open ParserSites (Result Layer abortAt)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)
open MatchRelG3RawNfa (NativeConfig)
open RegexSourceLanguage (Policy)

abbrev State := Parser.Cursor.State

inductive Arithmetic where
  | add
  | sub
  deriving DecidableEq, Repr

inductive Projection where
  | offset
  | scalar
  deriving DecidableEq, Repr

structure Lookup where
  vectorField : Nat
  cursorField : Nat
  derefReturn : Nat
  lookupReturn : Nat
  copyReturn : Nat
  deriving DecidableEq, Repr

structure Program where
  collectEdge : Nat
  createEdge : Nat
  initial : Nat
  direct : Lookup
  ahead : Lookup
  aheadArithmetic : Arithmetic
  aheadSuccess : Nat
  bumpPeek : Nat
  bumpPresent : Nat
  bumpBranch : List (String × Nat)
  bumpArithmetic : Arithmetic
  bumpField : Nat
  bumpIncrement : Nat
  bumpSuccess : Nat
  bumpWrite : Nat
  bumpJoin : Nat
  offsetPeek : Nat
  offsetMap : Nat
  offsetInput : Nat
  offsetLen : Nat
  offsetUnwrap : Nat
  projection : Projection
  atomStartField : Nat
  atomScalarField : Nat
  atomWidthEdge : Nat
  atomSpanArithmetic : Arithmetic
  atomSpanEdge : Nat
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨1, 2, 0, ⟨1, 2, 1, 2, 3⟩, ⟨1, 2, 1, 3, 4⟩, .add, 2,
    1, 2, [("0", 5), ("otherwise", 3)], .add, 2, 1, 4, 2, 5,
    1, 2, 0, 3, 4, .offset, 0, 1, 7, .add, 8⟩

def bodies : List Body := [pin53936, pin53957, pin53984, pin54020, pin54060, pin54090, pin56131]

def operand (lines : List String) (leading trailing : String) : Option String :=
  (uniqueLine lines leading).bind (fun line => literalBetween line leading trailing)

def operandNat (lines : List String) (leading trailing : String) : Option Nat :=
  (operand lines leading trailing).bind String.toNat?

def operation (name : String) : Option Arithmetic :=
  match name with
  | "AddWithOverflow" => some .add
  | "SubWithOverflow" => some .sub
  | _ => none

def projection (lines : List String) : Option Projection := do
  match ← operand lines "        _0 = " ";" with
  | "copy (_2.0: usize)" => some .offset
  | "copy (_2.1: char) as usize (IntToInt)" => some .scalar
  | _ => none

def directLookup (lines : List String) : Option Lookup := do
  let edge := ClassEscape.continuation lines
  return ⟨← operandNat lines "        _4 = &((*_1)." ": std::vec::Vec<(usize, char)>);",
    ← operandNat lines "        _5 = copy ((*_1)." ": usize);",
    ← edge "_3 = <Vec<(usize, char)> as Deref>::deref(move _4)",
    ← edge "_2 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _3, move _5)",
    ← edge "_0 = std::option::Option::<&(usize, char)>::copied(move _2)"⟩

def aheadLookup (lines : List String) : Option Lookup := do
  let edge := ClassEscape.continuation lines
  return ⟨← operandNat lines "        _5 = &((*_1)." ": std::vec::Vec<(usize, char)>);",
    ← operandNat lines "        _7 = copy ((*_1)." ": usize);",
    ← edge "_4 = <Vec<(usize, char)> as Deref>::deref(move _5)",
    ← edge "_3 = core::slice::<impl [(usize, char)]>::get::<usize>(copy _4, move _6)",
    ← edge "_0 = std::option::Option::<&(usize, char)>::copied(move _3)"⟩

def assertEdge (lines : List String) (tuple : String) : Option Nat := do
  let line ← uniqueLine lines ("        assert(!move (" ++ tuple ++ ".1: bool), ")
  let [_, tail] := line.splitOn " -> [success: bb" | none
  let [label, ""] := tail.splitOn ", unwind unreachable];" | none
  label.toNat?

def candidateRows (rows : List String) : Option Program := do
  let code := fun (body : Body) => Artifact.rows (body.codeAt rows)
  let init := code pin53936
  let direct := code pin53957
  let ahead := code pin53984
  let bump := code pin54020
  let offset := code pin54060
  let atom := code pin56131
  let bumpOperation ← operand bump "        _5 = " "_usize);"
  let [op, operands] := bumpOperation.splitOn "(copy ((*_1)." | none
  let [field, amount] := operands.splitOn ": usize), const " | none
  let e := ClassEscape.continuation
  return ⟨← e init "_4 = core::str::<impl str>::char_indices(copy _1)",
    ← e init "_3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4)",
    ← operandNat init "        _0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const "
      "_usize, config: copy _2 };",
    ← directLookup direct, ← aheadLookup ahead,
    ← operation (← operand ahead "        _8 = " "(copy _7, copy _2);"),
    ← assertEdge ahead "_8",
    ← e bump "_0 = Parser::<'_>::peek(move _2)",
    ← e bump "_3 = std::option::Option::<(usize, char)>::is_some(move _4)",
    ← branchPairs bump 3, ← operation op, ← field.toNat?, ← amount.toNat?,
    ← assertEdge bump "_5",
    ← operandNat bump "        ((*_1)." ": usize) = move (_5.0: usize);",
    ← operandNat bump "        goto -> bb" ";",
    ← e offset "_3 = Parser::<'_>::peek(copy _1)",
    ← e offset ("_2 = std::option::Option::<(usize, char)>::map::<usize, " ++
      "{closure@src/parser.rs:112:18: 112:31}>(move _3, const ZeroSized: " ++
      "{closure@src/parser.rs:112:18: 112:31})"),
    ← operandNat offset "        _5 = no_retag copy ((*_1)." ": &str);",
    ← e offset "_4 = core::str::<impl str>::len(copy _5)",
    ← e offset "_0 = std::option::Option::<usize>::unwrap_or(move _2, move _4)",
    ← projection (code pin54090),
    ← operandNat atom "        _2 = copy (_10." ": usize);",
    ← operandNat atom "        _3 = copy (_10." ": char);",
    ← e atom "_12 = char::methods::<impl char>::len_utf8(copy _3)",
    ← operation (← operand atom "        _13 = " "(copy _2, copy _12);"),
    ← assertEdge atom "_13"⟩

def candidate (mir : String) : Option Program := candidateRows (Artifact.rows mir)

theorem candidate_invariant {first second : String}
    (firstBound : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows first))
    (secondBound : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows second)) :
    candidate first = candidate second := by
  have code (body : Body) (member : body ∈ bodies) :
      body.codeAt (Artifact.rows first) = body.codeAt (Artifact.rows second) :=
    (firstBound body member).code.trans (secondBound body member).code.symm
  unfold candidate candidateRows
  dsimp only
  rw [code pin53936 (by simp [bodies]), code pin53957 (by simp [bodies]),
    code pin53984 (by simp [bodies]), code pin54020 (by simp [bodies]),
    code pin54060 (by simp [bodies]), code pin54090 (by simp [bodies]),
    code pin56131 (by simp [bodies])]

structure Image (mir : String) where
  lexical : LexicalRoute.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  bound : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows mir)

def attach {mir : String} (lexical : LexicalRoute.Image mir) : Option (Image mir) := do
  let rows := Artifact.rows mir
  let p ← match h : candidateRows rows with
    | none => none
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
  if exactProgram : p.val = canonical then
    if checked : bodies.all (·.check rows) = true then
      return ⟨lexical, p.val, p.property, exactProgram, fun body member =>
        PublicPin.Body.check_iff.mp (List.all_eq_true.mp checked body member)⟩
    else none
  else none

def decode (mir : String) : Option (Image mir) := (LexicalRoute.decode mir).bind attach

/-- The machine tuple result is committed only on the nonoverflowing edge. -/
def checked (op : Arithmetic) (left right : Nat) : Option Nat :=
  match op with
  | .add => if left + right < 2^64 then some (left + right) else none
  | .sub => if left < 2^64 ∧ right ≤ left then some (left - right) else none

def init (p : Program) (input : String) : Option State := do
  guard (p.collectEdge = 1 ∧ p.createEdge = 2 ∧ p.initial < 2^64)
  let entries ← Parse.collect input.toByteArray (input.utf8ByteSize + 1) 0
  return ⟨input, entries, p.initial⟩

def peek (p : Program) (s : State) : Option (Option Entry) := do
  guard (p.direct = ⟨1, 2, 1, 2, 3⟩)
  return s.entries[s.pos]?

def peekN (p : Program) (s : State) (distance : Nat) : Option (Option Entry) := do
  guard (p.ahead = ⟨1, 2, 1, 3, 4⟩ ∧ p.aheadSuccess = 2)
  let index ← checked p.aheadArithmetic s.pos distance
  return s.entries[index]?

structure Consumption where
  item : Option Entry
  next : Nat
  blocks : List Nat
  deriving DecidableEq

def bump (p : Program) (s : State) : Option Consumption := do
  guard (p.bumpPeek = 1 ∧ p.bumpPresent = 2)
  let item ← peek p s
  let label ← LexicalRoute.switch p.bumpBranch item.isSome
  match label with
  | 3 => do
    guard (p.bumpField = 2 ∧ p.bumpSuccess = 4 ∧ p.bumpWrite = 2 ∧ p.bumpJoin = 5)
    return ⟨item, ← checked p.bumpArithmetic s.pos p.bumpIncrement, [0, 1, 2, 3, 4, 5]⟩
  | 5 => return ⟨item, s.pos, [0, 1, 2, 5]⟩
  | _ => none

def offset (p : Program) (s : State) : Option Nat := do
  guard (p.offsetPeek = 1 ∧ p.offsetMap = 2 ∧ p.offsetInput = 0 ∧
    p.offsetLen = 3 ∧ p.offsetUnwrap = 4)
  let item ← peek p s
  let project := match p.projection with
    | .offset => Entry.offset
    | .scalar => fun e : Entry => e.character.toNat
  return (item.map project).getD s.input.utf8ByteSize

def span (p : Program) (s : State) (start stop : Nat) : Option Span := do
  return ⟨← offset p {s with pos := start}, ← offset p {s with pos := stop}⟩

variable {mir : String}

theorem init_exact (im : Image mir) (s : String) :
    init im.program s = some (Parser.Cursor.init Parser.Cursor.canonical s) := by
  rw [im.expected]
  simp [init, canonical, Parse.collect_exact, Parser.Cursor.init, Parser.Cursor.canonical, guard]

theorem peek_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i : Nat) :
    peek im.program {s with pos := i} = some (RustParserStream.peek s.input i) := by
  rw [im.expected]
  simp [peek, canonical, guard, RustParserStream.peek, entries]

theorem ahead_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i d : Nat) :
    peekN im.program {s with pos := i} d =
      if i + d < 2^64 then some (RustParserStream.peekN s.input i d) else none := by
  rw [im.expected]
  by_cases fits : i + d < 18446744073709551616 <;>
    simp [peekN, canonical, guard, checked, fits, RustParserStream.peekN, RustParserStream.peek,
      entries]

theorem offset_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i : Nat) :
    offset im.program {s with pos := i} = some (RustParserStream.currentOffset s.input i) := by
  have loaded := peek_exact im s entries i
  unfold offset
  rw [im.expected] at loaded ⊢
  rw [loaded]
  simp [canonical, guard, RustParserStream.currentOffset]

theorem span_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i j : Nat) :
    span im.program s i j = some (RustParserStream.sourceSpan s.input i j) := by
  simp [span, offset_exact im s entries, RustParserStream.sourceSpan]

theorem bump_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (i : Nat) :
    bump im.program {s with pos := i} =
      match RustParserStream.peek s.input i with
      | none => some ⟨none, i, [0, 1, 2, 5]⟩
      | some e => some ⟨some e, i + 1, [0, 1, 2, 3, 4, 5]⟩ := by
  have loaded := peek_exact im s entries i
  unfold bump
  rw [im.expected] at loaded ⊢
  rw [loaded]
  cases observed : RustParserStream.peek s.input i with
  | none =>
    rfl
  | some e =>
    have within := (RustParserStream.bump_success s.input i e observed).2.1
    have fits : i + 1 < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt within)
        (MatchRelB2MirSafety.scalar_count_input s.input)) width
    change i + 1 < 18446744073709551616 at fits
    simp [canonical, guard, LexicalRoute.switch, branchTarget, checked, fits]

theorem consumed_span (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (i : Nat) (entry : Entry)
    (read : RustParserStream.peek s.input i = some entry) :
    bump im.program {s with pos := i} = some ⟨some entry, i + 1, [0, 1, 2, 3, 4, 5]⟩ ∧
      span im.program s i (i + 1) =
        some ⟨entry.offset, entry.offset + entry.character.utf8Size⟩ := by
  have step := RustParserStream.bump_success s.input i entry read
  rw [bump_exact im s entries width, read, span_exact im s entries, RustParserStream.sourceSpan,
    step.2.2.2.1, ← step.2.2.1]
  exact ⟨rfl, rfl⟩

/-- Interpret the class scanner's dash and closing-bracket tests using the
same cursor. The second read is executed only after the dash arm. -/
def rangeLook (p : Program) (r : ClassLoop.Range) (s : State) (i : Nat) : Bool :=
  let mark := match (peek p {s with pos := i}).bind id with
    | none => r.peek.zero
    | some e => if r.peek.one = 35 then r.mark.edge e.character else 30
  let next := if mark = 36 then r.dash.one else r.dash.zero
  if next = 38 then
    let stop := match (peekN p {s with pos := i} 1).bind id with
      | none => r.ahead.zero
      | some e => if r.ahead.one = 41 then r.endChar.edge e.character else 30
    (if stop = 40 then r.extend.zero else r.extend.one) == 44
  else false

theorem range_look_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (i : Nat) :
    rangeLook im.program im.lexical.parser.base.atom.brackets.cfg.range s i =
      MatchRelB2MirClassCaptured.captured.rangeLook s.input i := by
  rw [im.lexical.parser.base.atom.brackets.supported, ← ClassLoop.look_exact]
  change rangeLook im.program ClassLoop.rangeControl s i = _
  unfold rangeLook ClassLoop.look
  rw [peek_exact im s entries]
  cases read : RustParserStream.peek s.input i with
  | none => rfl
  | some e =>
    have within := (RustParserStream.bump_success s.input i e read).2.1
    have fits : i + 1 < 2^64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt within)
        (MatchRelB2MirSafety.scalar_count_input s.input)) width
    rw [ahead_exact im s entries, ite_eq_left fits]
    rfl

def nextChar (p : Program) (s : State) (i : Nat) : Option Char :=
  ((peek p {s with pos := i}).bind id).map Entry.character

theorem character_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input) (i : Nat) :
    nextChar im.program s i = RustParserRecursive.nextChar s.input i := by
  rw [nextChar, peek_exact im s entries]
  rfl

def atomExtent (p : Program) (entry : Entry) : Option Span := do
  guard (p.atomStartField = 0 ∧ p.atomScalarField = 1 ∧ p.atomWidthEdge = 7 ∧ p.atomSpanEdge = 8)
  return ⟨entry.offset, ← checked p.atomSpanArithmetic entry.offset entry.character.utf8Size⟩

theorem atom_extent_exact (im : Image mir) (input : String) (i : Nat) (entry : Entry)
    (width : input.utf8ByteSize < 2^64) (read : RustParserStream.peek input i = some entry) :
    atomExtent im.program entry = some (RustParserStream.sourceSpan input i (i + 1)) := by
  have step := RustParserStream.bump_success input i entry read
  have fits := Parser.trailing_stop_fits input i entry width read
  rw [im.expected, RustParserStream.sourceSpan, step.2.2.2.1, ← step.2.2.1]
  change entry.offset + entry.character.utf8Size < 18446744073709551616 at fits
  simp [atomExtent, canonical, checked, guard, fits]

def ordinary (im : Image mir) (policy : Policy) (s : State) (i next : Nat) (entry : Entry) :
    Result Parsed :=
  match atomExtent im.program entry with
  | none => .error (abortAt s.input i)
  | some place =>
    let routes := im.lexical.parser.routes
    if routes.atomSpan = 69 ∧ routes.atomReturn = 71 then
      match LexicalRoute.eval im.lexical.program MatchCLI.showChar policy entry.character place with
      | some (.ok e) => .ok ⟨e, next⟩
      | some (.error e) =>
        if e.kind = .unsupported ∧ e.hint = some (MatchCLI.hint .unicode) then
          .error (ParserSites.decline .nonAlphabetLiteral ⟨e.location.start, e.location.stop⟩
            e.message .unicode)
        else .error (abortAt s.input i)
      | none => .error (abortAt s.input i)
    else .error (abortAt s.input i)

def dispatch (im : Image mir) (a : Address) (policy : Policy) (s : State)
    (alt : Nat → Result Parsed) (i next : Nat) (entry : Entry) : Result Parsed :=
  if im.lexical.parser.base.atom.select.target entry.character = 9 then
    ordinary im policy s i next entry
  else ClassEscape.dispatch im.lexical.parser a policy s.input alt i entry.character

theorem dispatch_exact (im : Image mir) (a : Address) (policy : Policy) (s : State)
    (width : s.input.utf8ByteSize < 2^64) (alt : Nat → Result Parsed) (i : Nat) (entry : Entry)
    (read : RustParserStream.peek s.input i = some entry) :
    dispatch im a policy s alt i (i + 1) entry =
      LexicalRoute.dispatch im.lexical a policy s.input alt i entry.character := by
  unfold dispatch LexicalRoute.dispatch
  by_cases isOrdinary : im.lexical.parser.base.atom.select.target entry.character = 9
  · simp only [isOrdinary, ↓reduceIte, ordinary, atom_extent_exact im s.input i entry width read,
      LexicalRoute.ordinary]
    rfl
  · simp only [isOrdinary, ↓reduceIte]

def atom (im : Image mir) (a : Address) (policy : Policy) (s : State)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let atomProgram := im.lexical.parser.base.atom
  match bump im.program {s with pos := i} with
  | some ⟨none, _, _⟩ =>
    if branchTarget atomProgram.initial "1" = some 6 then .error (Atom.missing s.input i)
    else .error (abortAt s.input i)
  | some ⟨some entry, next, _⟩ =>
    if branchTarget atomProgram.initial "0" = some 5 then
      dispatch im a policy s alt i next entry
    else .error (abortAt s.input i)
  | none => .error (abortAt s.input i)

theorem atom_exact (im : Image mir) (a : Address) (policy : Policy) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (alt : Nat → Result Parsed) :
    atom im a policy s alt = LexicalRoute.atom im.lexical a policy s.input alt := by
  funext i
  unfold atom LexicalRoute.atom RustParserStream.bump
  rw [bump_exact im s entries width]
  cases read : RustParserStream.peek s.input i with
  | none => rfl
  | some entry =>
    simp only [dispatch_exact im a policy s width alt i entry read]

def sequenceStep (im : Image mir) (policy : Policy) (s : State)
    (leaf : Nat → Result Parsed) (rest : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  let base := im.lexical.parser.base
  match Concatenation.decision base.concat (nextChar im.program s i) with
  | some 16 => .ok ⟨[], i⟩
  | some 9 => Concatenation.resumeStep base.concat s.input i rest
      (Repetition.afterAtom base.quant policy s.input i (leaf i))
  | _ => .error (abortAt s.input i)

theorem sequence_exact (im : Image mir) (policy : Policy) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (leaf : Nat → Result Parsed) (rest : Nat → Result Sequence) :
    sequenceStep im policy s leaf rest =
      RecursiveParser.sequenceStep im.lexical.parser.base policy s.input leaf rest := by
  funext i
  simp only [sequenceStep, RecursiveParser.sequenceStep, character_exact im s entries]
  rfl

def branches (im : Image mir) (s : State)
    (concat tail : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  let rules := im.lexical.parser.base.parser.alternation
  match Parser.Alternation.repeatDecision rules (nextChar im.program s i) with
  | some 23 => .ok ⟨[], i⟩
  | some 16 =>
    match bump im.program {s with pos := i} with
    | some ⟨some _, start, _⟩ => do
      let branch ← Parser.Alternation.concatReturn rules.later 20 21 s.input start (concat start)
      let rest ← tail branch.next
      return ⟨RustParserRecursive.concatNode s.input start branch.next branch.expressions ::
        rest.expressions, rest.next⟩
    | _ => .error (abortAt s.input i)
  | _ => .error (abortAt s.input i)

theorem branches_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (concat tail : Nat → Result Sequence) :
    branches im s concat tail =
      Parser.Alternation.branches im.lexical.parser.base.parser.alternation s.input concat tail := by
  funext i
  have canonicalParser := Parser.decode_exact im.lexical.parser.base.parsed
  unfold branches Parser.Alternation.branches
  rw [character_exact im s entries, canonicalParser]
  simp only [show Parser.canonical.alternation = Parser.Alternation.canonical from rfl,
    Parser.Alternation.repeat_decision_exact, bump_exact im s entries width]
  cases observed : RustParserStream.peek s.input i with
  | none => simp [RustParserRecursive.nextChar, observed]
  | some e =>
    by_cases delimiter : e.character = '|'
    · simp [RustParserRecursive.nextChar, observed, delimiter]
    · simp [RustParserRecursive.nextChar, observed, delimiter]

def alternate (im : Image mir) (s : State)
    (concat tail : Nat → Result Sequence) (i : Nat) : Result Parsed := do
  let rules := im.lexical.parser.base.parser.alternation
  let some start := offset im.program {s with pos := i} | .error (abortAt s.input i)
  let first ← Parser.Alternation.concatReturn rules.first 6 7 s.input i (concat i)
  let rest ← tail first.next
  let firstExpr := RustParserRecursive.concatNode s.input i first.next first.expressions
  match rest.expressions with
  | [] => return ⟨firstExpr, rest.next⟩
  | alternatives =>
    return ⟨.alt (firstExpr :: alternatives)
      ⟨start, RustParserStream.currentOffset s.input rest.next⟩, rest.next⟩

theorem alternate_exact (im : Image mir) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (concat tail : Nat → Result Sequence) :
    alternate im s concat tail =
      Parser.Alternation.alternate im.lexical.parser.base.parser.alternation s.input concat tail := by
  funext i
  unfold alternate Parser.Alternation.alternate
  rw [offset_exact im s entries]
  dsimp only
  generalize returned : Parser.Alternation.concatReturn im.lexical.parser.base.parser.alternation.first
    6 7 s.input i (concat i) = result
  cases result with
  | error e => rfl
  | ok first =>
    simp only [Bind.bind, Except.bind]
    cases tail first.next with
    | error e => rfl
    | ok rest =>
      cases rest with
      | mk alternatives last => cases alternatives <;> rfl

def layer (im : Image mir) (a : Address) (policy : Policy) (s : State) : Nat → Layer
  | 0 => LexicalRoute.layer im.lexical a policy s.input 0
  | n + 1 =>
    let prev := layer im a policy s n
    ⟨atom im a policy s prev.alt,
      sequenceStep im policy s prev.leaf prev.cat,
      branches im s prev.cat prev.branches,
      alternate im s prev.cat prev.branches⟩

theorem all_depths (im : Image mir) (a : Address) (policy : Policy) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (n : Nat) :
    layer im a policy s n = LexicalRoute.layer im.lexical a policy s.input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, LexicalRoute.layer, ih]
    simp only [atom_exact im a policy s entries width, sequence_exact im policy s entries,
      branches_exact im s entries width, alternate_exact im s entries]

def recurse (im : Image mir) (a : Address) (policy : Policy) (s : State) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.input.toList.length + 1))).alt s.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Image mir) (a : Address) (policy : Policy) (s : State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) :
    recurse im a policy s = LexicalRoute.recurse im.lexical a policy s := by
  simp only [recurse, LexicalRoute.recurse, all_depths im a policy s entries width]
  rfl

/-- The trailing check reuses the index built by the initial cursor. Its
successful read must finish before anchor validation begins. -/
def inner (im : Image mir) (a : Address) (policy : Policy) (input : String) :
    Option (Except FrontendError Parsed) := do
  let state ← init im.program input
  let parser := im.lexical.parser.base
  match recurse im a policy state with
  | .error e =>
    if branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← peek im.program {state with pos}
      match branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Image mir) (a : Address) (policy : Policy) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    inner im a policy input =
      Parser.inner im.lexical.parser.base.parser (LexicalRoute.recurse im.lexical a policy)
        (RecursiveParser.Anchors.run im.lexical.parser.base.boundary) input := by
  let state := Parser.Cursor.init Parser.Cursor.canonical input
  have walked := recurse_exact im a policy state rfl width
  have trailing (i : Nat) := peek_exact im state rfl i
  have oldTrailing (i : Nat) :
      Parser.Cursor.peek {state with pos := i} = RustParserStream.peek input i := rfl
  have new : init im.program input = some state := init_exact im input
  have newOld : Parser.Cursor.init im.lexical.parser.base.parser.cursor input = state := by
    rw [Parser.decode_exact im.lexical.parser.base.parsed]
    rfl
  unfold inner Parser.inner
  rw [new, newOld]
  simp only [Bind.bind, Option.bind, walked]
  cases LexicalRoute.recurse im.lexical a policy state with
  | error e => rfl
  | ok pair =>
    rcases pair with ⟨result, pos⟩
    simp only [trailing pos, oldTrailing pos]
    rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  guard (input.utf8ByteSize < 2^64)
  match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy input with
  | .ok t => return .ok t
  | .error e => return .error (← Parser.defaulted im.lexical.parser.base.parser e)

theorem substitute (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = LexicalRoute.parse im.lexical cfg input := by
  rw [parse, LexicalRoute.parse, Parser.run, inner_exact im _ _ input width]
  change input.utf8ByteSize < 18446744073709551616 at width
  simp [guard, width]
  cases Parser.inner im.lexical.parser.base.parser
      (LexicalRoute.recurse im.lexical MatchRelB2MirEndpoint.defaultAddress cfg.policy)
      (RecursiveParser.Anchors.run im.lexical.parser.base.boundary) input with
  | none => rfl
  | some result => cases result <;> rfl

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (substitute im cfg input width).trans (LexicalRoute.parse_exact im.lexical cfg input width)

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
    read im cfg x = LexicalRoute.read im.lexical cfg x := by
  cases x with
  | empty input =>
    simp only [read, LexicalRoute.read, substitute im cfg input width]
    rfl
  | pair _ left right =>
    obtain ⟨leftWidth, rightWidth⟩ := width
    simp only [read, LexicalRoute.read, substitute im cfg left leftWidth,
      substitute im cfg right rightWidth]
    rfl

end RegexRel.SourceMatch.Trust.CursorRoute
