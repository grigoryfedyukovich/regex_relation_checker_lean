module

public import RegexRel.SourceMatch.Fix04.PublicPinBodies
public import RegexRel.RustParserStream
public import RegexRel.MatchRelG3Integrated
public import RegexRel.MatchRelB2MirEndpoint

/-!
# Parser cursor and diagnostic boundary

The cursor projection checks Parser::new, peek, peek_n, bump, current_offset
and the offset callback. It executes the decoded initialization literal,
bump switch and increment. The character-index iterator, vector storage and
slice reads use their logical UTF-8 and list contracts. Normal-return
lookahead and bump require representable usize additions.

The parser entry projection checks parse and parse_inner, the span and
syntax/unsupported constructors, and the default-hint callback. It uses the
decoded control switches to route an already returned recursive result and
the trailing scalar check. The recursive parser and anchor traversal remain
named call contracts. A normal return preserves the recursive error's kind,
source span and existing hint. Allocation, drops and primitive debug
formatting retain their ordinary-return contracts.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Parser

open Artifact (rows)
open PublicPin (Body pin27974 pin53573 pin53596 pin53612 pin53651 pin53732
  pin53936 pin53957 pin53984 pin54020 pin54060 pin54090)
open RustParserStream (Entry)
open MatchRelA4Unsupported (ErrorKind FrontendError)

def uniqueLine (image : List String) (leading : String) : Option String := do
  let [line] := image.filter (·.startsWith leading) | none
  return line

def literalBetween (line leading trailing : String) : Option String := do
  let ["", rest] := line.splitOn leading | none
  let [value, ""] := rest.splitOn trailing | none
  return value

def branchLeading (reg : Nat) : String :=
  "        switchInt(move _" ++ toString reg ++ ") -> ["

def branchPairs (image : List String) (reg : Nat) : Option (List (String × Nat)) := do
  let leading := branchLeading reg
  let branch ← uniqueLine image leading
  let body ← literalBetween branch leading "];"
  (body.splitOn ", ").mapM fun arm => do
    let [tag, label] := arm.splitOn ": bb" | none
    return (tag, ← label.toNat?)

def branchTarget (targets : List (String × Nat)) (tag : String) : Option Nat :=
  (targets.find? (·.1 == tag)).map Prod.snd

def readTerminator (image : List String) (reg : Nat) : Option String :=
  (uniqueLine image (branchLeading reg)).map (fun line => (line.drop 8).copy)

def withTerminator (body : Body) (label : Nat) (terminator : String) : Body :=
  {body with blocks := body.blocks.mapIdx fun i block =>
    if i = label then {block with terminator} else block}

namespace Cursor

def bodies : List Body := [pin53936, pin53957, pin53984, pin54060, pin54090]

structure Program where
  initial : Nat
  bumpTargets : List (String × Nat)
  increment : Nat
  deriving DecidableEq, Repr

def canonical : Program := ⟨0, [("0", 5), ("otherwise", 3)], 1⟩

def decodeRows (image : List String) : Option Program := do
  if bodies.all (·.check image) then
    let initLines := rows (pin53936.codeAt image)
    let start ← uniqueLine initLines "        _0 = Parser::<'_> {"
    let pos ← literalBetween start
      "        _0 = Parser::<'_> { input: copy _1, chars: move _3, pos: const "
      "_usize, config: copy _2 };"
    let bumpLines := rows (pin54020.codeAt image)
    let branch ← readTerminator bumpLines 3
    if !(withTerminator pin54020 2 branch).check image then none else do
      let addition ← uniqueLine bumpLines "        _5 = AddWithOverflow("
      let increment ← literalBetween addition
        "        _5 = AddWithOverflow(copy ((*_1).2: usize), const " "_usize);"
      return ⟨← pos.toNat?, ← branchPairs bumpLines 3, ← increment.toNat?⟩
  else none

def decode (mir : String) : Option Program := do
  let program ← decodeRows (rows mir)
  if program = canonical then some program else none

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    p = canonical := by
  unfold decode at ok
  cases observed : decodeRows (rows mir) with
  | none => simp [observed] at ok
  | some q =>
    by_cases accepted : q = canonical
    · simp [observed, accepted] at ok
      exact ok.symm
    · simp [observed, accepted] at ok

structure State where
  input : String
  entries : List Entry
  pos : Nat

def init (program : Program) (input : String) : State :=
  ⟨input, RustParserStream.charIndices input, program.initial⟩

def peek (state : State) : Option Entry :=
  state.entries[state.pos]?

def peekN (state : State) (distance : Nat) : Option (Option Entry) :=
  if state.pos + distance < 2 ^ 64 then
    some state.entries[state.pos + distance]?
  else none

def bump (program : Program) (state : State) : Option (Option Entry × Nat) :=
  let item := peek state
  let tag := if item.isSome then "otherwise" else "0"
  match branchTarget program.bumpTargets tag with
  | some 3 =>
    let next := state.pos + program.increment
    if next < 2 ^ 64 then some (item, next) else none
  | some 5 => some (item, state.pos)
  | _ => none

def currentOffset (state : State) : Nat :=
  ((peek state).map Entry.offset).getD state.input.utf8ByteSize

theorem peek_exact (input : String) (pos : Nat) :
    peek {init canonical input with pos := pos} = RustParserStream.peek input pos := rfl

theorem lookahead_exact (input : String) (pos distance : Nat) (fits : pos + distance < 2 ^ 64) :
    peekN {init canonical input with pos := pos} distance =
      some (RustParserStream.peekN input pos distance) := by
  change pos + distance < 18446744073709551616 at fits
  simp [peekN, RustParserStream.peekN, RustParserStream.peek, init, fits]

theorem bump_exact (input : String) (pos : Nat) (fits : pos + 1 < 2 ^ 64) :
    bump canonical {init canonical input with pos := pos} =
      some (RustParserStream.bump input pos) := by
  change pos + 1 < 18446744073709551616 at fits
  unfold bump RustParserStream.bump
  rw [peek_exact]
  cases RustParserStream.peek input pos <;> simp [branchTarget, canonical, fits]

theorem offset_exact (input : String) (pos : Nat) :
    currentOffset {init canonical input with pos := pos} =
      RustParserStream.byteWidth (input.toList.take pos) :=
  RustParserStream.current_offset_exact input pos

theorem bump_boundary (input : String) (pos : Nat) (fits : pos + 1 < 2 ^ 64)
    (entry : Entry) (next : Nat)
    (read : bump canonical {init canonical input with pos := pos} = some (some entry, next)) :
    next = pos + 1 ∧
    entry.offset = currentOffset {init canonical input with pos := pos} ∧
    currentOffset {init canonical input with pos := next} = entry.offset + entry.character.utf8Size := by
  have present : RustParserStream.peek input pos = some entry := by
    rw [bump_exact input pos fits] at read
    unfold RustParserStream.bump at read
    cases seen : RustParserStream.peek input pos with
    | none => simp [seen] at read
    | some seenEntry =>
      simp [seen] at read
      exact congrArg some read.1
  have step := RustParserStream.bump_success input pos entry present
  rw [bump_exact input pos fits, step.1] at read
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj read)
  exact ⟨rfl, step.2.2.1, step.2.2.2.1⟩

end Cursor

namespace Alternation

open PublicPin (pin54102 pin54401)
open ParserSites (Layer Result abortAt)
open RustParserRecursive (Parsed Sequence nextChar concatNode altNode)

structure Program where
  first : List (String × Nat)
  look : List (String × Nat)
  letter : Char
  same : Nat
  different : Nat
  repeatBranch : List (String × Nat)
  later : List (String × Nat)
  deriving DecidableEq, Repr

def canonical : Program := ⟨[("0", 6), ("1", 7), ("otherwise", 5)],
  [("1", 13), ("0", 12), ("otherwise", 5)], '|', 14, 12,
  [("0", 23), ("otherwise", 16)], [("0", 20), ("1", 21), ("otherwise", 5)]⟩

def letterLeading : String :=
  "        switchInt(copy (((_13 as Some).0: (usize, char)).1: char)) -> ["

def readLetter (line : String) : Option (Char × Nat × Nat) := do
  let spec ← literalBetween line letterLeading "];"
  let [selected, other] := spec.splitOn ", otherwise: bb" | none
  let [value, equal] := selected.splitOn ": bb" | none
  let code ← value.toNat?
  let letter := Char.ofNat code
  if letter.toNat = code then
    return (letter, ← equal.toNat?, ← other.toNat?)
  else none

def decodeRows (image : List String) : Option Program := do
  let altLines := rows (pin54102.codeAt image)
  let first ← readTerminator altLines 9
  let look ← readTerminator altLines 15
  let letter ← uniqueLine altLines letterLeading
  let continuation ← readTerminator altLines 12
  let later ← readTerminator altLines 21
  let body := withTerminator pin54102 4 first
  let body := withTerminator body 11 look
  let body := withTerminator body 13 (letter.drop 8).copy
  let body := withTerminator body 15 continuation
  let body := withTerminator body 19 later
  if body.check image && pin54401.check image then
    let (delimiter, same, different) ← readLetter letter
    return ⟨← branchPairs altLines 9, ← branchPairs altLines 15, delimiter, same, different,
      ← branchPairs altLines 12, ← branchPairs altLines 21⟩
  else none

def concatReturn (targets : List (String × Nat)) (success failure : Nat)
    (input : String) (current : Nat) (result : Result Sequence) : Result Sequence :=
  match result with
  | .ok x => if branchTarget targets "0" = some success then .ok x else .error (abortAt input current)
  | .error e => if branchTarget targets "1" = some failure then .error e else .error (abortAt input current)

def repeatDecision (p : Program) (next : Option Char) : Option Nat :=
  let characterBranch :=
    match next with
    | none => branchTarget p.look "0"
    | some c => do
      let target ← branchTarget p.look "1"
      if target = 13 then some (if c = p.letter then p.same else p.different) else some target
  characterBranch.bind fun target =>
    match target with
    | 12 => branchTarget p.repeatBranch "0"
    | 14 => branchTarget p.repeatBranch "otherwise"
    | _ => none

/-- bb10–bb20 test the next scalar before consuming the delimiter and
calling concat. A failed concat returns its own payload before a later
branch can run. Ordered vector push is represented by cons before the
remaining branches. The scalar bump uses its one-entry cursor contract. -/
def branches (p : Program) (input : String) (concat tail : Nat → Result Sequence)
    (current : Nat) : Result Sequence :=
  match repeatDecision p (nextChar input current) with
  | some 23 => .ok ⟨[], current⟩
  | some 16 => do
    let start := current + 1
    let branch ← concatReturn p.later 20 21 input start (concat start)
    let rest ← tail branch.next
    return ⟨concatNode input start branch.next branch.expressions :: rest.expressions, rest.next⟩
  | _ => .error (abortAt input current)

theorem concat_return_exact (input : String) (current : Nat) (result : Result Sequence) :
    concatReturn canonical.later 20 21 input current result = result := by
  cases result <;> rfl

theorem repeat_decision_exact (next : Option Char) :
    repeatDecision canonical next = if next = some '|' then some 16 else some 23 := by
  cases next with
  | none => rfl
  | some ch =>
    by_cases same : ch = '|'
    · subst ch
      rfl
    · simp [repeatDecision, canonical, branchTarget, same]

theorem branches_exact (input : String) (concat tail : Nat → Result Sequence) (current : Nat) :
    branches canonical input concat tail current =
      MatchRelB2MirGrammarCaptured.captured.branches input concat tail current := by
  unfold branches MatchRelB2MirGrammar.Grammar.branches
  rw [repeat_decision_exact]
  change (match (if nextChar input current = some '|' then some 16 else some 23) with
      | some 23 => _
      | some 16 => _
      | _ => _) = (if nextChar input current = some '|' then _ else _)
  by_cases hasDelimiter : nextChar input current = some '|' <;>
    simp [hasDelimiter, concat_return_exact]

/-- The final source constructor uses the last child's ending byte. Its
offset substitution is a named child-span contract. -/
theorem finish_span_exact (input : String) (start stop : Nat) (first : RustAstAdapter.Expr)
    (rest : List RustAstAdapter.Expr)
    (lastEnds : ((first :: rest).getLast?.map (fun e => e.span.stop)).getD
      (RustParserStream.currentOffset input start) = RustParserStream.currentOffset input stop) :
    MatchRelB2MirGrammar.sourceAlt (RustParserStream.currentOffset input start) first rest =
      altNode input start stop first rest :=
  MatchRelB2MirGrammar.alt_constructor input start stop first rest lastEnds

def alternate (p : Program) (input : String) (concat tail : Nat → Result Sequence)
    (current : Nat) : Result Parsed := do
  let first ← concatReturn p.first 6 7 input current (concat current)
  let rest ← tail first.next
  return ⟨altNode input current rest.next (concatNode input current first.next first.expressions)
    rest.expressions, rest.next⟩

theorem alternate_exact (input : String) (concat tail : Nat → Result Sequence) (current : Nat) :
    alternate canonical input concat tail current =
      MatchRelB2MirGrammar.alternate input concat tail current := by
  unfold alternate MatchRelB2MirGrammar.alternate
  cases concat current <;> rfl

/-- The same recursive atom/concat contracts are called at each predecessor
fuel. Both the initial concat edge and the branch rule are decoded at every
nested alternation invocation. -/
def layer (p : Program) (address : MatchRelB2MirEndpoint.Address) (policy : RegexSourceLanguage.Policy)
    (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i), fun i => .error (abortAt input i),
      fun i => .error (abortAt input i), fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer p address policy input fuel
    let grammar := MatchRelB2MirGrammarCaptured.captured
    let count := MatchRelB2MirCountCaptured.captured
    ⟨MatchRelB2MirEndpoint.atom address policy input prev.alt,
      MatchRelB2MirCountRefine.concatWith count grammar policy input prev.leaf prev.cat,
      branches p input prev.cat prev.branches, alternate p input prev.cat prev.branches⟩

theorem layer_exact (address : MatchRelB2MirEndpoint.Address) (policy : RegexSourceLanguage.Policy)
    (input : String) (fuel : Nat) :
    layer canonical address policy input fuel = MatchRelB2MirEndpoint.layer address policy input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [layer, MatchRelB2MirEndpoint.layer, ih]
    have branchRule (concat tail : Nat → Result Sequence) : branches canonical input concat tail =
        MatchRelB2MirGrammarCaptured.captured.branches input concat tail :=
      funext (branches_exact input concat tail)
    have altRule (concat tail : Nat → Result Sequence) : alternate canonical input concat tail =
        MatchRelB2MirGrammar.alternate input concat tail :=
      funext (alternate_exact input concat tail)
    simp only [branchRule, altRule]

end Alternation

set_option maxRecDepth 8192 in
/-- The complete Fix 04 entry includes the depth guard and the successful path
to `parse_inner`. The inner parser model below is conditional on reaching that call. -/
def parseEntry : Body := Fix04.PublicPin.pinBodies[127]'(by decide)

def bodies : List Body :=
  [pin27974, pin53573, pin53596, pin53612, pin53651, parseEntry]

structure Program where
  cursor : Cursor.Program
  alternation : Alternation.Program
  grammar : List (String × Nat)
  trailing : List (String × Nat)
  anchors : List (String × Nat)
  hint : List (String × Nat)
  defaultHint : String
  deriving DecidableEq, Repr

def canonical : Program := ⟨Cursor.canonical, Alternation.canonical,
  [("0", 5), ("1", 6), ("otherwise", 4)],
  [("1", 8), ("0", 17), ("otherwise", 4)],
  [("0", 20), ("1", 21), ("otherwise", 4)],
  [("0", 5), ("otherwise", 2)],
  "run 'regexrel syntax' for the supported subset"⟩

def decodeRows (image : List String) : Option Program := do
  if bodies.all (·.check image) then
    let cursor ← Cursor.decodeRows image
    let alternation ← Alternation.decodeRows image
    let parserLines := rows (pin53732.codeAt image)
    let grammar ← readTerminator parserLines 8
    let trailing ← readTerminator parserLines 13
    let anchors ← readTerminator parserLines 33
    let body := withTerminator (withTerminator (withTerminator pin53732 3 grammar) 7 trailing) 19 anchors
    if body.check image then
      let hintLines := rows (pin53651.codeAt image)
      let value ← uniqueLine hintLines "        _6 = const "
      let hint ← literalBetween value "        _6 = const \"" "\";"
      return ⟨cursor, alternation, ← branchPairs parserLines 8, ← branchPairs parserLines 13,
        ← branchPairs parserLines 33, ← branchPairs hintLines 2, hint⟩
    else none
  else none

def decode (mir : String) : Option Program := do
  let program ← decodeRows (rows mir)
  if program = canonical then some program else none

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    p = canonical := by
  unfold decode at ok
  cases observed : decodeRows (rows mir) with
  | none => simp [observed] at ok
  | some q =>
    by_cases accepted : q = canonical
    · simp [observed, accepted] at ok
      exact ok.symm
    · simp [observed, accepted] at ok

/-- The constructor at bb15 copies the original offending byte offset and
computes the end with checked addition of the scalar's UTF-8 width. -/
def trailingError (entry : Entry) : Option FrontendError :=
  let stop := entry.offset + entry.character.utf8Size
  if stop < 2 ^ 64 then
    some ⟨.syntax, "unexpected character " ++ MatchCLI.showChar entry.character,
      ⟨entry.offset, stop⟩, none⟩
  else none

/-- The callback checks is_none before replacing the hint. -/
def defaulted (p : Program) (error : FrontendError) : Option FrontendError :=
  let tag := if error.hint.isNone then "otherwise" else "0"
  match branchTarget p.hint tag with
  | some 2 => some {error with hint := some p.defaultHint}
  | some 5 => some error
  | _ => none

def finishAnchors {tree : Type} (p : Program) (checkAnchors : tree → Except FrontendError Unit)
    (result : tree) : Option (Except FrontendError tree) :=
  match checkAnchors result with
  | .ok _ =>
    if branchTarget p.anchors "0" = some 20 then some (.ok result) else none
  | .error e =>
    if branchTarget p.anchors "1" = some 21 then some (.error e) else none

/-- Check the order of the parser's three normal Result/Option decisions.
The input to recursive parsing is the original string and its materialized
cursor. The recursive result returns the expression and current position. -/
def inner {tree : Type} (p : Program)
    (parseAlt : Cursor.State → Except FrontendError (tree × Nat))
    (checkAnchors : tree → Except FrontendError Unit) (input : String) :
    Option (Except FrontendError tree) :=
  let state := Cursor.init p.cursor input
  match parseAlt state with
  | .error e =>
    if branchTarget p.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if branchTarget p.grammar "0" = some 5 then
      let trailing := Cursor.peek {state with pos}
      let tag := if trailing.isSome then "1" else "0"
      match branchTarget p.trailing tag with
      | some 8 => do
        let entry ← trailing
        return .error (← trailingError entry)
      | some 17 => finishAnchors p checkAnchors result
      | _ => none
    else none

def run {tree : Type} (p : Program)
    (parseAlt : Cursor.State → Except FrontendError (tree × Nat))
    (checkAnchors : tree → Except FrontendError Unit) (input : String) :
    Option (Except FrontendError tree) := do
  match ← inner p parseAlt checkAnchors input with
  | .ok t => return .ok t
  | .error e => return .error (← defaulted p e)

theorem grammar_error_first {tree : Type}
    (parseAlt : Cursor.State → Except FrontendError (tree × Nat))
    (checkAnchors : tree → Except FrontendError Unit) (input : String) (e : FrontendError)
    (recursion : parseAlt (Cursor.init Cursor.canonical input) = .error e) :
    run canonical parseAlt checkAnchors input = (defaulted canonical e).map Except.error := by
  simp [run, inner, canonical, recursion, branchTarget, Option.bind, Option.map]
  change (defaulted canonical e >>= fun error => some (Except.error error : Except FrontendError tree)) =
    (defaulted canonical e).map Except.error
  cases defaulted canonical e <;> rfl

theorem trailing_error_before_anchors {tree : Type}
    (parseAlt : Cursor.State → Except FrontendError (tree × Nat))
    (checkAnchors : tree → Except FrontendError Unit) (input : String) (t : tree) (pos : Nat)
    (entry : Entry)
    (recursion : parseAlt (Cursor.init Cursor.canonical input) = .ok (t, pos))
    (seen : RustParserStream.peek input pos = some entry)
    (fits : entry.offset + entry.character.utf8Size < 2 ^ 64) :
    run canonical parseAlt checkAnchors input =
      some (.error ⟨.syntax, "unexpected character " ++ MatchCLI.showChar entry.character,
        ⟨entry.offset, entry.offset + entry.character.utf8Size⟩, some canonical.defaultHint⟩) := by
  change entry.offset + entry.character.utf8Size < 18446744073709551616 at fits
  simp [run, inner, canonical, recursion, Cursor.peek_exact, seen, branchTarget, Option.bind,
    trailingError, fits, defaulted, Pure.pure]

theorem custom_hint_preserved (e : FrontendError) (hint : String) (present : e.hint = some hint) :
    defaulted canonical e = some e := by
  simp [defaulted, present, canonical, branchTarget]

open MatchRelB2MirCaptured (captured)
open MatchRelB2MirEndpoint (Address fullAlt)
open RustParserRecursive (Parsed)
open RegexSourceLanguage (Policy)
open MatchRelG3Lift (publicError)
open MatchRelB2MirWire (nativeError)

def recursiveWith (program : Alternation.Program) (address : Address) (policy : Policy)
    (state : Cursor.State) : Except FrontendError (Parsed × Nat) :=
  let fuel := 6 * (state.input.toList.length + 1)
  match (Alternation.layer program address policy state.input fuel).alt state.pos with
  | .error e => .error (publicError (nativeError e))
  | .ok parsed => .ok (parsed, parsed.next)

def recursiveCall (address : Address) (policy : Policy) (state : Cursor.State) :
    Except FrontendError (Parsed × Nat) :=
  recursiveWith Alternation.canonical address policy state

theorem recursive_call_exact (address : Address) (policy : Policy) (state : Cursor.State) :
    recursiveCall address policy state =
      (match fullAlt address ⟨state.input, state.entries, state.pos, policy⟩ with
      | .error e => .error (publicError (nativeError e))
      | .ok parsed => .ok (parsed, parsed.next)) := by
  simp only [recursiveCall, recursiveWith, Alternation.layer_exact, fullAlt]

def anchorsCall (tree : Parsed) : Except FrontendError Unit :=
  match MatchRelB2MirAnchorWalk.finish captured tree with
  | .error e => .error (publicError (nativeError e))
  | .ok _ => .ok ()

def runText (mir : String) (address : Address) (policy : Policy) (input : String) :
    Option (Except FrontendError Parsed) := do
  let p ← decode mir
  run p (recursiveWith p.alternation address policy) anchorsCall input

def wireResult (result : ParserSites.Result Parsed) : Except FrontendError Parsed :=
  result.mapError fun e => publicError (captured.withDefaultHint (nativeError e))

theorem default_error_exact (e : MatchRelB2MirParse.Error) :
    defaulted canonical (publicError e) = some (publicError (captured.withDefaultHint e)) := by
  cases hint : e.hint <;>
    simp [defaulted, publicError, canonical, branchTarget, MatchRelB2MirParse.Plan.withDefaultHint, hint, captured]

theorem trailing_stop_fits (input : String) (pos : Nat) (entry : Entry)
    (size : input.utf8ByteSize < 2 ^ 64) (read : RustParserStream.peek input pos = some entry) :
    entry.offset + entry.character.utf8Size < 2 ^ 64 := by
  have stop := (RustParserStream.bump_success input pos entry read).2.2.2.1
  rw [← stop]
  exact Nat.lt_of_le_of_lt (RustParserStream.offset_bounded input (pos + 1)) size

theorem run_canonical_exact (address : Address) (policy : Policy) (input : String)
    (size : input.utf8ByteSize < 2 ^ 64) :
    run canonical (recursiveCall address policy) anchorsCall input =
      some (wireResult (MatchRelB2MirEndpoint.inner policy input address)) := by
  unfold MatchRelB2MirEndpoint.inner MatchRelB2MirAnchorWalk.inner
  cases grammar : fullAlt address (captured.new input policy) with
  | error fault =>
    have recursion : recursiveCall address policy (Cursor.init Cursor.canonical input) =
        .error (publicError (nativeError fault)) := by
      rw [recursive_call_exact]
      change (match fullAlt address (captured.new input policy) with | .error _ => _ | .ok _ => _) = _
      rw [grammar]
    rw [grammar_error_first _ _ _ _ recursion, default_error_exact]
    simp [wireResult, Except.mapError, grammar, bind, Except.bind]
  | ok tree =>
    have recursion : recursiveCall address policy (Cursor.init Cursor.canonical input) =
        .ok (tree, tree.next) := by
      rw [recursive_call_exact]
      change (match fullAlt address (captured.new input policy) with | .error _ => _ | .ok _ => _) = _
      rw [grammar]
    have read : ({captured.new input policy with pos := tree.next} : MatchRelB2MirParse.Parser).peek =
        RustParserStream.peek input tree.next := rfl
    simp only [grammar, bind, Except.bind]
    change run canonical _ _ input = some (wireResult
      ((captured.complete (captured.new input policy) tree).bind
        (MatchRelB2MirAnchorWalk.finish captured)))
    rw [MatchRelB2MirParse.Plan.complete, read]
    cases trailing : RustParserStream.peek input tree.next with
    | some entry =>
      rw [trailing_error_before_anchors _ _ _ _ _ entry recursion trailing
        (trailing_stop_fits input tree.next entry size trailing)]
      rfl
    | none =>
      cases anchors : MatchRelB2MirAnchorWalk.finish captured tree with
      | ok checked =>
        have same : checked = tree := by
          unfold MatchRelB2MirAnchorWalk.finish at anchors
          split at anchors
          · exact (Except.ok.inj anchors).symm
          · contradiction
        subst checked
        simp [run, inner, canonical, recursion, Cursor.peek_exact, trailing, branchTarget,
          finishAnchors, anchorsCall, anchors, wireResult, Except.bind, Except.mapError]
      | error fault =>
        have defaults := default_error_exact (nativeError fault)
        simp only [run, inner, canonical, recursion, Cursor.peek_exact, trailing, branchTarget,
          finishAnchors, anchorsCall, anchors, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        change (defaulted canonical (publicError (nativeError fault)) >>=
          fun error => some (Except.error error : Except FrontendError Parsed)) = _
        rw [defaults]
        simp [wireResult, anchors, Except.bind, Except.mapError, Option.bind]

theorem run_text_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (address : Address) (policy : Policy) (input : String) (size : input.utf8ByteSize < 2 ^ 64) :
    runText mir address policy input =
      some (wireResult (MatchRelB2MirEndpoint.inner policy input address)) := by
  obtain rfl := decode_exact ok
  simp only [runText, ok]
  exact run_canonical_exact address policy input size

theorem endpoint_source (address : Address) (policy : Policy) (input : String) :
    wireResult (MatchRelB2MirEndpoint.inner policy input address) =
      (ParserSites.parse policy input).mapError (fun e => MatchRelA4Unsupported.rejectionError e.report) := by
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelG3Integrated.grammar,
    MatchRelB2MirParseRefine.captured_inner]
  cases ParserSites.parse policy input with
  | ok tree => rfl
  | error fault =>
    have hint := MatchRelB2MirWire.native_hint fault
    unfold wireResult
    change Except.error (publicError (captured.withDefaultHint (nativeError fault))) = _
    unfold publicError
    rw [hint]
    cases report : fault.report <;>
      by_cases missing : (MatchRelB2MirParse.initialHint fault).isNone = true <;>
      simp [MatchRelB2MirParse.Plan.withDefaultHint, nativeError, MatchRelB2MirParse.Error.ofFault,
        missing, report, MatchRelA4Unsupported.rejectionError, Except.mapError] <;> rfl

theorem run_public_exact {mir : String} {p : Program} (decoded : decode mir = some p)
    (address : Address) (policy : Policy) (input : String) (size : input.utf8ByteSize < 2 ^ 64) :
    runText mir address policy input =
      some ((ParserSites.parse policy input).mapError
        (fun e => MatchRelA4Unsupported.rejectionError e.report)) :=
  (run_text_exact decoded address policy input size).trans (congrArg some (endpoint_source ..))

namespace Controls

def tokenInput := "é😀"

theorem multibyte_bump :
    Cursor.bump Cursor.canonical {Cursor.init Cursor.canonical tokenInput with pos := 1} =
      some (some ⟨2, '😀'⟩, 2) ∧
    Cursor.currentOffset {Cursor.init Cursor.canonical tokenInput with pos := 2} = 6 := by
  decide +kernel

theorem reversed_bump_does_not_consume_scalar :
    let changed := {Cursor.canonical with bumpTargets := [("0", 3), ("otherwise", 5)]}
    Cursor.bump changed {Cursor.init changed tokenInput with pos := 1} =
      some (some ⟨2, '😀'⟩, 1) := by decide +kernel

def precedingUnsupported : FrontendError :=
  ⟨.unsupported, "unsupported anchor", ⟨2, 3⟩, some "original anchor hint"⟩

def trailingScalar (program : Program) : Option (Except FrontendError Unit) :=
  run program (fun _ => .ok ((), 1)) (fun _ => .error precedingUnsupported) tokenInput

theorem malformed_multibyte_precedes_unsupported_anchor :
    trailingScalar canonical = some (.error ⟨.syntax,
      "unexpected character " ++ MatchCLI.showChar '😀', ⟨2, 6⟩, some canonical.defaultHint⟩) := by
  rfl

theorem skipping_trailing_check_changes_first_failure :
    trailingScalar {canonical with trailing := [("1", 17), ("0", 17), ("otherwise", 4)]} =
      some (.error precedingUnsupported) := by rfl

def unicodePolicy : Policy := ⟨.unicode, false, 1000, 2 ^ 64 - 1⟩

def parsePattern (program : Program) (input : String) : Option (Except FrontendError Parsed) :=
  run program (recursiveWith program.alternation MatchRelB2MirEndpoint.defaultAddress unicodePolicy) anchorsCall input

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem malformed_repetition_after_multibyte :
    parsePattern canonical "é{2" =
      some (.error ⟨.syntax, "unterminated repetition", ⟨2, 4⟩, some canonical.defaultHint⟩) := by
  change run canonical (recursiveCall _ _) _ _ = _
  rw [run_canonical_exact _ _ _ (by decide), endpoint_source]
  with_unfolding_all rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem trailing_before_misplaced_anchor_after_multibyte :
    parsePattern canonical "é^)" =
      some (.error ⟨.syntax, "unexpected character ')'", ⟨3, 4⟩, some canonical.defaultHint⟩) := by
  change run canonical (recursiveCall _ _) _ _ = _
  rw [run_canonical_exact _ _ _ (by decide), endpoint_source]
  with_unfolding_all rfl

def changeDelimiter (text : String) : String :=
  text.replace (Alternation.letterLeading ++ "124: bb14, otherwise: bb12];")
    (Alternation.letterLeading ++ "33: bb14, otherwise: bb12];")

theorem altered_delimiter_changes_multibyte_branch :
    let changed := {Alternation.canonical with letter := '!'}
    let concat := fun i => (Except.ok ⟨[], i⟩ : ParserSites.Result RustParserRecursive.Sequence)
    let tail := concat
    (Alternation.branches Alternation.canonical "é|😀" concat tail 1).map
      RustParserRecursive.Sequence.next = .ok 2 ∧
    (Alternation.branches changed "é|😀" concat tail 1).map
      RustParserRecursive.Sequence.next = .ok 1 := by
  constructor <;> rfl

def bypassTrailing (text : String) : String :=
  text.replace "switchInt(move _13) -> [1: bb8, 0: bb17, otherwise: bb4];"
    "switchInt(move _13) -> [1: bb17, 0: bb17, otherwise: bb4];"

def reverseBump (text : String) : String :=
  text.replace "switchInt(move _3) -> [0: bb5, otherwise: bb3];"
    "switchInt(move _3) -> [0: bb3, otherwise: bb5];"

end Controls

end RegexRel.SourceMatch.Trust.Parser
