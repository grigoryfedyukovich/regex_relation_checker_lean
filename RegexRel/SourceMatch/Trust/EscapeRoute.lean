module

public import RegexRel.SourceMatch.Trust.ClassRoute

/-! Execute the scalar assignments and diagnostic formatting selected by the
escape callee. The caller passes the assigned scalar to the decoded literal
validator. Escape meanings retain the checked shorthand-set constructor
contracts, and the class scanner keeps its ordered payload inspection. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.EscapeRoute

open PublicPin (Body pin56705)
open RegexSourceLanguage (Policy Escape Diagnostic ClassToken ClassItem)
open RustAstAdapter (Span)
open RustParserStream (Entry sourceSpan)
open RustParserRecursive (Parsed)
open RustParserClass (ClassWalk)
open ParserSites (Result Hit Layer abortAt)
open MatchRelB2MirEndpoint (Address)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)

structure Assignment where
  scalar : Char
  edge : Nat
  deriving DecidableEq, Repr

structure Program where
  newline : Assignment
  carriage : Assignment
  tab : Assignment
  nul : Assignment
  backspace : Assignment
  unknown : LexicalRoute.Template
  unknownHint : String
  formatEdges : List Nat
  backreference : String
  backreferenceEdge : Nat
  boundary : String
  boundaryEdge : Nat
  assertion : String
  assertionEdge : Nat
  deriving DecidableEq

def canonical : Program :=
  ⟨⟨'\n', 62⟩, ⟨'\r', 62⟩, ⟨'\t', 62⟩, ⟨Char.ofNat 0, 62⟩, ⟨Char.ofNat 8, 62⟩,
    ⟨"escape \\", " is not supported"⟩,
    "use a literal character, an escaped metacharacter, or a documented shorthand class",
    [56, 57, 58, 59, 60, 61],
    "backreferences are not regular and are not supported", 49,
    "word-boundary assertions are not supported", 53,
    "this zero-width assertion is not supported", 55⟩

def charLiteral (text : String) : Option Char :=
  match text.toList with
  | ['\\', 'n'] => some '\n'
  | ['\\', 'r'] => some '\r'
  | ['\\', 't'] => some '\t'
  | ['\\', '0'] => some (Char.ofNat 0)
  | ['\\', '\\'] => some '\\'
  | ['\\', '\''] => some '\''
  | [c] => some c
  | '\\' :: 'u' :: '{' :: rest => do
    let '}' :: digits := rest.reverse | none
    guard (!digits.isEmpty)
    let code ← digits.reverse.foldlM (fun n d => do return 16 * n + (← LexicalRoute.hex d)) 0
    let scalar := Char.ofNat code
    if scalar.toNat = code then some scalar else none
  | _ => none

def readAssignment (lines : List String) (label : Nat) : Option Assignment := do
  let head := "    bb" ++ toString label ++ ": {"
  let start ← lines.findIdx? (· == head)
  let scalar ← CursorRoute.operand [← lines[start + 1]?] "        _41 = const '" "';"
  let edge ← CursorRoute.operandNat [← lines[start + 2]?] "        goto -> bb" ";"
  return ⟨← charLiteral scalar, edge⟩

def diagnosticCall (lines : List String) (leading ending : String) : Option (String × Nat) := do
  let data ← CursorRoute.operand lines ("        " ++ leading ++ "const \"") ", unwind unreachable];"
  let [message, edge] := data.splitOn ("\"" ++ ending ++ ") -> [return: bb") | none
  return (message, ← edge.toNat?)

def candidate (mir : String) : Option Program := do
  let lines := Artifact.rows (pin56705.codeAt (Artifact.rows mir))
  let edge := ClassEscape.continuation lines
  let encoded ← CursorRoute.operand lines "        _56 = const b\"" "\";"
  let (backreference, backreferenceEdge) ← diagnosticCall lines
    "_44 = FrontendError::unsupported::<&str>(" ", copy _17"
  let (boundary, boundaryEdge) ← diagnosticCall lines
    "_45 = FrontendError::unsupported::<&str>(" ", copy _17"
  let (assertion, assertionEdge) ← diagnosticCall lines
    "_46 = FrontendError::unsupported::<&str>(" ", copy _17"
  let (hint, hintEdge) ← diagnosticCall lines
    "_47 = FrontendError::with_hint::<&str>(move _48, " ""
  let target ← CursorRoute.operand lines "        _51 = Arguments::<'_>::new::<"
    ", unwind unreachable];"
  let [width, formatEdge] := target.splitOn ", 1>(move _56, copy _57) -> [return: bb" | none
  return ⟨← readAssignment lines 48, ← readAssignment lines 47, ← readAssignment lines 46,
    ← readAssignment lines 45, ← readAssignment lines 50,
    ← LexicalRoute.readTemplate (← width.toNat?) encoded, hint,
    [← edge "_55 = core::fmt::rt::Argument::<'_>::new_display::<char>(copy _64)",
      ← formatEdge.toNat?, ← edge "_50 = format(move _51)",
      ← edge "_49 = must_use::<std::string::String>(move _50)",
      ← edge "_48 = FrontendError::unsupported::<std::string::String>(move _49, copy _17)",
      hintEdge],
    backreference, backreferenceEdge, boundary, boundaryEdge, assertion, assertionEdge⟩

structure Image (mir : String) where
  cls : ClassRoute.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  bound : PublicPin.Bound pin56705 (Artifact.rows mir)

def attach {mir : String} (cls : ClassRoute.Image mir) : Option (Image mir) := do
  let p ← match h : candidate mir with
    | none => none
    | some p => some (⟨p, h⟩ : {p : Program // candidate mir = some p})
  if expected : p.val = canonical then
    return ⟨cls, p.val, p.property, expected, cls.bound pin56705 (by simp [ClassRoute.bodies])⟩
  else none

def decode (mir : String) : Option (Image mir) := (ClassRoute.decode mir).bind attach

def commit (p : Assignment) : Option (Except Diagnostic Escape) :=
  if p.edge = 62 then some (.ok (.literal p.scalar)) else none

/-- The scalar assignments belong to the already selected plain-escape
block. The context switch decides whether the backspace block is reached. -/
def plain (p : Program) (rules : Atom.Escape.Program) (inside : Bool) (c : Char) :
    Option (Except Diagnostic Escape) :=
  match rules.plain.target c with
  | 48 => commit p.newline
  | 47 => commit p.carriage
  | 46 => commit p.tab
  | 45 => commit p.nul
  | 44 => if Atom.Escape.context rules 4 inside = some 50 then commit p.backspace
    else some (Atom.Escape.plain rules inside c)
  | _ => some (Atom.Escape.plain rules inside c)

theorem plain_exact (rules : Atom.Escape.Program) (inside : Bool) (c : Char) :
    plain canonical rules inside c = some (Atom.Escape.plain rules inside c) := by
  unfold plain
  split
  · rename_i tag
    rw [Atom.Escape.plain, tag]
    rfl
  · rename_i tag
    rw [Atom.Escape.plain, tag]
    rfl
  · rename_i tag
    rw [Atom.Escape.plain, tag]
    rfl
  · rename_i tag
    rw [Atom.Escape.plain, tag]
    rfl
  · rename_i tag
    by_cases inClass : Atom.Escape.context rules 4 inside = some 50
    · rw [ite_eq_left inClass, Atom.Escape.plain, tag, inClass]
      rfl
    · rw [ite_eq_right inClass]
  · rfl

def run (p : Program) (rules : Atom.Escape.Program) (inside : Bool) (c : Char) :
    Option (Except Diagnostic Escape) :=
  match Atom.Escape.select rules c with
  | some _ => some (Atom.Escape.dispatch rules inside c)
  | none =>
    if Parser.branchTarget rules.setTest "0" = some 34 then plain p rules inside c
    else some (Atom.Escape.dispatch rules inside c)

theorem run_exact (rules : Atom.Escape.Program) (inside : Bool) (c : Char) :
    run canonical rules inside c = some (Atom.Escape.dispatch rules inside c) := by
  unfold run
  cases selected : Atom.Escape.select rules c with
  | none =>
    by_cases assigned : Parser.branchTarget rules.setTest "0" = some 34
    · rw [ite_eq_left assigned, plain_exact, Atom.Escape.dispatch, selected, ite_eq_left assigned]
    · rw [ite_eq_right assigned]
  | some _ => rfl

def showFailure (p : Program) (reason : Diagnostic) (span : Span) (c : Char) :
    Option MatchCLI.Rejection :=
  let loc := MatchCLI.place span
  match reason with
  | .unknownEscape => do
    guard (p.formatEdges = [56, 57, 58, 59, 60, 61])
    return .declined ⟨p.unknown.before ++ String.singleton c ++ p.unknown.after, loc,
      MatchCLI.hintTag p.unknownHint⟩
  | .backreference =>
    if p.backreferenceEdge = 49 then some (.declined ⟨p.backreference, loc, .general⟩) else none
  | .assertion =>
    if c = 'b' then
      if p.boundaryEdge = 53 then some (.declined ⟨p.boundary, loc, .general⟩) else none
    else if p.assertionEdge = 55 then some (.declined ⟨p.assertion, loc, .general⟩) else none
  | _ => some (ParserSites.lexical reason span c)

theorem failure_exact (d : Diagnostic) (span : Span) (c : Char) :
    showFailure canonical d span c = some (ParserSites.lexical d span c) := by
  cases d
  all_goals try rfl
  by_cases boundary : c = 'b' <;> simp [showFailure, ParserSites.lexical, boundary, canonical]

variable {mir : String}

def rules (im : Image mir) : Atom.Escape.Program :=
  im.cls.cursor.lexical.parser.base.atom.escapes

def fallbackHit : Hit := ⟨.missingAtom, (abortAt "" 0).report⟩

def rejected (p : Program) (d : Diagnostic) (span : Span) (code : Char) : Hit :=
  match showFailure p d span code with
  | some failure => ⟨d, failure⟩
  | none => fallbackHit

theorem rejected_exact (p : Program) (h : p = canonical) (d : Diagnostic) (span : Span)
    (code : Char) :
    rejected p d span code = ⟨d, ParserSites.lexical d span code⟩ := by
  rw [rejected, h, failure_exact]

def literalPayload (im : Image mir) (policy : Policy) (span : Span) (code value : Char) :
    Except Hit Escape :=
  match LexicalRoute.eval im.cls.cursor.lexical.program MatchCLI.showChar policy value span with
  | some (.ok (.literal c _)) => .ok (.literal (RustDebugChar.toChar c))
  | some (.error _) => .error (rejected im.program .nonAlphabetLiteral span code)
  | _ => .error fallbackHit

theorem literal_payload_exact (im : Image mir) (policy : Policy) (span : Span) (code value : Char) :
    literalPayload im policy span code value =
      if RegexSourceLanguage.acceptsChar policy value then .ok (.literal value)
      else .error ⟨.nonAlphabetLiteral, ParserSites.lexical .nonAlphabetLiteral span code⟩ := by
  unfold literalPayload
  rw [im.cls.cursor.lexical.expected, LexicalRoute.eval_fields,
    ← Atom.Escape.literal_exact]
  have err := rejected_exact im.program im.expected .nonAlphabetLiteral span code
  by_cases ascii : policy.alphabet = .ascii <;> by_cases wide : 127 < value.toNat <;>
    simp [Atom.Escape.literalAllowed, Atom.Escape.test, Atom.Escape.canonical, Parser.branchTarget,
      ascii, wide, RustDebugChar.toChar_ofChar, err]

def escaped (im : Image mir) (policy : Policy) (inside : Bool) (span : Span) (code : Char) :
    Except Hit Escape :=
  match run im.program (rules im) inside code with
  | none => .error fallbackHit
  | some (.error d) => .error (rejected im.program d span code)
  | some (.ok (.literal value)) => literalPayload im policy span code value
  | some (.ok (.charSet set)) => .ok (.charSet set)

theorem escaped_exact (im : Image mir) (policy : Policy) (inside : Bool) (span : Span) (code : Char) :
    escaped im policy inside span code =
      match RegexSourceLanguage.escape inside code with
      | .error d => .error ⟨d, ParserSites.lexical d span code⟩
      | .ok (.literal c) =>
        if RegexSourceLanguage.acceptsChar policy c then .ok (.literal c)
        else .error ⟨.nonAlphabetLiteral, ParserSites.lexical .nonAlphabetLiteral span code⟩
      | .ok (.charSet set) => .ok (.charSet set) := by
  unfold escaped rules
  rw [im.expected, run_exact, ClassEscape.escape_program im.cls.cursor.lexical.parser,
    Atom.Escape.dispatch_exact]
  cases RegexSourceLanguage.escape inside code with
  | error d => exact congrArg Except.error (rejected_exact canonical rfl _ _ _)
  | ok variant =>
    cases variant with
    | literal c => exact literal_payload_exact im policy span code c
    | charSet set => rfl

def inspect (im : Image mir) (policy : Policy) (first : Bool) (t : ClassToken) (span : Span) :
    Except Hit Escape :=
  match t with
  | .escaped c => escaped im policy true span c
  | .raw c => ClassEscape.inspect im.cls.cursor.lexical.parser.routes (rules im) policy first (.raw c) span

theorem inspect_exact (im : Image mir) (policy : Policy) (first : Bool) (t : ClassToken) (span : Span) :
    inspect im policy first t span =
      ClassEscape.inspect im.cls.cursor.lexical.parser.routes (rules im) policy first t span := by
  cases t with
  | raw _ => rfl
  | escaped c =>
    rw [inspect, escaped_exact, rules, im.cls.cursor.lexical.parser.expected,
      ClassEscape.escape_program im.cls.cursor.lexical.parser, ClassEscape.inspect_exact]
    simp only [ParserSites.inspectToken, ClassToken.meaning, ParserSites.code]
    cases RegexSourceLanguage.escape true c with
    | error d => rfl
    | ok result =>
      cases result with
      | literal value =>
        cases allows : RegexSourceLanguage.acceptsChar policy value with
        | false => simp [Bind.bind, Except.bind, allows]
        | true =>
          simp [Bind.bind, Except.bind, allows]
          rfl
      | charSet set => rfl

def interpret (im : Image mir) (policy : Policy) (s : String)
    (first : Bool) (i k : Nat) : ClassItem → Except Hit CharClass
  | .unit t => do
    match ← ClassLoop.resume (ClassRoute.controls im.cls).left 31 32
        (inspect im policy first t (sourceSpan s i k)) with
    | .literal c => return literal c.toNat
    | .charSet set => return set
  | .range a b => do
    let cfg := ClassRoute.controls im.cls
    let j := i + a.spelling.length
    let x ← ClassLoop.resume cfg.left 31 32 (inspect im policy first a (sourceSpan s i j))
    let y ← ClassLoop.resume cfg.right 49 50 (inspect im policy false b (sourceSpan s (j + 1) k))
    ClassLoop.combine cfg s i j k x y

theorem interpret_exact (im : Image mir) (policy : Policy) (s : String)
    (first : Bool) (i k : Nat) (t : ClassItem) :
    interpret im policy s first i k t =
      ClassEscape.interpret im.cls.cursor.lexical.parser.routes (rules im)
        (ClassRoute.controls im.cls) policy s first i k t := by
  cases t <;> simp only [interpret, ClassEscape.interpret, inspect_exact]; rfl

theorem left_failure_first (im : Image mir) (policy : Policy) (s : String)
    (first : Bool) (i k : Nat) (a b : ClassToken) (e : Hit)
    (failed : inspect im policy first a (sourceSpan s i (i + a.spelling.length)) = .error e) :
    interpret im policy s first i k (.range a b) = .error e := by
  simp only [interpret, failed, ClassRoute.controls_exact, ClassLoop.control]
  rfl

def incomplete (im : Image mir) (policy : Policy) (s : ClassRoute.Ready) (first : Bool) (i : Nat) :
    ParserSites.Fault :=
  let old := RustParserLeaves.Failure.mk .trailingBackslash
    (sourceSpan s.state.input i s.state.input.toList.length)
  let fault := fun j => (ClassRoute.trailing im.cls.program im.cls.cursor.program s.state j).getD
    (abortAt s.state.input j).report
  match ClassRoute.token im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls).atom
      s.state (!first) i with
  | none => ⟨old, fault i⟩
  | some (a, j) =>
    match inspect im policy first a (sourceSpan s.state.input i j) with
    | .error earlier => ⟨old, earlier.output⟩
    | .ok _ => ⟨old, fault (j + 1)⟩

theorem incomplete_exact (im : Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (first : Bool) (i : Nat) :
    incomplete im policy s first i = ClassRoute.incomplete im.cls policy s first i := by
  simp only [incomplete, ClassRoute.incomplete, inspect_exact]
  rfl

def walk (im : Image mir) (policy : Policy) (s : ClassRoute.Ready) (start : Nat) :
    Nat → Bool → Nat → Result ClassWalk
  | 0, _, i => .error (ParserSites.bad .unterminatedClass
      (sourceSpan s.state.input start i) "unterminated character class")
  | n + 1, seen, i =>
    let p := im.cls.program
    let cursor := im.cls.cursor.program
    let cfg := ClassRoute.controls im.cls
    if p.headPeek = 15 then
      match ClassLoop.head cfg seen (ClassRoute.peek cursor s.state i) with
      | 17 => .error (ParserSites.bad .unterminatedClass
          (sourceSpan s.state.input start i) "unterminated character class")
      | 19 =>
        match ClassRoute.take cursor s.state i with
        | some (_, next) =>
          if p.closeBump = 20 then .ok ⟨[], next⟩ else .error (abortAt s.state.input i)
        | none => .error (abortAt s.state.input i)
      | 27 =>
        match ClassRoute.item p cursor cfg s.state seen i with
        | none => .error (incomplete im policy s (!seen) i)
        | some (tok, k) =>
          match interpret im policy s.state.input (!seen) i k tok with
          | .error hit => .error ⟨⟨hit.why, sourceSpan s.state.input i k⟩, hit.output⟩
          | .ok value => (walk im policy s start n true k).map
              (fun tail => ⟨(tok, value) :: tail.entries, tail.stop⟩)
      | _ => .error (abortAt s.state.input i)
    else .error (abortAt s.state.input i)

theorem walk_exact (im : Image mir) (policy : Policy) (s : ClassRoute.Ready)
    (start fuel : Nat) (seen : Bool) (i : Nat) :
    walk im policy s start fuel seen i = ClassRoute.walk im.cls policy s start fuel seen i := by
  induction fuel generalizing seen i with
  | zero => rfl
  | succ fuel ih =>
    simp only [walk, ClassRoute.walk, incomplete_exact, interpret_exact, rules, ih]
    rfl

def entries (im : Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (Bool × ClassWalk) := do
  match ClassRoute.negate im.cls.program im.cls.cursor.program (ClassRoute.controls im.cls) s.state i with
  | none => .error (abortAt s.state.input i)
  | some (invert, index) =>
    let walked ← walk im policy s i (s.state.input.toList.length + 1) false index
    return (invert, walked)

theorem entries_exact (im : Image mir) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    entries im policy s i = ClassRoute.entries im.cls policy s i := by
  simp only [entries, ClassRoute.entries, walk_exact]
  rfl

def ranges (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result (List Interval × Nat) :=
  match read : entries im policy s i with
  | .error e => .error e
  | .ok (invert, walked) =>
    let same := ((entries_exact im policy s i).trans (ClassRoute.entries_exact im.cls policy s i)).symm.trans read
    .ok (ClassEscape.finish im.cls.cursor.lexical.parser a policy s.state.input i invert walked same, walked.stop)

theorem ranges_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    ranges im a policy s i = ClassRoute.ranges im.cls a policy s i := by
  unfold ranges ClassRoute.ranges
  split
  all_goals
    rename_i read
    have same := (entries_exact im policy s i).symm.trans read
    split <;> rename_i more <;> rw [more] at same <;> cases same
    rfl

def classNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass policy s.state.input i (ranges im a policy s i)
    ((ranges_exact im a policy s i).trans
      ((ClassRoute.ranges_exact im.cls a policy s i).trans
        ((ClassEscape.ranges_exact im.cls.cursor.lexical.parser a policy s.state.input i).trans
          (MatchRelB2MirEndpoint.class_result_exact a policy s.state.input i))))

theorem class_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (i : Nat) :
    classNode im a policy s i = ClassRoute.classNode im.cls a policy s i :=
  (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).trans
    (MatchRelB2MirClassRefine.decode_class_exact policy s.state.input i _ _).symm

def escapeNode (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) : Result Parsed :=
  let fallback := Atom.Escape.node (rules im) a policy s.state.input i
  match ClassRoute.take im.cls.cursor.program s.state (i + 1) with
  | none => fallback
  | some (e, next) =>
    let span := sourceSpan s.state.input i next
    match escaped im policy false span e.character with
    | .error hit => .error ⟨⟨hit.why, span⟩, hit.output⟩
    | .ok (.literal c) => .ok ⟨.literal (RustDebugChar.ofChar c) span, next⟩
    | .ok (.charSet _) => fallback

private theorem recursive_error (policy : Policy) (input : String) (i : Nat)
    (e : RustParserLeaves.Failure)
    (read : RustParserLeaves.parseEscape policy false input (i + 1) = .error e) :
    RustParserRecursive.escapeNode policy input i = .error e := by
  unfold RustParserRecursive.escapeNode
  split
  all_goals
    rename_i observed
    rw [read] at observed
    cases observed
  rfl

private theorem recursive_literal (policy : Policy) (input : String) (i j : Nat) (span : Span) (c : Char)
    (read : RustParserLeaves.parseEscape policy false input (i + 1) = .ok ⟨.literal c, span, j⟩) :
    RustParserRecursive.escapeNode policy input i = .ok ⟨.literal (RustDebugChar.ofChar c) span, j⟩ := by
  unfold RustParserRecursive.escapeNode
  split
  all_goals
    rename_i observed
    rw [read] at observed
    cases observed
  rfl

theorem escape_node_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (i : Nat) :
    escapeNode im a policy s i = Atom.Escape.node (rules im) a policy s.state.input i := by
  unfold escapeNode
  rw [ClassRoute.take_exact im.cls s]
  cases read : RustParserStream.peek s.state.input (i + 1) with
  | none => rfl
  | some e =>
    simp only [Option.map_some, escaped_exact]
    have original : Atom.Escape.node (rules im) a policy s.state.input i =
        ParserSites.escapeAt policy s.state.input i := by
      rw [rules, ClassEscape.escape_program im.cls.cursor.lexical.parser, Atom.Escape.node_exact,
        MatchRelB2MirEndpoint.escape_node_exact]
    rw [original]
    have runLeaf : RustParserLeaves.parseEscape policy false s.state.input (i + 1) =
        match RegexSourceLanguage.escape false e.character with
        | .error d => .error ⟨d, sourceSpan s.state.input i (i + 1 + 1)⟩
        | .ok (.literal c) =>
          RustParserLeaves.literal policy c (sourceSpan s.state.input i (i + 1 + 1)) (i + 1 + 1)
        | .ok (.charSet set) =>
          .ok ⟨.charSet set, sourceSpan s.state.input i (i + 1 + 1), i + 1 + 1⟩ := by
      rw [RustParserLeaves.parseEscape, read]
      rfl
    cases answer : RegexSourceLanguage.escape false e.character with
    | error d =>
      have got : RustParserLeaves.parseEscape policy false s.state.input (i + 1) =
          .error ⟨d, sourceSpan s.state.input i (i + 1 + 1)⟩ := by
        rw [runLeaf, answer]
      rw [ParserSites.escapeAt, recursive_error _ _ _ _ got]
      simp [ParserSites.annotate, RustParserRecursive.nextChar, read]
    | ok v =>
      cases v with
      | charSet set => rfl
      | literal c =>
        cases allows : RegexSourceLanguage.acceptsChar policy c with
        | false =>
          have got : RustParserLeaves.parseEscape policy false s.state.input (i + 1) =
              .error ⟨.nonAlphabetLiteral, sourceSpan s.state.input i (i + 1 + 1)⟩ := by
            simp [runLeaf, answer, RustParserLeaves.literal, allows]
          rw [ParserSites.escapeAt, recursive_error _ _ _ _ got]
          simp [allows, ParserSites.annotate, RustParserRecursive.nextChar, read]
        | true =>
          have got : RustParserLeaves.parseEscape policy false s.state.input (i + 1) =
              .ok ⟨.literal c, sourceSpan s.state.input i (i + 1 + 1), i + 1 + 1⟩ := by
            simp [runLeaf, answer, RustParserLeaves.literal, allows]
          rw [ParserSites.escapeAt, recursive_literal _ _ _ _ _ _ got]
          simp [allows, ParserSites.annotate]

def dispatch (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) : Result Parsed :=
  match im.cls.cursor.lexical.parser.base.atom.select.target e.character with
  | 16 => classNode im a policy s i
  | 14 => escapeNode im a policy s i
  | _ => ClassRoute.dispatch im.cls a policy s alt i next e

theorem dispatch_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i next : Nat) (e : Entry) :
    dispatch im a policy s alt i next e = ClassRoute.dispatch im.cls a policy s alt i next e := by
  unfold dispatch
  split
  · rename_i classArm
    rw [ClassRoute.dispatch, ite_eq_left classArm, class_node_exact]
  · rename_i escapeArm
    have notClass : im.cls.cursor.lexical.parser.base.atom.select.target e.character ≠ 16 := by
      rw [escapeArm]
      decide
    have notLiteral : im.cls.cursor.lexical.parser.base.atom.select.target e.character ≠ 9 := by
      rw [escapeArm]
      decide
    rw [ClassRoute.dispatch, ite_eq_right notClass, CursorRoute.dispatch, ite_eq_right notLiteral,
      escape_node_exact]
    unfold ClassEscape.dispatch rules
    dsimp only
    rw [escapeArm]
    rfl
  · rfl

def atom (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let program := im.cls.cursor.lexical.parser.base.atom
  match CursorRoute.bump im.cls.cursor.program {s.state with pos := i} with
  | some ⟨none, _, _⟩ =>
    if Parser.branchTarget program.initial "1" = some 6 then .error (Atom.missing s.state.input i)
    else .error (abortAt s.state.input i)
  | some ⟨some e, next, _⟩ =>
    if Parser.branchTarget program.initial "0" = some 5 then dispatch im a policy s alt i next e
    else .error (abortAt s.state.input i)
  | none => .error (abortAt s.state.input i)

theorem atom_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready)
    (alt : Nat → Result Parsed) :
    atom im a policy s alt = ClassRoute.atom im.cls a policy s alt := by
  funext i
  simp only [atom, ClassRoute.atom, dispatch_exact im a policy s alt]
  cases CursorRoute.bump im.cls.cursor.program {s.state with pos := i} with
  | none => rfl
  | some hit =>
    cases hit with
    | mk item next trace => cases item <;> rfl

def layer (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => ClassRoute.layer im.cls a policy s 0
  | n + 1 =>
    let prev := layer im a policy s n
    ⟨atom im a policy s prev.alt,
      CursorRoute.sequenceStep im.cls.cursor policy s.state prev.leaf prev.cat,
      CursorRoute.branches im.cls.cursor s.state prev.cat prev.branches,
      CursorRoute.alternate im.cls.cursor s.state prev.cat prev.branches⟩

theorem all_depths (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) (n : Nat) :
    layer im a policy s n = ClassRoute.layer im.cls a policy s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ClassRoute.layer, ih]
    simp only [atom_exact im a policy s]

def recurse (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    recurse im a policy s = ClassRoute.recurse im.cls a policy s := by
  simp only [recurse, ClassRoute.recurse, all_depths im a policy s]
  rfl

def inner (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    Option (Except FrontendError Parsed) := do
  let parser := im.cls.cursor.lexical.parser.base
  match recurse im a policy s with
  | .error e =>
    if Parser.branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result, pos) =>
    if Parser.branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← CursorRoute.peek im.cls.cursor.program {s.state with pos}
      match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Image mir) (a : Address) (policy : Policy) (s : ClassRoute.Ready) :
    inner im a policy s = ClassRoute.inner im.cls a policy s := by
  simp only [inner, ClassRoute.inner, recurse_exact im a policy s]
  rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    match ← inner im MatchRelB2MirEndpoint.defaultAddress cfg.policy (ClassRoute.boot im.cls input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted im.cls.cursor.lexical.parser.base.parser e)
  else none

theorem substitute (im : Image mir) (cfg : NativeConfig) (input : String) :
    parse im cfg input = ClassRoute.parse im.cls cfg input := by
  unfold parse ClassRoute.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width, dite_eq_left width, inner_exact]
    cases ClassRoute.inner im.cls MatchRelB2MirEndpoint.defaultAddress cfg.policy
      (ClassRoute.boot im.cls input width) with
    | none => rfl
    | some result => cases result <;> rfl
  · rw [dite_eq_right width, dite_eq_right width]

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (Parse.run cfg input) :=
  (substitute im cfg input).trans (ClassRoute.parse_exact im.cls cfg input width)

open SourceRelation (FrontendFailure frontendFailure)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)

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

theorem read_exact (im : Image mir) (cfg : NativeConfig) (x : Request) :
    read im cfg x = ClassRoute.read im.cls cfg x := by
  cases x <;> simp only [read, ClassRoute.read, substitute] <;> rfl

end RegexRel.SourceMatch.Trust.EscapeRoute
