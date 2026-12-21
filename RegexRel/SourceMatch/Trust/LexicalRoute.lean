module

public import RegexRel.SourceMatch.Trust.ClassEscape

/-!
The normal-return projection of Parser::literal_expr follows the printed
basic blocks. It reads the promoted alphabet, branches, cast threshold,
format template, hint, error kind and span fields from the library MIR.
The caller uses the returned Expr or FrontendError before advancing the
recursive parser. Char Debug is a service and String conversion, format
allocation and cleanup use their ordinary-return, content-level contracts.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LexicalRoute

open _root_.RegexRel.SourceMatch.Trust.Parser (branchPairs branchTarget literalBetween uniqueLine)
open PublicPin (Body pin27974 pin28317 pin33053 pin53573 pin53612 pin53628
  pin56131 pin57159 pin57271)
open RustAstAdapter (Expr Span)
open RustParserStream (bump sourceSpan)
open RustParserRecursive (Parsed)
open RegexSourceLanguage (Policy)
open MatchRelA4Unsupported (FrontendError ErrorKind FrontendImage errorNew withHint)
open MatchRelB2MirEndpoint (Address)
open MatchRelG3RawNfa (NativeConfig)
open ParserSites (Result Layer)

structure Template where
  before : String
  after : String
  deriving DecidableEq

def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def bytes : List Char → Option (List Nat)
  | '\\' :: 'x' :: hi :: lo :: rest => do
    let h ← hex hi
    let l ← hex lo
    return (h * 16 + l) :: (← bytes rest)
  | '\\' :: 'n' :: rest => (bytes rest).map (10 :: ·)
  | '\\' :: 'r' :: rest => (bytes rest).map (13 :: ·)
  | '\\' :: 't' :: rest => (bytes rest).map (9 :: ·)
  | '\\' :: '\\' :: rest => (bytes rest).map (92 :: ·)
  | '\\' :: '"' :: rest => (bytes rest).map (34 :: ·)
  | '\\' :: _ => none
  | c :: rest => if c.toNat < 128 then (bytes rest).map (c.toNat :: ·) else none
  | [] => some []

/-- The selected MIR formatter uses a short byte literal, a single
default Debug argument and a second short literal. Read the actual
length prefixes and require that the trailing byte is the terminator. -/
def shortLiteral (data : List Nat) : Option (String × List Nat) := do
  let n :: more := data | none
  let piece := more.take n
  if n = 0 || 127 < n || piece.length != n || !piece.all (· < 128) then none
  else some (String.ofList (piece.map Char.ofNat), more.drop n)

def readTemplate (expected : Nat) (encoded : String) : Option Template := do
  let data ← bytes encoded.toList
  if data.length != expected then none else
    let (before, 192 :: rest) ← shortLiteral data | none
    let (after, [0]) ← shortLiteral rest | none
    return ⟨before, after⟩

def code (body : Body) (rows : List String) : List String :=
  Artifact.rows (body.codeAt rows)

def operand (lines : List String) (leading trailing : String) : Option String :=
  (uniqueLine lines leading).bind (fun line => literalBetween line leading trailing)

def switch (targets : List (String × Nat)) (decision : Bool) : Option Nat :=
  match branchTarget targets (if decision then "1" else "0") with
  | some label => some label
  | none => branchTarget targets "otherwise"

structure Program where
  alphabet : Alphabet
  alphabetReturn : Nat
  alphabetBranch : List (String × Nat)
  cutoff : Nat
  scalarBranch : List (String × Nat)
  debugReturn : Nat
  template : Template
  argumentsReturn : Nat
  formatReturn : Nat
  mustUseReturn : Nat
  errorKind : ErrorKind
  startField : Nat
  stopField : Nat
  unsupportedReturn : Nat
  hint : String
  hintReturn : Nat
  errorJoin : Nat
  exprReturn : Nat
  exprJoin : Nat
  deriving DecidableEq

def canonical : Program := ⟨.ascii, 1, [("0", 10), ("otherwise", 2)], 127,
  [("0", 10), ("otherwise", 3)], 4,
  ⟨"non-ASCII literal ", " is outside the configured ASCII alphabet"⟩, 5, 6, 7,
  .unsupported, 0, 1, 8, "use --alphabet unicode to analyze this literal", 9, 12, 11, 12⟩

def candidateRows (rows : List String) : Option Program := do
  let literal := code pin57159 rows
  let promoted := code pin57271 rows
  let unsupported := code pin53612 rows
  let constructor := code pin53573 rows
  let alphabet : Alphabet ← match ← operand promoted "        _1 = Alphabet::" ";" with
    | "Ascii" => some .ascii
    | "Unicode" => some .unicode
    | _ => none
  let alphabetReturn ← ClassEscape.continuation literal
    "_4 = <Alphabet as PartialEq>::eq(move _5, move _6)"
  let cutoff ← (← operand literal "        _7 = Gt(move _8, const " "_u32);").toNat?
  if cutoff ≥ 2 ^ 32 then none else
    let debugReturn ← ClassEscape.continuation literal
      "_17 = core::fmt::rt::Argument::<'_>::new_debug::<char>(copy _23)"
    let [width, target] := (← operand literal "        _13 = Arguments::<'_>::new::<"
      ", unwind unreachable];").splitOn ", 1>(move _18, copy _19) -> [return: bb" | none
    let template ← readTemplate (← width.toNat?) (← operand literal "        _18 = const b\"" "\";")
    let kind : ErrorKind ← match ← operand unsupported "        _3 = FrontendErrorKind::" ";" with
      | "Unsupported" => some .unsupported
      | "Syntax" => some .syntax
      | _ => none
    let start ← (← operand constructor "        _5 = copy (_3." ": usize);").toNat?
    let stop ← (← operand constructor "        _6 = copy (_3." ": usize);").toNat?
    let [hint, hintRet] := (← operand literal
      "        _9 = FrontendError::with_hint::<&str>(move _10, const \""
      ", unwind unreachable];").splitOn "\") -> [return: bb" | none
    let [errEnd, exprEnd] := literal.filter (fun line : String => line.startsWith "        goto -> bb") | none
    let joinLabel := fun line => (literalBetween line "        goto -> bb" ";").bind String.toNat?
    return ⟨alphabet, alphabetReturn, ← branchPairs literal 4, cutoff, ← branchPairs literal 7,
      debugReturn, template, ← target.toNat?,
      ← ClassEscape.continuation literal "_12 = format(move _13)",
      ← ClassEscape.continuation literal "_11 = must_use::<std::string::String>(move _12)",
      kind, start, stop,
      ← ClassEscape.continuation literal
        "_10 = FrontendError::unsupported::<std::string::String>(move _11, copy _3)",
      hint, ← hintRet.toNat?, ← joinLabel errEnd,
      ← ClassEscape.continuation literal "_20 = Expr::new(move _21, copy _3)",
      ← joinLabel exprEnd⟩

def candidate (mir : String) : Option Program := candidateRows (Artifact.rows mir)

def bodies : List Body :=
  [pin27974, pin28317, pin33053, pin53573, pin53612, pin53628, pin56131, pin57159, pin57271]

/-- Every capture containing these bodies gives the same decoded
operands. The rest of the image is immaterial to this extraction. -/
theorem candidate_invariant {mir other : String}
    (bound : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows mir))
    (more : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows other)) :
    candidate mir = candidate other := by
  have same (body : Body) (member : body ∈ bodies) :
      body.codeAt (Artifact.rows mir) = body.codeAt (Artifact.rows other) :=
    (bound body member).code.trans (more body member).code.symm
  unfold candidate candidateRows code
  rw [same pin57159 (by simp [bodies]), same pin57271 (by simp [bodies]),
    same pin53612 (by simp [bodies]), same pin53573 (by simp [bodies])]

/-- The operands decoded above drive execution. The full body check
also binds the remaining statements, local operands and return edges. -/
structure Image (mir : String) where
  parser : ClassEscape.Image mir
  program : Program
  extracted : candidate mir = some program
  expected : program = canonical
  bound : ∀ body ∈ bodies, PublicPin.Bound body (Artifact.rows mir)

variable {mir : String}

def attach (base : ClassEscape.Image mir) : Option (Image mir) := do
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

def decode (mir : String) : Option (Image mir) :=
  (ClassEscape.decode mir).bind attach

/-- A live register payload at a basic block entry. The saved arguments
retain the original _2 and _3 throughout the call. -/
inductive Live where
  | args
  | equality (same : Bool)
  | debugChar (c : Char)
  | formatArgs (template : Template) (c : Char)
  | formatted (message : String)
  | usedMessage (message : String)
  | unhinted (e : FrontendError)
  | hinted (e : FrontendError)
  | expr (value : Expr)
  | result (r : Except FrontendError Expr)

inductive Transition where
  | jump (label : Nat) (live : Live)
  | returned (r : Except FrontendError Expr)

def runBlock (p : Program) (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    Nat → Live → Option Transition
  | 0, .args =>
    some (.jump p.alphabetReturn (.equality (decide (policy.alphabet = p.alphabet))))
  | 1, .equality same => (switch p.alphabetBranch same).map (fun label => .jump label .args)
  | 2, .args =>
    let codepoint := c.toNat.toUInt32.toNat
    (switch p.scalarBranch (decide (p.cutoff < codepoint))).map (fun label => .jump label .args)
  | 3, .args => some (.jump p.debugReturn (.debugChar c))
  | 4, .debugChar ch => some (.jump p.argumentsReturn (.formatArgs p.template ch))
  | 5, .formatArgs template ch =>
    some (.jump p.formatReturn (.formatted (template.before ++ debug ch ++ template.after)))
  | 6, .formatted message => some (.jump p.mustUseReturn (.usedMessage message))
  | 7, .usedMessage message =>
    let fields : FrontendImage := ⟨p.startField, p.stopField, ""⟩
    if p.startField < 2 ∧ p.stopField < 2 then
      some (.jump p.unsupportedReturn (.unhinted (errorNew fields p.errorKind id message
        (MatchCLI.place span))))
    else none
  | 8, .unhinted e => some (.jump p.hintReturn (.hinted (withHint id e p.hint)))
  | 9, .hinted e => some (.jump p.errorJoin (.result (.error e)))
  | 10, .args => some (.jump p.exprReturn (.expr (.literal (RustDebugChar.ofChar c) span)))
  | 11, .expr value => some (.jump p.exprJoin (.result (.ok value)))
  | 12, .result r => some (.returned r)
  | _, _ => none

def runBlocks (p : Program) (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    Nat → Nat → Live → List Nat → Option (List Nat × Except FrontendError Expr)
  | 0, _, _, _ => none
  | fuel + 1, label, live, visited =>
    match runBlock p debug policy c span label live with
    | none => none
    | some (.jump next payload) => runBlocks p debug policy c span fuel next payload (label :: visited)
    | some (.returned r) => some ((label :: visited).reverse, r)

def execute (p : Program) (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    Nat → Nat → Live → Option (List Nat × Except FrontendError Expr) :=
  fun fuel label live => runBlocks p debug policy c span fuel label live []

def eval (p : Program) (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    Option (Except FrontendError Expr) :=
  (execute p debug policy c span 13 0 .args).map Prod.snd

/-- Each path terminates in the exact literal or diagnostic assembled
by the decoded operations, including the original span. -/
theorem execution_exact (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    execute canonical debug policy c span 13 0 .args =
      some (if policy.alphabet = .ascii then
        if 127 < c.toNat then
          ([0,1,2,3,4,5,6,7,8,9,12],
            .error ⟨.unsupported,
              "non-ASCII literal " ++ debug c ++ " is outside the configured ASCII alphabet",
              MatchCLI.place span, some "use --alphabet unicode to analyze this literal"⟩)
        else ([0,1,2,10,11,12], .ok (.literal (RustDebugChar.ofChar c) span))
      else ([0,1,10,11,12], .ok (.literal (RustDebugChar.ofChar c) span))) := by
  by_cases same : policy.alphabet = .ascii
  · have first : runBlock canonical debug policy c span 0 .args =
        some (.jump 1 (.equality true)) := by simp [runBlock, canonical, same]
    rw [execute, runBlocks, first]
    change runBlocks canonical debug policy c span 12 1 (.equality true) [0] = _
    have selected : runBlock canonical debug policy c span 1 (.equality true) =
        some (.jump 2 .args) := rfl
    rw [runBlocks, selected]
    change runBlocks canonical debug policy c span 11 2 .args [1, 0] = _
    by_cases large : 127 < c.toNat
    · have compare : runBlock canonical debug policy c span 2 .args =
          some (.jump 3 .args) := by simp [runBlock, canonical, switch, branchTarget, large]
      rw [runBlocks, compare, ite_eq_left same, ite_eq_left large]; rfl
    · have compare : runBlock canonical debug policy c span 2 .args =
          some (.jump 10 .args) := by simp [runBlock, canonical, switch, branchTarget, large]
      rw [runBlocks, compare, ite_eq_left same, ite_eq_right large]; rfl
  · have first : runBlock canonical debug policy c span 0 .args =
        some (.jump 1 (.equality false)) := by simp [runBlock, canonical, same]
    rw [execute, runBlocks, first, ite_eq_right same]; rfl

/-- Every normal return, including the ASCII rejection, exposes its
complete control path through the thirteen-block literal callee. -/
theorem exact_trace (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    (execute canonical debug policy c span 13 0 .args).map Prod.fst =
      some (if policy.alphabet = .ascii then
        if 127 < c.toNat then [0,1,2,3,4,5,6,7,8,9,12] else [0,1,2,10,11,12]
      else [0,1,10,11,12]) := by
  rw [execution_exact]
  by_cases same : policy.alphabet = .ascii <;> by_cases large : 127 < c.toNat <;> simp [same, large]

/-- For every scalar and span, the limited alphabet and checked comparison
select a fully constructed, hinted error or the original literal. -/
theorem eval_fields (debug : Char → String) (policy : Policy) (c : Char) (span : Span) :
    eval canonical debug policy c span =
      some (if policy.alphabet = .ascii ∧ 127 < c.toNat then
        .error ⟨.unsupported,
          "non-ASCII literal " ++ debug c ++ " is outside the configured ASCII alphabet",
          MatchCLI.place span, some "use --alphabet unicode to analyze this literal"⟩
      else .ok (.literal (RustDebugChar.ofChar c) span)) := by
  rw [eval, execution_exact]
  by_cases same : policy.alphabet = .ascii <;> by_cases large : 127 < c.toNat <;> simp [same, large]

theorem exact_literal (image : Image mir) (policy : Policy) (c : Char) (span : Span) :
    eval image.program MatchCLI.showChar policy c span =
      some ((MatchRelB2MirLiteralCaptured.captured.run policy c span).mapError
        MatchRelG3Lift.publicError) := by
  rw [image.expected, eval_fields, MatchRelB2MirLiteralCaptured.captured_literal]
  have test : MatchRelB2MirLiteral.standard.rejects policy c = true ↔
      policy.alphabet = .ascii ∧ 127 < c.toNat := by
    by_cases same : policy.alphabet = .ascii <;> by_cases wide : 127 < c.toNat <;>
      simp [MatchRelB2MirLiteral.LiteralPlan.rejects, MatchRelB2MirLiteral.standard, same, wide]
  cases observed : MatchRelB2MirLiteral.standard.rejects policy c with
  | false =>
    have allowed : ¬(policy.alphabet = .ascii ∧ 127 < c.toNat) := by
      intro rejected
      cases observed.symm.trans (test.mpr rejected)
    rw [MatchRelB2MirLiteral.LiteralPlan.run, observed, ite_eq_right allowed]; rfl
  | true =>
    rw [MatchRelB2MirLiteral.LiteralPlan.run, observed, ite_eq_left (test.mp observed)]; rfl

def ordinary (p : Program) (routes : ClassEscape.Routes) (policy : Policy)
    (s : String) (i : Nat) (c : Char) : Result Parsed :=
  let span := sourceSpan s i (i + 1)
  if routes.atomSpan = 69 ∧ routes.atomReturn = 71 then
    match eval p MatchCLI.showChar policy c span with
    | some (.ok e) => .ok ⟨e, i + 1⟩
    | some (.error e) =>
      if e.kind = .unsupported ∧ e.hint = some (MatchCLI.hint .unicode) then
        .error (ParserSites.decline .nonAlphabetLiteral ⟨e.location.start, e.location.stop⟩
          e.message .unicode)
      else .error (ParserSites.abortAt s i)
    | none => .error (ParserSites.abortAt s i)
  else .error (ParserSites.abortAt s i)

theorem ordinary_exact (image : Image mir) (policy : Policy) (s : String) (i : Nat) (c : Char) :
    ordinary image.program image.parser.routes policy s i c =
      ClassEscape.ordinary image.parser.routes image.parser.base.atom.escapes policy s i c := by
  rw [image.parser.expected,ClassEscape.escape_program image.parser,ClassEscape.ordinary_exact]
  have site : ClassEscape.canonical.atomSpan = 69 ∧ ClassEscape.canonical.atomReturn = 71 :=
    ⟨rfl, rfl⟩
  simp only [ordinary, exact_literal image, MatchRelB2MirFullParser.literalNode,
    MatchRelB2MirLiteralCaptured.captured_literal, ite_eq_left site]
  cases observed : MatchRelB2MirLiteral.standard.rejects policy c with
  | false =>
    have value : MatchRelB2MirLiteral.standard.run policy c (sourceSpan s i (i + 1)) =
        .ok (.literal (RustDebugChar.ofChar c) (sourceSpan s i (i + 1))) := by
      rw [MatchRelB2MirLiteral.LiteralPlan.run, observed]; rfl
    rw [value]; rfl
  | true =>
    have value : MatchRelB2MirLiteral.standard.run policy c (sourceSpan s i (i + 1)) =
        .error ⟨.unsupported, MatchCLI.outside c, sourceSpan s i (i + 1),
          some (MatchCLI.hint .unicode)⟩ := by
      rw [MatchRelB2MirLiteral.LiteralPlan.run, observed]; rfl
    rw [value]; rfl

/-- The existing selector and all other atom paths are retained. This
replacement is recursive, including ordinary literals inside groups. -/
def dispatch (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) (c : Char) : Result Parsed :=
  if image.parser.base.atom.select.target c = 9 then
    ordinary image.program image.parser.routes policy s i c
  else ClassEscape.dispatch image.parser address policy s alt i c

theorem dispatch_exact (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) (c : Char) :
    dispatch image address policy s alt i c = ClassEscape.dispatch image.parser address policy s alt i c := by
  by_cases ordinaryArm : image.parser.base.atom.select.target c = 9
  · rw [dispatch, ite_eq_left ordinaryArm, ordinary_exact]
    simp [ClassEscape.dispatch, ordinaryArm]
  · simp [dispatch, ordinaryArm]

def atom (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) (i : Nat) : Result Parsed :=
  let p := image.parser.base.atom
  match (bump s i).1 with
  | none =>
    if branchTarget p.initial "1" = some 6 then .error (Atom.missing s i)
    else .error (ParserSites.abortAt s i)
  | some first =>
    if branchTarget p.initial "0" = some 5 then dispatch image address policy s alt i first.character
    else .error (ParserSites.abortAt s i)

theorem atom_exact (image : Image mir) (address : Address) (policy : Policy) (s : String)
    (alt : Nat → Result Parsed) :
    atom image address policy s alt = ClassEscape.atom image.parser address policy s alt := by
  funext i
  simp only [atom, ClassEscape.atom, dispatch_exact]; rfl

def layer (image : Image mir) (address : Address) (policy : Policy) (input : String) : Nat → Layer
  | 0 => ClassEscape.layer image.parser address policy input 0
  | n + 1 =>
    let prev := layer image address policy input n
    let base := image.parser.base
    ⟨atom image address policy input prev.alt,
      RecursiveParser.sequenceStep base policy input prev.leaf prev.cat,
      Parser.Alternation.branches base.parser.alternation input prev.cat prev.branches,
      Parser.Alternation.alternate base.parser.alternation input prev.cat prev.branches⟩

theorem all_depths (image : Image mir) (address : Address) (policy : Policy) (input : String)
    (n : Nat) : layer image address policy input n = ClassEscape.layer image.parser address policy input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer, ClassEscape.layer, ih]
    simp only [atom_exact]

def recurse (image : Image mir) (address : Address) (policy : Policy)
    (s : Parser.Cursor.State) : Except FrontendError (Parsed × Nat) :=
  match (layer image address policy s.input (6 * (s.input.toList.length + 1))).alt s.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x, x.next)

theorem recurse_exact (image : Image mir) (address : Address) (policy : Policy) :
    recurse image address policy = ClassEscape.recurse image.parser address policy := by
  funext s
  simp only [recurse, ClassEscape.recurse, all_depths]
  rfl

def parse (image : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) :=
  Parser.run image.parser.base.parser (recurse image MatchRelB2MirEndpoint.defaultAddress cfg.policy)
    (RecursiveParser.Anchors.run image.parser.base.boundary) input

theorem substitute (image : Image mir) (cfg : NativeConfig) (input : String) :
    parse image cfg input = ClassEscape.parse image.parser cfg input := by
  simp only [parse, ClassEscape.parse, ClassEscape.run, recurse_exact]

theorem parse_exact (image : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2 ^ 64) :
    parse image cfg input = some (Parse.run cfg input) :=
  (substitute image cfg input).trans (ClassEscape.parse_exact image.parser cfg input width)

open SourceRelation (FrontendFailure frontendFailure)
open RelationModel (Request)
open RegexScalarCodec (QueryInput)

/-- Both operands use the substituted literal helper. An error from the
left operand returns before the second parser invocation. -/
def read (image : Image mir) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty input => do
    match ← parse image cfg input with
    | .error e => return .error (frontendFailure .regex e)
    | .ok value => return .ok (.single (.source input value.expr))
  | .pair query left right => do
    match ← parse image cfg left with
    | .error e => return .error (frontendFailure .left e)
    | .ok first =>
      match ← parse image cfg right with
      | .error e => return .error (frontendFailure .right e)
      | .ok second => return .ok (.paired query (.source left first.expr) (.source right second.expr))

theorem read_exact (image : Image mir) (cfg : NativeConfig) (request : Request) :
    read image cfg request = ClassEscape.read image.parser cfg request := by
  cases request <;> simp only [read, ClassEscape.read, substitute] <;> rfl

theorem left_failure (image : Image mir) (cfg : NativeConfig) (query : RustSearchMachine.ProductQuery)
    (left right : String) (width : left.utf8ByteSize < 2 ^ 64)
    {e : FrontendError} (failure : Parse.run cfg left = .error e) :
    read image cfg (.pair query left right) = some (.error (frontendFailure .left e)) :=
  (read_exact image cfg _).trans (ClassEscape.left_failure image.parser cfg query left right width failure)

theorem right_failure (image : Image mir) (cfg : NativeConfig) (query : RustSearchMachine.ProductQuery)
    (left right : String) (width : left.utf8ByteSize < 2 ^ 64) (size : right.utf8ByteSize < 2 ^ 64)
    {tree : Parsed} {e : FrontendError}
    (first : Parse.run cfg left = .ok tree) (failed : Parse.run cfg right = .error e) :
    read image cfg (.pair query left right) = some (.error (frontendFailure .right e)) :=
  (read_exact image cfg _).trans
    (ClassEscape.right_failure image.parser cfg query left right width size first failed)

end RegexRel.SourceMatch.Trust.LexicalRoute
