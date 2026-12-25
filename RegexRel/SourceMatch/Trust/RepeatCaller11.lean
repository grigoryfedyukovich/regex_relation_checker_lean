module

public import RegexRel.SourceMatch.Trust.RepeatExec11
public import RegexRel.SourceMatch.Trust.OnlineCursorRepeat
public import RegexRel.SourceMatch.Trust.ErrorBlocks

/-! Admission and online refinement for the braced-repeat caller. The
admitted program executes from the current parser position and consumes
the actual result of its counted-braces call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatCaller11

open PublicPin (Body Bound)
open RepeatCode11 (Brace Consumer Decimal)
open RepeatExec11 (Operands Returned)
open MatchRelG3CliEndpoint (wordMax)
open RegexSourceLanguage (Policy)
open RustParserStream (currentOffset)
open RustParserRecursive (nextChar)
open RustAstAdapter (Expr)
open RustParserRepeat (Bounds)
open ParserSites (Result)

structure Code where
  brace : Brace
  consumer : Consumer
  decimal : Decimal
  deriving DecidableEq, Repr

def Code.canonical : Code := ⟨Brace.canonical, Consumer.canonical, Decimal.canonical⟩

def callees : List Nat := [27974,27985,28317,55812,55859,55894,56047,56067]

def starts : List Nat := 54657 :: 55151 :: callees

def select (bodies : List Body) (first : Nat) : Option Body :=
  bodies.find? (·.first == first)

def readBodies (bodies : List Body) : Option Code := do
  let brace ← select bodies 55151
  let consumer ← select bodies 54657
  guard (brace.occurrences == 1 && consumer.occurrences == 1)
  guard (callees.all fun first =>
    (select bodies first).any fun b => b.occurrences == 1 && RepeatCode11.checkCallee first b)
  let decimal ← select bodies 55894
  return ⟨← RepeatCode11.readBrace brace, ← RepeatCode11.readConsumer consumer,
    ← RepeatCode11.readDecimal decimal⟩

def admit (bodies : List Body) : Bool :=
  match readBodies bodies with
  | none => false
  | some code => decide (code = Code.canonical)

structure Program (rows : List String) where
  code : Code
  bound : GuardMir.check rows starts = true
  decoded : readBodies Fix04.PublicPin.pinBodies = some code
  canonical : code = Code.canonical
  guard : RepeatGuard10.Program rows
  errors : ErrorBlocks.Program
  errorImage : ErrorBlocks.decodeRows rows = some errors
  errorCanonical : errors = ErrorBlocks.canonical

def decode (rows : List String) : Option (Program rows) := do
  if bound : GuardMir.check rows starts = true then
    match read : readBodies Fix04.PublicPin.pinBodies with
    | none => none
    | some code =>
      if exactCode : code = Code.canonical then
        let bounds ← RepeatGuard10.decode rows
        match errors : ErrorBlocks.decodeRows rows with
        | none => none
        | some program =>
          if correct : program = ErrorBlocks.canonical then
            some ⟨code,bound,read,exactCode,bounds,program,errors,correct⟩
          else none
      else none
  else none

def check (rows : List String) : Bool :=
  (decode rows).isSome

theorem Program.admitted {rows : List String} (cert : Program rows) :
    admit Fix04.PublicPin.pinBodies = true := by
  simp [admit, cert.decoded, cert.canonical]

theorem Program.selected {rows : List String} (cert : Program rows) {id : Nat}
    (used : id ∈ starts) :
    ∃ body, select Fix04.PublicPin.pinBodies id = some body ∧ Bound body rows :=
  GuardMir.selected cert.bound used

/-- The native diagnostic constructor receives the span and message
of the reached repeat fault. The explicit hint calls in the braced
callback schemas follow this base constructor. -/
theorem Program.error_exact {rows : List String} (cert : Program rows) (fault : ParserSites.Fault) :
    let error := MatchRelB2MirWire.nativeError fault
    (ErrorBlocks.run cert.errors some error.kind error.message error.span).map ErrorBlocks.Run.error =
      some {error with hint := none} := by
  simp [cert.errorCanonical, ErrorBlocks.run_canonical]

def Program.braces {rows : List String} (cert : Program rows) (p : Policy) (input : String)
    (i : Nat) : Option (Result Returned) :=
  RepeatExec11.braces cert.code.brace cert.code.decimal cert.guard.graph p input i

theorem Program.prefix_exact {rows : List String} (cert : Program rows)
    (p : Policy) (input : String) (i : Nat) (opening : nextChar input i = some '{') :
    RepeatExec11.runPrefix cert.code.brace cert.code.decimal p input i =
      some (RepeatExec11.parsedPrefix p input i) := by
  rw [cert.canonical]
  exact RepeatExec11.prefix_exact p input i opening

theorem Program.braces_exact {rows : List String} (cert : Program rows) (p : Policy)
    (input : String) (i : Nat) (fits : input.utf8ByteSize ≤ wordMax)
    (opening : nextChar input i = some '{') :
    cert.braces p input i =
      some ((ParserSites.braces p input i).map (RepeatExec11.encode input)) := by
  rw [Program.braces, cert.canonical]
  exact RepeatExec11.braces_exact cert.guard p input i fits opening

/-- Execute through the projection at bb24 (or the early residual at
bb23). The caller checks the opening character before invoking bb10. -/
def Program.consume {rows : List String} (cert : Program rows) (p : Policy)
    (input : String) (i : Nat) : Option (Result Returned) :=
  if RepeatExec11.dispatch cert.code.consumer (nextChar input i) = 10 then
    (cert.braces p input i).bind (RepeatExec11.resume cert.code.consumer)
  else none

theorem Program.consume_exact {rows : List String} (cert : Program rows) (p : Policy)
    (input : String) (i : Nat) (fits : input.utf8ByteSize ≤ wordMax)
    (opening : nextChar input i = some '{') :
    cert.consume p input i =
      some ((ParserSites.braces p input i).map (RepeatExec11.encode input)) := by
  rw [Program.consume, opening, cert.canonical]
  change (cert.braces p input i).bind (RepeatExec11.resume Consumer.canonical) = _
  rw [cert.braces_exact p input i fits opening]
  exact RepeatExec11.resume_exact _

/-- Continue at the scalar parser position left by the braced call.
The native byte endpoint serves the span while the live scalar cursor
serves subsequent reads. -/
def continueRepeat (input : String) (body : Expr) (returned : Returned) : Result (Expr × Nat) :=
  match Repetition.suffix Repetition.canonical input returned.next with
  | some f => .error f
  | none => .ok (.repeat body returned.tuple.1 returned.tuple.2.1
      ⟨body.span.start,returned.tuple.2.2⟩,returned.next)

theorem continue_exact (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (body : Expr)
    (b : Bounds) :
    continueRepeat s.state.input body (RepeatExec11.encode s.state.input b) =
      (match OnlineCursorRepeat.suffix Repetition.canonical im s b.next with
       | some f => .error f
       | none => .ok (.repeat body b.lo b.hi
           ⟨body.span.start,ClassEntrySpans.offset s b.next⟩,b.next)) := by
  rw [OnlineCursorRepeat.suffix_exact, ClassEntrySpans.offset_exact]
  unfold continueRepeat
  rw [Repetition.suffix_exact, MatchRelB2MirGrammarRefine.suffix_exact]
  rfl

/-- The actual span join in bb54 uses the opening-byte operand and the
returned endpoint. The online projection follows from the successful
atom's extent and the progress of the counted repeat. -/
def nativeContinue (input : String) (body : Expr) (openingByte : Nat) (returned : Returned) :
    Result (Expr × Nat) :=
  match Repetition.suffix Repetition.canonical input returned.next with
  | some f => .error f
  | none => .ok (.repeat body returned.tuple.1 returned.tuple.2.1
      ⟨min body.span.start openingByte,max body.span.stop returned.tuple.2.2⟩,returned.next)

theorem native_continue_exact (p : Policy) (input : String) (body : Expr)
    (start i : Nat) (b : Bounds) (ordered : start ≤ i)
    (atomSpan : body.span = RustParserStream.sourceSpan input start i)
    (opening : nextChar input i = some '{') (ran : ParserSites.braces p input i = .ok b) :
    nativeContinue input body (currentOffset input i) (RepeatExec11.encode input b) =
      continueRepeat input body (RepeatExec11.encode input b) := by
  have room : i < input.toList.length := by
    have notEnd : RustParserStream.peek input i ≠ none := by
      intro absent
      simp [nextChar, absent] at opening
    exact Nat.lt_of_not_ge (fun after => notEnd ((RustParserStream.end_of_input input i).mpr after))
  have parsed := (ParserSites.braces_eq p input i).symm.trans (congrArg ParserSites.forget ran)
  have later := (RustParserRepeat.braced_progress p input i b room parsed).1
  have lower : body.span.start ≤ currentOffset input i := by
    rw [atomSpan]
    exact (RustParserStream.span_valid input start i ordered).1
  have upper : body.span.stop ≤ currentOffset input b.next := by
    rw [atomSpan]
    exact (RustParserStream.span_valid input i b.next later.le).1
  simp [nativeContinue, continueRepeat, RepeatExec11.encode, RepeatCursor10.toByte,
    Nat.min_eq_left lower, Nat.max_eq_right upper]

/-- Each bump used by the prefix is the projection of the admitted
cursor routine on the collected parser state. -/
theorem online_bump (im : CursorRoute.Image mir) (s : ClassRoute.Ready) (i : Nat) :
    (CursorRoute.bump im.program {s.state with pos := i}).map
        (fun x => (x.item,x.next)) = some (RustParserStream.bump s.state.input i) := by
  rw [CursorRoute.bump_exact im s.state s.entries s.width i]
  cases h : RustParserStream.peek s.state.input i <;> simp [RustParserStream.bump, h]

/-- Stage 11 entry to the online repeat continuation. The existing
nonbraced repeat paths remain in the original decoded online routine. -/
def Program.repeatAt {rows : List String} (cert : Program rows) (im : CursorRoute.Image mir)
    (p : Policy) (s : ClassRoute.Ready) (body : Expr) (i : Nat) : Option (Result (Expr × Nat)) :=
  if RepeatExec11.dispatch cert.code.consumer (OnlineCursorSteps.read im s i) = 10 then
    (cert.consume p s.state.input i).map fun result =>
      result.bind (continueRepeat s.state.input body)
  else some (OnlineCursorRepeat.repeatAt Repetition.canonical im p s body i)

theorem dispatch_10 (look : Option Char) :
    RepeatExec11.dispatch Consumer.canonical look = 10 ↔ look = some '{' := by
  cases look with
  | none => decide
  | some ch =>
    have code (c : Char) (n : Nat) (h : c.toNat = n) :
        ch.toNat = n ↔ ch = c := by rw [← h, Char.toNat_inj]
    change (([(42,13),(43,12),(63,11),(123,10)] : List (Nat × Nat)).lookup ch.toNat).getD 9 =
      10 ↔ some ch = some '{'
    by_cases star : ch = '*'
    · subst ch; decide
    by_cases plus : ch = '+'
    · subst ch; decide
    by_cases question : ch = '?'
    · subst ch; decide
    by_cases brace : ch = '{'
    · subst ch; decide
    · simp [List.lookup, beq_eq_false_iff_ne.mpr (mt (code '*' 42 (by decide)).mp star),
        beq_eq_false_iff_ne.mpr (mt (code '+' 43 (by decide)).mp plus),
        beq_eq_false_iff_ne.mpr (mt (code '?' 63 (by decide)).mp question),
        beq_eq_false_iff_ne.mpr (mt (code '{' 123 (by decide)).mp brace), brace]

theorem wordFits (s : ClassRoute.Ready) : s.state.input.utf8ByteSize ≤ wordMax := by
  have width := s.width
  change s.state.input.utf8ByteSize < 18446744073709551616 at width
  change s.state.input.utf8ByteSize ≤ 18446744073709551615
  omega

/-- Universal online equation, including bound refusals and suffix
diagnostics. No parsed bounds, byte span, or post-brace cursor is an input. -/
theorem Program.repeat_exact {rows : List String} (cert : Program rows)
    (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready) (body : Expr) (i : Nat) :
    cert.repeatAt im p s body i =
      some (OnlineCursorRepeat.repeatAt Repetition.canonical im p s body i) := by
  rw [Program.repeatAt, cert.canonical, OnlineCursorSteps.read_exact,
    show Code.canonical.consumer = Consumer.canonical from rfl]
  split
  · rename_i dispatched
    have opening := (dispatch_10 _).mp dispatched
    have fits := wordFits s
    rw [cert.consume_exact p s.state.input i fits opening, OnlineCursorRepeat.repeatAt]
    simp only [OnlineCursorRepeat.quant_exact, ParserSites.quant, opening, Option.map_some]
    cases ParserSites.braces p s.state.input i with
    | error => rfl
    | ok bounds => exact congrArg some (continue_exact im s body bounds)
  · rfl

/-- The native braced continuation retains the opening offset from
the initial peek for bb53, then joins it with the caller's atom span. -/
def Program.nativeRepeatAt {rows : List String} (cert : Program rows) (p : Policy)
    (input : String) (body : Expr) (i : Nat) : Option (Result (Expr × Nat)) := do
  let start ← RustParserStream.peek input i
  let returned ← cert.consume p input i
  return returned.bind (nativeContinue input body start.offset)

theorem Program.native_repeat_exact {rows : List String} (cert : Program rows)
    (im : CursorRoute.Image mir) (p : Policy) (s : ClassRoute.Ready) (body : Expr)
    (start i : Nat) (ordered : start ≤ i)
    (atomSpan : body.span = RustParserStream.sourceSpan s.state.input start i)
    (opening : nextChar s.state.input i = some '{') :
    cert.nativeRepeatAt p s.state.input body i =
      some (OnlineCursorRepeat.repeatAt Repetition.canonical im p s body i) := by
  have fits := wordFits s
  obtain ⟨entry, read, _⟩ := Option.map_eq_some_iff.mp opening
  have byte : entry.offset = currentOffset s.state.input i := by
    simp [currentOffset, read]
  rw [Program.nativeRepeatAt, read, cert.consume_exact p s.state.input i fits opening,
    OnlineCursorRepeat.repeatAt, OnlineCursorRepeat.quant_exact]
  simp only [Bind.bind, Option.bind_some, ParserSites.quant, opening, byte]
  cases ran : ParserSites.braces p s.state.input i with
  | error => rfl
  | ok b =>
    have continuation := native_continue_exact p s.state.input body start i b ordered atomSpan opening ran
    exact congrArg some (continuation.trans (continue_exact im s body b))

end RegexRel.SourceMatch.Trust.RepeatCaller11
