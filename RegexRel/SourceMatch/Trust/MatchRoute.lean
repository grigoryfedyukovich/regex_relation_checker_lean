module

public import RegexRel.SourceMatch.Trust.Frontend
public import RegexRel.SourceMatch.Fix04.PublicPinBodies

/-!
# Executing the canonical Match entry from the same capture

The forward decoder projects the pinned rustc layout into analyzer instructions
and report arms. Incoming data, branch destinations, timer roles, cleanup targets,
verdict, witness allocation, diagnostic bytes and the relation name are read from
the actual rows. Independent checks of the complete bodies and the projected
instructions fail closed. Execution uses the projections, including at parse
failure and during report construction. The admitted layout is version specific.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MatchRoute

open MatchRelG3Analyze (Step Subject Phase Cleanup captured contract)
open MatchRelA4MatchReport (Branch Image capturedReport)
open MatchRelG3ApiEntry (defaultBackend)
open MatchRelG3Lift (Wire convert checked)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (pinnedGate rejectResult)
open RustNfaArena (Resources Nfa)

abbrev Rows := Array String

set_option maxRecDepth 8192 in
def analyzeBody : PublicPin.Body := Fix04.PublicPin.pinBodies[30]'(by decide)

/-- Block numbers in the conditional machine. Both guard-success paths
contract to their continuation. The refusal blocks have no Step projection. -/
def projectedLabel : Nat → Option Nat
  | 12 | 15 => some 12
  | 17 => some 13
  | 18 => some 14
  | 19 | 22 => some 15
  | 24 => some 16
  | 25 => some 17
  | 26 => some 18
  | 27 => some 19
  | 28 => some 20
  | 29 => some 21
  | 30 => some 22
  | 31 => some 23
  | 32 => some 24
  | 33 => some 25
  | 34 => some 26
  | n => if n < 12 then some n else none

def line (rows : Rows) (n : Nat) : Option String := do
  guard (0 < n)
  return (← rows[n-1]?).trimAscii.copy

def targets (rows : Rows) (n : Nat) (opcode : String) : Option (List Nat) := do
  let text ← line rows n
  guard (text.contains opcode)
  (PublicPin.Block.destinations ⟨[],text⟩).mapM id

def next (rows : Rows) (n : Nat) (opcode : String) : Option Nat := do
  let [dst] ← targets rows n opcode | none
  return dst

def register (text : String) (op : String) (arg : Nat) : Option String := do
  let [_,tail] := text.splitOn (op ++ "(") | none
  let args ← (tail.splitOn ")").head?
  (args.splitOn ", ")[arg]?

def subject (rows : Rows) (n : Nat) (op : String) (arg : Nat) : Option Subject := do
  match ← register (← line rows n) op arg with
  | "copy _1" => some .pattern
  | "copy _2" => some .input
  | _ => none

def stamp (text : String) : Option Phase :=
  match text with
  | "_5" | "_22" | "_18" => some .parse
  | "_36" | "_39" => some .build
  | _ => none

def clock (rows : Rows) (n : Nat) : Option Phase := do
  let [dst,_] := (← line rows n).splitOn " = " | none
  stamp dst

def duration (rows : Rows) (arg : Nat) : Option Phase := do
  let r ← register (← line rows 76206) "report_from_match_outcome" arg
  let ["",src] := r.splitOn "copy " | none
  stamp src

def cleanup (rows : Rows) (n : Nat) : Option Cleanup := do
  match ← register (← line rows n) "drop" 0 with
  | "_37" => some .graph
  | "_6" => some .expression
  | "_55" => some .report
  | _ => none

def literal (rows : Rows) (n : Nat) : Option String := do
  let [_,s,";"] := (← line rows n).splitOn "\"" | none
  return s

/-- Decode the parse exits and the observation path that passes each guard.
The complete body check includes the guard calls, their operands, the selected
continuations and both refusal arms. On the dispatch edge the native call
uses the remaining configuration. The projection keeps dispatch as a
service call; it does not compute the remaining budget. -/
def analyzer (rows : Rows) : Option (Array MatchRelG3Analyze.Step) := do
  guard (analyzeBody.check rows.toList)
  let edge (n : Nat) (op : String) := (next rows n op).bind projectedLabel
  let arms (n : Nat) (op : String) := (targets rows n op).bind (·.mapM projectedLabel)
  let [ok,bad,invalid] ← arms 76079 "switchInt(move _8)" | none
  let [ordinary,declined] ← arms 76101 "switchInt(move _12)" | none
  let [pass,fail,dead] ← arms 76221 "switchInt(move _61)" | none
  guard ((← line rows 76083) == "unreachable;")
  guard ((← line rows 76106) == "_16 = Query::Match;")
  guard ((← line rows 76252) == "return;")
  return #[
    .start (← clock rows 76070) (← edge 76070 "Instant::now"),
    .parse (← subject rows 76074 "parse" 0) (← edge 76074 "parse("),
    .parseBranch ok bad invalid,
    .unreachable,
    .classify (← edge 76090 "PartialEq>::eq"),
    .readTime (← clock rows 76097) (← edge 76097 "Instant::elapsed"),
    .classifyBranch ordinary declined,
    .readTime (← clock rows 76109) (← edge 76109 "Instant::elapsed"),
    .convertError (← edge 76114 ">::into"),
    .unsupported .matchQuery (← literal rows 76107) (← edge 76118 "unsupported_report"),
    .success (← edge 76123 "goto"),
    .jump (← edge 76128 "goto"),
    .start (← clock rows 76154) (← edge 76154 "Instant::now"),
    .compile (← edge 76164 "Nfa::from_expr"),
    .readTime (← clock rows 76169) (← edge 76169 "Instant::elapsed"),
    .dispatch (← subject rows 76191 "match_input" 3) (← edge 76191 "match_input"),
    .report (← subject rows 76206 "report_from_match_outcome" 1)
      (← duration rows 4) (← duration rows 5) (← edge 76206 "report_from_match_outcome"),
    .validate (← subject rows 76212 "validate_match_witness" 2) (← edge 76212 "validate_match_witness"),
    .tryBranch (← edge 76216 "Try>::branch"),
    .checkBranch pass fail dead,
    .successCleanup (← cleanup rows 76227) (← edge 76227 "drop"),
    .residual (← edge 76232 "from_residual"),
    .cleanup (← cleanup rows 76236) (← edge 76236 "drop"),
    .cleanup (← cleanup rows 76240) (← edge 76240 "drop"),
    .cleanup (← cleanup rows 76244) (← edge 76244 "drop"),
    .cleanup (← cleanup rows 76248) (← edge 76248 "drop"),
    .finish]

def verdict (rows : Rows) (n : Nat) : Option MatchCLI.Status := do
  let [_,value] := (← line rows n).splitOn " = Verdict::" | none
  match value with
  | "Yes;" => some .yes
  | "No;" => some .no
  | "Unknown;" => some .unknown
  | _ => none

def arm (rows : Rows) (bb : Nat) : Option Branch := do
  guard (2 ≤ bb && bb ≤ 6)
  let start := 15213 + 7 * (bb - 2)
  let result ← verdict rows start
  let tuple ← if (← line rows (start + 1)).endsWith "::<Witness>::None;" then
      pure (start + 2)
    else do
      guard ((← line rows (start + 1)).contains "&(_3.1:")
      guard ((← next rows (start + 2) ">::clone") == 7)
      guard ((← next rows 15247 "::map::<Witness") == 8)
      guard ((← line rows 15370).contains "Witness::new::<&str>(copy _2, const report::relation::IN_LANGUAGE)")
      pure 15251
  let [_,name,", const ",msg,");"] := (← line rows tuple).splitOn "\"" | none
  guard ((← next rows (tuple + 1) "goto") == 9)
  return ⟨result,tuple == 15251,name,msg⟩

def reports (rows : Rows) : Option Image := do
  let [found,exhausted,limit,timeout,unsupported,1] ← targets rows 15205 "switchInt(move _13)" | none
  let [16,13] ← targets rows 15277 "switchInt(move _31)" | none
  guard ((← line rows 64025).startsWith "const IN_LANGUAGE: &str = const ")
  return ⟨← arm rows found,← arm rows exhausted,← arm rows limit,← arm rows timeout,
    ← arm rows unsupported,← verdict rows 15359,← literal rows 64025⟩

deriving instance DecidableEq for MatchRelA4MatchReport.Branch
deriving instance DecidableEq for MatchRelA4MatchReport.Image

namespace ValueEq

open MatchRelA4BaseReport (Value)

mutual
def value (a b : Value) : Decidable (a = b) := by
  cases a <;> cases b <;> try (apply isFalse; intro h; cases h; done)
  all_goals try exact .isTrue rfl
  all_goals simp
  all_goals first | infer_instance | exact values _ _
def values (a b : List Value) : Decidable (a = b) := by
  cases a with
  | nil => cases b <;> first | exact .isTrue rfl | exact .isFalse (by intro h; cases h)
  | cons h t =>
    cases b with
    | nil => exact .isFalse (by intro h; cases h)
    | cons i u =>
      match value h i, values t u with
      | .isTrue same,.isTrue rest => exact .isTrue (by rw [same,rest])
      | .isFalse diff,_ => exact .isFalse (fun eq => diff (List.cons.inj eq).1)
      | _,.isFalse diff => exact .isFalse (fun eq => diff (List.cons.inj eq).2)
end
end ValueEq

instance : DecidableEq MatchRelA4BaseReport.Value := ValueEq.value
deriving instance DecidableEq for MatchRelA4BaseReport.Operand
deriving instance DecidableEq for MatchRelA4BaseReport.Assignment
deriving instance DecidableEq for MatchRelA4BaseReport.Call
deriving instance DecidableEq for MatchRelA4BaseReport.Terminator
deriving instance DecidableEq for MatchRelA4BaseReport.Block

namespace Constructors

open MatchRelA4BaseReport (Block Operand Assignment Terminator Call)

def slot (s : String) : Option Nat := do
  let ["",n] := s.splitOn "_" | none
  n.toNat?

def field (text : String) : Option Operand := do
  let [source,projection] := text.splitOn "." | none
  let index ← (projection.takeWhile Char.isDigit).copy.toNat?
  let [_,r] := source.splitOn "_" | none
  return .field (← (r.takeWhile Char.isDigit).copy.toNat?) index

def operand (s : String) : Option Operand := do
  if s.startsWith "copy (" || s.startsWith "&(" then field s
  else if s.startsWith "copy _" || s.startsWith "move _" then
    return .reg (← slot (s.drop 5).copy)
  else if s.startsWith "const \"" then
    let ["const ",txt,""] := s.splitOn "\"" | none
    return .literal (.text txt)
  else if s == "const 0_usize" then return .literal (.number 0)
  else if s == "Verdict::Unsupported" then return .literal (.status .unsupported)
  else if s.endsWith ">::None" then return .literal .absent
  else none

def component (text : String) : Option Operand := do
  let _ :: value := text.splitOn ": " | none
  operand (String.intercalate ": " value)

def assignment (text : String) : Option Assignment := do
  guard (text.endsWith ";")
  let [dest,rhs] := (text.dropEnd 1).copy.splitOn " = " | none
  let dst ← slot dest
  if rhs.startsWith "&_" then return .borrow dst (← slot (rhs.drop 1).copy)
  if rhs.startsWith "&mut _" then return .borrow dst (← slot (rhs.drop 5).copy)
  if rhs.contains " { " && rhs.endsWith " }" then
    let [_,members] := (rhs.dropEnd 2).copy.splitOn " { " | none
    return .aggregate dst (← (members.splitOn ", ").mapM component)
  if rhs.contains ">::Some(" && rhs.endsWith ")" then
    let [_,value] := (rhs.dropEnd 1).copy.splitOn ">::Some(" | none
    return .aggregate dst [← operand value]
  return .read dst (← operand rhs)

def method : String → Option Call
  | "Duration::as_millis" => some .millis
  | "Timings::refresh_total" => some .refresh
  | "<Timings as Default>::default" => some .defaultTimings
  | "<dyn RelationBackend as RelationBackend>::name" => some .name
  | "<dyn RelationBackend as RelationBackend>::version" => some .version
  | "<dyn RelationBackend as RelationBackend>::orientation" => some .orientation
  | "<dyn RelationBackend as RelationBackend>::orientation_selection" => some .selection
  | "<str as ToOwned>::to_owned" | "<std::string::String as Clone>::clone" => some .own
  | "assumptions" => some .assumptions
  | "semantics" => some .semantics
  | _ => none

def exit (text : String) : Option Terminator := do
  if text == "return;" then return .ret
  let [op,dst] := text.splitOn ") -> [return: bb" | none
  let [n," unwind unreachable];"] := dst.splitOn "," | none
  let next ← n.toNat?
  if op.startsWith "drop(" then return .drop (← slot (op.drop 5).copy) next
  let [reg,invocation] := op.splitOn " = " | none
  let [callee,args] := invocation.splitOn "(" | none
  let argv := if args.isEmpty then [] else args.splitOn ", "
  return .call (← slot reg) (← method callee) (← argv.mapM operand) next

def block (index : Nat) (lines : List String) : Option Block := do
  let first :: body := lines | none
  guard (first == "bb" ++ toString index ++ ": {")
  let last ← body.getLast?
  return ⟨← body.dropLast.mapM assignment,← exit last⟩

def program (rows : Rows) (span : PublicPin.Body) : Option (List Block) := do
  let lines := ((rows.extract (span.entry - 1) (span.last - 1)).toList.map (·.trimAscii.copy))
  let blocks := (lines.filter (· != "")).splitOn "}"
  let pieces := blocks.filter (!·.isEmpty)
  guard (pieces.length == span.blocks.length)
  pieces.zipIdx.mapM fun (lines,i) => block i lines

end Constructors

structure Program where
  entry : Array MatchRelG3Analyze.Step
  report : Image
  normal : List MatchRelA4BaseReport.Block
  unsupported : List MatchRelA4BaseReport.Block
  deriving DecidableEq

def project (rows : Rows) : Option Program := do
  return ⟨← analyzer rows, ← reports rows, ← Constructors.program rows PublicPin.pin15872,
    ← Constructors.program rows PublicPin.pin16017⟩

def reference : Program := ⟨captured,capturedReport,MatchRelA4BaseReport.pinnedBase,
  MatchRelA4Unsupported.pinnedUnsupported⟩

def bodies := [PublicPin.pin15156,PublicPin.pin15354,PublicPin.pin15365,
  PublicPin.pin15872,PublicPin.pin16017,PublicPin.pin14890,PublicPin.pin14909,
  PublicPin.pin15145,PublicPin.pin6592,analyzeBody]

def intact (rows : List String) (program : Program) : Bool :=
  decide (analyzer rows.toArray = some program.entry) && bodies.all (·.check rows)

def decode (rows : List String) : Option Program := do
  let program ← project rows.toArray
  if program = reference ∧ intact rows program = true then some program else none

theorem decode_iff {rows : List String} {p : Program} :
    decode rows = some p ↔ project rows.toArray = some p ∧ p = reference ∧ intact rows p = true := by
  unfold decode
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    split at h
    · cases Option.some.inj h
      exact ⟨hq,by assumption⟩
    · contradiction
  · rintro ⟨proj,eq,ok⟩
    exact ⟨p,proj,ite_eq_left ⟨eq,ok⟩⟩

theorem changed {rows : List String} (diff : project rows.toArray ≠ some reference) :
    decode rows = none := by
  cases h : decode rows with
  | none => rfl
  | some p =>
    obtain ⟨projected,rfl,_⟩ := decode_iff.mp h
    contradiction

structure Certificate (files : PublicPin.Files) where
  core : Frontend.Match.Certificate files
  machine : Program
  bound : decode (Artifact.rows core.exec.base.report.text) = some machine

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let core ← Frontend.Match.certify files
  match h : decode (Artifact.rows core.exec.base.report.text) with
  | some machine => return ⟨core,machine,h⟩
  | none => none

variable {files : PublicPin.Files}

theorem exact_program (c : Certificate files) : c.machine = reference :=
  (decode_iff.mp c.bound).2.1

theorem same_capture (c : Certificate files) :
    String.fromUTF8? files.nfa.mir = some c.core.exec.base.report.text ∧
    project (Artifact.rows c.core.exec.base.report.text).toArray = some c.machine ∧
    ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows c.core.exec.base.report.text) := by
  obtain ⟨proj,_,ok⟩ := decode_iff.mp c.bound
  simp only [intact, Bool.and_eq_true] at ok
  exact ⟨c.core.exec.base.report.captured,proj, fun b hb => PublicPin.Body.check_iff.mp
    (List.all_eq_true.mp ok.2 b hb)⟩


/-- Keep the native backend result until the report call. The phase stamps
are in nanoseconds and elapsed converts the selected span to milliseconds. -/
abbrev Service := MatchRelG3Analyze.Calls NativeConfig RustPublicRoutes.Backend Nat Nat
  MatchRelA4Unsupported.FrontendError RustParserRecursive.Parsed Nfa
  MatchRelC3Timed.BackendResult MatchRelG3Lift.Out MatchRelG3CliControl.AnalysisError

def replay (core : Frontend.Match.Certificate files) (rs : Resources) (time : Public.Time)
    (graph : Nfa) (s : String) (draft : MatchReport.Record) :
    Option (MatchReport.Record × Except MatchRelA4ValidateDecode.Error Unit) :=
  let report := core.exec.base.report
  (decodedValidation report.report
    (replayFromMatches report.validator (Frontend.Match.methods core) rs.stateSlots)
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString
      (MatchSource.millis time.validationNs))
    (MatchRelA4ValidateRefine.ofRecord draft) graph s).map
      (fun (updated, status) => (MatchRelA4ValidateRefine.toRecord updated,status))

def draft (p : Program) (cfg : NativeConfig) (graph : Nfa) (s : String)
    (backend : MatchRelC3Timed.BackendResult) (parse build : Nat) : Option MatchReport.Record :=
  do
    let witness ← MatchRelA4MatchReport.executeWitness p.report backend.raw
    let args := MatchRelA4MatchReport.arguments p.report MatchRelA4MatchReport.modelCalls
      graph backend.raw cfg.settings parse build defaultBackend
    let runtime := MatchRelA4BaseReport.invocationRuntime cfg.settings .automata .forward
    let report ← (MatchRelA4BaseReport.runBase p.normal runtime {args with witness}).bind
      (MatchRelA4BaseReport.project cfg.settings)
    return if report.verdict = p.report.attachOn then {report with input := some s} else report

/-- The unsupported constructor receives the analyzer's diagnostic tag, original
request and measured parse duration. There is no worker, witness or build. -/
def reject (p : Program) (label : String) (q : MatchCLI.Request) (m : MatchJSON.Measured)
    (error : MatchRelA4Unsupported.FrontendError) :
    Except MatchRelA4Unsupported.Failure MatchRelA4Unsupported.DeclinedResult :=
  if decide (error.kind = .unsupported) = pinnedGate.reportUnsupported then
    let cfg := MatchRelA4Unsupported.requestSettings q
    let runtime := MatchRelA4BaseReport.invocationRuntime cfg .automata .forward
    match MatchRelA4Unsupported.runUnsupported p.unsupported runtime label error cfg m.parsingMs with
    | none => .error .timingOverflow
    | some row =>
      match MatchRelA4Unsupported.projectDoc cfg m.renderingMs row with
      | none => .error .wrongReportProjection
      | some document => .ok ⟨q.pattern, q.subject, row, document⟩
  else .error (.input error)

theorem reject_path (c : Certificate files) (label : String) (q : MatchCLI.Request)
    (m : MatchJSON.Measured) (error : MatchRelA4Unsupported.FrontendError) :
    reject c.machine label q m error =
      rejectResult {pinnedGate with diagnosticInput := label} q m error .automata .forward := by
  rw [exact_program]
  rfl

def dispatch (core : Frontend.Match.Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (s : String) :=
  MatchExecution.execute core.exec.program (Seen.calls Public.collisions)
    (Frontend.Match.methods core) (Public.invocation rs time.worker cfg graph s)

def services (core : Frontend.Match.Certificate files) (program : Program)
    (rs : Resources) (time : Public.Time) (pattern input : String) : Service where
  now := fun phase => match phase with | .parse => time.parseStart | .build => time.buildStart
  elapsed := fun phase start => match phase with
    | .parse => MatchSource.millis (time.parseEnd - start)
    | .build => MatchSource.millis (time.buildEnd - start)
  parse := fun pat cfg => RecursiveParser.run core.grammar
    MatchRelB2MirEndpoint.defaultAddress cfg.policy pat
  isUnsupported := fun error => decide (error.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label error cfg ms backend =>
    if backend = defaultBackend then
      (reject program label (cfg.request pattern input)
        {time.measured with parsingMs := ms} error).toOption.map Sum.inr
    else none
  compile := fun tree => Compiler.fromExpr core.exec.base.compiler rs
    (RustParserAnchors.eraseAnchors tree.expr)
  dispatch := fun backend _ graph s cfg =>
    if backend = defaultBackend then (dispatch core rs time cfg graph s).toOption.map
      (·.live.report)
    else none
  report := fun graph s raw cfg parse build backend =>
    if backend = defaultBackend then
      (draft program cfg graph s raw parse build).map Sum.inl
    else none
  validate := fun report graph s => match report with
    | .inl record => (replay core rs time graph s record).map checked
    | .inr _ => none

def execute (c : Certificate files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) : Wire :=
  MatchRelG3Analyze.run c.machine.entry (services c.core c.machine rs time pattern input)
    ⟨pattern,input,cfg,defaultBackend⟩

def run (files : PublicPin.Files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (pattern input : String) : Wire := do
  execute (← certify files) rs time cfg pattern input

def finish (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    MatchPipeline.Analyzed → Wire
  | .error error =>
    if error.kind = .unsupported then do
      let declined ← (rejectResult {pinnedGate with diagnosticInput := "regex"}
        (cfg.request pattern input) time.measured error .automata .forward).toOption
      return (.ok (.inr declined),[])
    else some (.error (convert error),[])
  | .ok (record,.ok ()) => some (.ok (.inl record), [.graph,.expression])
  | .ok (_,.error e) => some (.error (MatchRelG3Lift.internal e), [.report,.graph,.expression])

theorem report_path (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (s : String) (backend : MatchRelC3Timed.BackendResult) :
    (draft c.machine cfg graph s backend time.measured.parsingMs time.measured.buildMs).bind
      (replay c.core rs time graph s) =
    MatchExecution.validate c.core.exec (Frontend.Match.methods c.core) cfg time.measured
      (Public.invocation rs time.worker cfg graph s) backend := by
  rw [exact_program]
  rfl

/-- No syntactic admission, available worker, sufficient budget, successful
validator or other output premise. In particular, nested failures do not
become a returned typed error unless the analyzer constructs one. -/
theorem execute_eq (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input =
      (Frontend.Match.analyze c.core rs time cfg pattern input).bind
        (finish time cfg pattern input) := by
  rw [execute,show c.machine.entry = captured from congrArg Program.entry (exact_program c),
    MatchRelG3Analyze.captured_analyzer_refines]
  simp only [contract, services, ite_true, Frontend.Match.analyze,Frontend.Match.prepare,
    Option.bind_eq_bind, Option.bind_assoc, Option.bind_map, Function.comp_def]
  apply congrArg (Option.bind _)
  funext parsed
  cases parsed with
  | error e =>
    simp only [Option.bind_some, pure, finish, decide_eq_true_eq, reject_path]
    rfl
  | ok tree =>
    simp only [pure,Option.bind_assoc,Option.bind_some]
    apply congrArg (Option.bind _)
    funext graph
    simp only [MatchExecution.analyzePrepared, Option.bind_eq_bind, Option.bind_assoc]
    apply congrArg (Option.bind _)
    funext out
    rw [← report_path]
    simp only [Option.map_bind, Option.bind_assoc, Function.comp_def, Option.bind_map]
    apply congrArg (Option.bind _)
    funext record
    apply congrArg (Option.bind _)
    funext result
    rcases result with ⟨record,(_|⟨⟩)⟩ <;> rfl


variable {rs : Resources} {time : Public.Time} {cfg : NativeConfig} {pattern input : String}

/-- Recovery of every typed frontend error uses the independently interpreted
parser. In this branch the proof does not require compiler or worker resources. -/
theorem early (c : Certificate files) (ready : Parse.Ready pattern)
    {e : MatchRelA4Unsupported.FrontendError} (failed : Parse.run cfg pattern = .error e) :
    execute c rs time cfg pattern input = finish time cfg pattern input (.error e) := by
  have size := ready.bytes.trans_lt (by decide : MatchRelB2MirSafety.sliceLimit < 2^64)
  rw [execute_eq,Frontend.Match.frontend_failure c.core rs time cfg pattern input size failed]
  rfl

theorem syntax_error (c : Certificate files) (ready : Parse.Ready pattern)
    {e : MatchCLI.SyntaxError} (failed : Parse.run cfg pattern = .error (MatchRelA4Unsupported.ofSyntax e)) :
    execute c rs time cfg pattern input =
      some (.error (convert (MatchRelA4Unsupported.ofSyntax e)), []) := by
  rw [early c ready failed]
  rfl

theorem public_eq (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input := by
  cases parsed : Parse.run cfg pattern with
  | error e =>
    rw [early c domain.parser parsed, Public.analyze_eq c.core.exec.base.report.pinned _ _ _ _ _ domain.parser,
      Public.run, MatchRelG3ApiEntry.default_api_contract]
    simp only [contract,Public.calls,parsed,Option.bind_eq_bind,Option.bind_some,defaultBackend,ite_true,finish,
      decide_eq_true_eq, Option.bind_map, Function.comp_def]
    rfl
  | ok tree =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,analyzed,returned,_⟩ :=
      Frontend.Match.checked_analysis_refines c.core domain (Parse.on_success cfg pattern tree parsed).grammar
    rw [execute_eq,analyzed,returned]
    rfl

theorem complete (c : Certificate files) (domain : Public.Domain rs time cfg pattern input) :
    Public.Result files.nfa rs time cfg pattern input (execute c rs time cfg pattern input) := by
  rw [public_eq c domain]
  exact analyze_match_source_complete c.core.exec.base.report.pinned domain

theorem answer (c : Certificate files) (domain : Public.Domain rs time cfg pattern input)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ y, execute c rs time cfg pattern input = some (.ok (.inl y), [.graph,.expression]) ∧
      Public.Answer (Public.Fit rs time cfg pattern input) (Public.Member cfg pattern input) y :=
  (complete c domain).verdict admitted

theorem declined (c : Certificate files) (domain : Public.Domain rs time cfg pattern input)
    {e : MatchCLI.Issue} (failed : Parse.run cfg pattern = .error (MatchRelA4Unsupported.ofIssue e)) :
    execute c rs time cfg pattern input =
      some (.ok (.inr (Public.declined cfg time pattern input e)), []) := by
  rw [public_eq c domain,Public.analyze_eq c.core.exec.base.report.pinned _ _ _ _ _ domain.parser]
  exact Public.run_declined failed domain.time

/-- Launch needs only checked files, bounds on the raw inputs, and the
external clock contract. No assumptions about parsing success, worker
return, independent replay result, deadline fit or reachability. -/
theorem from_inputs (capture : (certify files).isSome)
    (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax)
    (parser : Parse.Ready pattern) (short : input.utf8ByteSize + 1 < 2^57)
    (times : time.Valid input.length) (bounds : Build.InputSpace rs cfg pattern) :
    Public.Result files.nfa rs time cfg pattern input (run files rs time cfg pattern input) := by
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp capture
  rw [run,h]
  exact complete c (Public.input_domain machine parser short times bounds)

theorem failed_gate (bad : certify files = none) :
    run files rs time cfg pattern input = none := by rw [run,bad]; rfl

/-- The composed witness retains the actual decoded worker's own call and
its independent validation. It also records the grammar, transitions, clock
events, counters and language observation coming from the source proof. -/
theorem checked_path (c : Certificate files) (domain : Public.Domain rs time cfg pattern input)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ tree graph model observed outcome out,
      Public.Detail files.nfa rs time cfg pattern input tree graph model observed outcome ∧
      let x := Public.invocation rs time.worker cfg graph input
      let record := MatchRelG3RawNfa.resultRecord cfg time.measured graph time.worker input model
      Frontend.Match.prepare c.core rs cfg pattern = some (.ok (tree, graph)) ∧
      dispatch c.core rs time cfg graph input = .ok out ∧
      Timed.Correct (Seen.laws Public.collisions) x 0 model out ∧
      (draft c.machine cfg graph input out.live.report time.measured.parsingMs
         time.measured.buildMs).bind (replay c.core rs time graph input) = some (record, .ok ()) ∧
      execute c rs time cfg pattern input = some (.ok (.inl record), [.graph,.expression]) ∧
      Public.Answer (Public.Fit rs time cfg pattern input) (Public.Member cfg pattern input) record := by
  obtain ⟨tree,graph,model,observed,outcome,out,detail,prepared,ran,good,validated,_,returned,yes⟩ :=
    Frontend.Match.checked_analysis_refines c.core domain admitted
  exact ⟨tree,graph,model,observed,outcome,out,detail,prepared,ran,good,
    (report_path c rs time cfg graph input _).trans validated,(public_eq c domain).trans returned,yes⟩

open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)

/-- The canonical typed entry retains startup failure and exclusion of
other engines as separate outcomes. Configuration is computed before the
MIR-backed analyzer is invoked. -/
def configured (c : Certificate files) (rs : Resources) (time : Public.Time)
    (job : Input) (fs : Services I S) (fmt : Format I S) : Public.Selected :=
  Config.forward job fs fmt (execute c rs time)

theorem configured_eq (c : Certificate files)
    (job : Input) (fs : Services I S) (fmt : Format I S)
    (ready : Public.Ready rs time job fs fmt) :
    configured c rs time job fs fmt = Public.configured files rs time job fs fmt := by
  unfold configured
  cases start : Config.startup job fs fmt with
  | error err =>
    exact ((Config.forward_error_iff ..).mpr start).trans ((Public.startup_failure ..).mpr start).symm
  | ok pair =>
    obtain ⟨cfg,header⟩ := pair
    by_cases sel : Public.Canonical job cfg
    · rw [Config.forward_ok _ _ _ _ start sel.1 sel.2, Public.selected _ _ _ _ _ _ start sel,
        public_eq c (ready _ _ start sel)]
    · rw [Public.configured,Config.forward_other _ _ _ _ start sel,Config.forward_other _ _ _ _ start sel]

theorem configured_complete (c : Certificate files)
    (job : Input) (fs : Services I S) (fmt : Format I S)
    (ready : Public.Ready rs time job fs fmt) :
    Public.Outcome files rs time job fs fmt (configured c rs time job fs fmt) := by
  rw [configured_eq c job fs fmt ready]
  exact forward_automata_source_complete c.core.exec.base.report.pinned job fs fmt ready

end RegexRel.SourceMatch.Trust.MatchRoute
