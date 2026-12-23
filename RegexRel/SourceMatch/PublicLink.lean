module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.PublicEntry
public import RegexRel.SourceMatch.ParseMachine
public import RegexRel.SourceMatch.ConfigMetadata

/-!
# Linking the checked program to both native entry points

The outer clock reads are indexed by their own origins. The typed
interpreter invokes the parser on its UTF-8 representation. The
configured version executes the factory, orientation and worker method
tables before projecting the raw backend result.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Public
 
set_option maxRecDepth 12288
set_option maxHeartbeats 3500000

open RustNfaArena (Resources Nfa)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input defaultSelection)
open MatchRelG3Analyze (Step captured contract Calls)
open MatchRelG3Lift (Out Wire checked convert)
open MatchRelA4BaseReport (Runtime invocationRuntime executeWithBase)
open MatchRelA4Unsupported (FrontendError pinnedGate rejectResult)
open MatchRelG3ApiEntry (defaultBackend)
open MatchRelG3Dispatch (WorkerCalls)
open MatchReport (RawResult)
open MatchSource (millis)

/-- On the successful guard path the two new tests precede construction
and dispatch. The dispatch borrows the remaining budget and the report
uses the request configuration. The program here is the abstract public
specification. MatchRoute independently decodes its actual instructions. -/
def guardSites (b : PublicPin.Body) : Bool :=
    (b.blocks[1]?).map (fun op => (op.statements, op.terminator)) == some ⟨[], r###"_7 = parse(copy _1, copy _3) -> [return: bb2, unwind unreachable];"###⟩ &&
    (b.blocks[5]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_9 = move ((_7 as Ok).0: ast::Expr);"###, r###"_6 = move _9;"###, r###"_23 = &_5;"###], r###"_22 = Instant::elapsed(move _23) -> [return: bb12, unwind unreachable];"###⟩ &&
    (b.blocks[12]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_25 = &_6;"###, r###"_26 = copy ((*_3).1: usize);"###], r###"_24 = required_states(copy _25, move _26) -> [return: bb13, unwind unreachable];"###⟩ &&
    (b.blocks[13]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_27 = discriminant(_24);"###], r###"switchInt(move _27) -> [0: bb15, 1: bb14, otherwise: bb3];"###⟩ &&
    (b.blocks[15]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_28 = copy ((_24 as Ok).0: usize);"###], r###"_36 = Instant::now() -> [return: bb17, unwind unreachable];"###⟩ &&
    (b.blocks[17]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_38 = &_6;"###], r###"_37 = Nfa::from_expr(copy _38) -> [return: bb18, unwind unreachable];"###⟩ &&
    (b.blocks[18]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_40 = &_36;"###], r###"_39 = Instant::elapsed(move _40) -> [return: bb19, unwind unreachable];"###⟩ &&
    (b.blocks[19]?).map (fun op => (op.statements, op.terminator)) == some ⟨[], r###"_49 = remaining_budget(copy _3, copy _39) -> [return: bb21, unwind unreachable];"###⟩ &&
    (b.blocks[21]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_50 = discriminant(_49);"###], r###"switchInt(move _50) -> [1: bb22, 0: bb23, otherwise: bb3];"###⟩ &&
    (b.blocks[22]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_48 = move ((_49 as Some).0: config::Config);"###, r###"_52 = &_6;"###, r###"_53 = &_37;"###, r###"_54 = &_48;"###], r###"_51 = <dyn RelationBackend as RelationBackend>::match_input(copy _4, copy _52, copy _53, copy _2, copy _54) -> [return: bb24, unwind unreachable];"###⟩ &&
    (b.blocks[24]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_56 = &_37;"###], r###"_55 = report_from_match_outcome(copy _56, copy _2, copy _51, copy _3, copy _22, copy _39, copy _4) -> [return: bb25, unwind unreachable];"###⟩ &&
    (b.blocks[25]?).map (fun op => (op.statements, op.terminator)) == some ⟨[r###"_59 = &mut _55;"###, r###"_60 = &_37;"###], r###"_58 = validate_match_witness(copy _59, copy _60, copy _2) -> [return: bb26, unwind unreachable];"###⟩

theorem checkedGuardSites :
    guardSites (Fix04.PublicPin.pinBodies[30]'(by decide +kernel)) = true := by
  decide +kernel

def program (files : PublicPin.Files) : Option (Array Step) :=
  match Fix04.PublicPin.load files with
  | some _ =>
    if guardSites (Fix04.PublicPin.pinBodies[30]'(by decide +kernel)) then some captured else none
  | none => do
    let _ ← PublicPin.load files
    let text ← String.fromUTF8? files.nfa.mir
    Entry.code (Artifact.rows text) captured

theorem program_fix04 {files : PublicPin.Files} {p}
    (pin : Fix04.PublicPin.load files = some p) : program files = some captured := by
  simp only [program, pin, checkedGuardSites, ite_true]

theorem program_exact {files : PublicPin.Files} {p}
    (pin : PublicPin.load files = some p) : program files = some captured := by
  cases h : Fix04.PublicPin.load files with
  | some p => exact program_fix04 h
  | none =>
    obtain ⟨text,same,code,_⟩ := Entry.bound pin
    unfold program
    rw [h, pin, same]
    rw [String.fromUTF8?, dite_eq_left (show text.toUTF8.IsValidUTF8 from text.isValidUTF8)]
    exact code

theorem program_refuses {files : PublicPin.Files} (bad : PublicPin.load files = none)
    (current : Fix04.PublicPin.load files = none) :
    program files = none := by simp [program,bad,current]

def workers (rs : Resources) (samples : MatchSource.Samples) : WorkerCalls NativeConfig where
  nfa := fun g s c =>
    (Timed.run (Seen.calls collisions) methods (invocation rs samples c g s)).toOption.map
      (·.live.report.raw)
  brzozowski := fun _ _ _ => none
  antimirov := fun _ _ _ => none

abbrev Native := Calls NativeConfig Runtime Nat Nat FrontendError
  Parsed Nfa RawResult Out MatchRelG3CliControl.AnalysisError

def native (rs : Resources) (t : Time) (pattern subject : String) : Native where
  now := fun phase => match phase with | .parse => t.parseStart | .build => t.buildStart
  elapsed := fun phase start => match phase with
    | .parse => millis (t.parseEnd - start)
    | .build => millis (t.buildEnd - start)
  parse := fun pat cfg => Parse.entry MatchRelB2MirEndpoint.defaultAddress cfg pat
  isUnsupported := fun error => decide (error.kind = .unsupported)
  convertError := convert
  unsupported := fun .matchQuery label error cfg ms _ =>
    (rejectResult {pinnedGate with diagnosticInput := label} (cfg.request pattern subject)
      {t.measured with parsingMs := ms} error .automata .forward).toOption.map Sum.inr
  compile := Build.run rs
  dispatch := fun _ _ g s c => (workers rs t.worker).nfa g s c
  report := fun graph s raw cfg parse build runtime =>
    (executeWithBase MatchRelA4MatchReport.capturedReport runtime graph s raw
      cfg.settings parse build defaultBackend).map Sum.inl
  validate := fun report graph s => match report with
    | .inl draft => (Report.validate methods t.measured graph rs.stateSlots s draft).map checked
    | .inr _ => none

def analyze (files : PublicPin.Files) (rs : Resources) (t : Time)
    (cfg : NativeConfig) (pattern subject : String) : Wire :=
  (program files).bind fun code =>
    MatchRelG3Analyze.run code (native rs t pattern subject)
      ⟨pattern, subject, cfg, Config.automataRuntime cfg⟩

def withBackend (files : PublicPin.Files) (rs : Resources) (t : Time)
    (input : Input) (cfg : NativeConfig) (pattern subject : String) : Wire :=
  (program files).bind fun code =>
    MatchRelG3Analyze.run code
      {native rs t pattern subject with
       dispatch := Config.configuredDispatch (workers rs t.worker) input Parsed.expr}
      ⟨pattern,subject,cfg,Config.orientedRuntime cfg (MatchOrient.mode input.options.selection.orientation) none⟩

theorem wrapper (files : PublicPin.Files) (rs : Resources) (t : Time) (input : Input)
    (cfg : NativeConfig) (sel : input.options.selection = defaultSelection) :
    withBackend files rs t input cfg input.pattern input.subject =
      analyze files rs t cfg input.pattern input.subject := by
  unfold withBackend analyze
  rw [Config.configured_dispatch_eq _ _ sel, Config.forward_metadata _ _ sel, Config.direct_metadata]
  rfl

theorem analyze_eq {files : PublicPin.Files} {p} (pin : Fix04.PublicPin.load files = some p)
    (rs : Resources) (t : Time) (cfg : NativeConfig) (pattern subject : String)
    (ready : Parse.Ready pattern) :
    analyze files rs t cfg pattern subject = run rs t.worker t.measured cfg pattern subject := by
  rw [analyze, program_fix04 pin, Option.bind_some, Config.direct_metadata,
    MatchRelG3Analyze.captured_analyzer_refines, run, MatchRelG3ApiEntry.default_api_contract]
  simp only [contract, native, calls, Parse.entry_exact _ _ _ ready, defaultBackend, ite_true,
    workers, Option.bind_eq_bind, Option.bind_some, Option.bind_map, Function.comp_def]
  rfl

end RegexRel.SourceMatch.Public
