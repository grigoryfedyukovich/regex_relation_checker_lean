module
public import RegexRel.SourceMatch.Trust.RunFront
public import RegexRel.SourceMatch.Trust.RunWorker
public import RegexRel.SourceMatch.Trust.RunReport

/-! Forward Match with the actual parser result, arena, worker and validation
values passed on once. The reference schedule is only used in theorems.
The byte limit is a logical allocation budget. The report and worker retain
the graph while their own temporary values are live. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.Match42
open LiveBuild (Plan Receipt Built Phase FirstDenial)
open MatchRelG3RawNfa (NativeConfig)
open PublicMatchExecution (Analysis)
open Resource.FrontendLifetime.Compiler (resident)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

inductive Site where
  | parser (id : ParserAllocation.Site)
  | search (id : RunWorker.Site)
  | report (id : RunReport.Site)
  | notice
  deriving DecidableEq, Repr

inductive Cut where
  | prepare (charge : LiveBuild.Event)
  | search (built : Built) (charge : RunWorker.Cut)
  | report (built : Built) (worker : ForwardMatch.Worker) (charge : RunReport.Cut)
  | notice (held bytes : Nat)

def Cut.phase : Cut → Phase
  | .prepare c => c.phase
  | .search .. => .search
  | .report _ _ c => c.phase
  | .notice .. => .report

def policy (cfg : NativeConfig) (bytes : Nat) : CompilerRefusal.Policy :=
  ⟨Size.arena cfg.cap.toNat,bytes,0⟩

def parserLimits (limits : Site → Nat) : ParserAllocation.Site → Nat := fun s => limits (.parser s)

def denied (cfg : NativeConfig) (limits : Site → Nat) (bytes : Nat) : Cut → Bool
  | .prepare cut =>
    frontDeny (LiveBuild.Event.denied (parserLimits limits) bytes (policy cfg bytes)) cut
  | .search built op =>
    op.denied (fun s => limits (.search s)) (resident built.graph.states) bytes
  | .report built _ op =>
    op.denied (fun s => limits (.report s)) (resident built.graph.states) bytes
  | .notice held cost => decide (limits .notice < cost ∨ bytes < held + cost)

variable {files : PublicPin.Files} {cfg : NativeConfig} {time : Public.Time} {text input : String}

def search (c : Live.Certificate files) (time : Public.Time) (w : NativeConfig)
    (input : String) (b : Built) :=
  RunWorker.plan c.parser.frame.base (ArenaPlan.reserve b.tree) time w b.graph input

def checkReport (c : Live.Certificate files) (time : Public.Time) (caller w : NativeConfig)
    (input : String) (b : Built) (actual : ForwardMatch.Worker) :=
  RunReport.plan c.parser.frame.base (ArenaPlan.reserve b.tree) time caller w b.graph input actual

def analyze (c : Live.Certificate files) (time : Public.Time) (caller w : NativeConfig)
    (input : String) (b : Built) : Plan Cut Analysis :=
  ((search c time w input b).mapCuts (Cut.search b)).bind fun actual =>
    (checkReport c time caller w input b actual).mapCuts (Cut.report b actual)

theorem analyze_exact (c : Live.Certificate files) (time : Public.Time) (caller w : NativeConfig)
    (input : String) (b : Built) :
    (analyze c time caller w input b).result =
      ForwardMatch.analyze c.parser.frame.base (ArenaPlan.reserve b.tree) time w b.graph input := by
  simp only [analyze,search,checkReport,Plan.result_bind,Plan.result_mapCuts,
    RunWorker.plan_exact,RunReport.result_exact]
  rfl

/-- A refusal notice accounts for the code and the label published by
the build helper. The full rendering and I/O are separate CLI phases. -/
def notifyBuild (c : Live.Certificate files) (reason : Guarded.Reason) (states held : Nat) :
    Plan Cut Reply :=
  let r := c.guards.build.report ⟨.regex,reason,⟨states,none⟩⟩
  .issue (.notice held (r.code.utf8ByteSize + "regex".utf8ByteSize)) fun _ =>
    .done (some (.build r))

def after (c : Live.Certificate files) (time : Public.Time) (cfg : NativeConfig)
    (input : String) : Front → Plan Cut Reply
  | .syntaxResult e =>
    .issue (.notice 0 (e.message.utf8ByteSize + (e.hint.getD "").utf8ByteSize)) fun _ =>
      .done (some (.parse e))
  | .sizeResult e => notifyBuild c (.size e) 0 0
  | .ready n b =>
    match c.guards.build.remaining cfg time.measured.buildMs with
    | none => notifyBuild c .timeout n (resident b.graph.states)
    | some w => (analyze c time cfg w input b).mapValue (finish c cfg b)

theorem after_decision (c : Live.Certificate files) (scope : Scope.Canonical cfg [text,input])
    (clock : time.Valid input.length) (v : Front) (ok : Admitted cfg text v) :
    ∃ answer, (after c time cfg input v).result = some answer ∧ Decision cfg text input time answer := by
  cases v with
  | syntaxResult e => exact ⟨.parse e,rfl,parse_decision time input ok⟩
  | sizeResult e =>
    obtain ⟨tree,parse,size⟩ := ok
    exact ⟨refused c (.size e) 0,rfl,size_decision c time input parse size⟩
  | ready n b =>
    obtain ⟨parse,size,graph⟩ := ok
    rw [after,BuildGuard.Program.remaining_eq]
    cases budget : Guarded.remaining cfg time.measured.buildMs with
    | none => exact ⟨refused c .timeout n,rfl,late_decision c input parse size budget⟩
    | some w =>
      obtain ⟨a,ran,_,valid⟩ := analysis_decision c scope clock parse size graph budget
      refine ⟨finish c cfg b a,?_,valid⟩
      rw [Plan.result_mapValue,analyze_exact,ran]
      rfl

def run (c : Live.Certificate files) (limits : Site → Nat) (bytes : Nat) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) : Receipt Cut Reply :=
  ((front c (parserLimits limits) bytes (policy cfg bytes) cfg text).tag Cut.prepare).bind fun v =>
    (after c time cfg input v).run (denied cfg limits bytes)

def schedule (c : Live.Certificate files) (bytes : Nat) (time : Public.Time)
    (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) : Plan Cut Reply :=
  ((frontSpec c bytes cfg text width).mapCuts Cut.prepare).bind (after c time cfg input)

theorem run_exact (c : Live.Certificate files) (limits : Site → Nat) (bytes : Nat)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64) :
    run c limits bytes time cfg text input =
      (schedule c bytes time cfg text input width).run (denied cfg limits bytes) := by
  rw [run,schedule,Plan.run_bind,Plan.run_mapCuts,front_exact _ _ _ _ _ _ width]
  rfl

theorem first_denial (c : Live.Certificate files) (limits : Site → Nat) (bytes : Nat)
    (time : Public.Time) (cfg : NativeConfig) (text input : String) (width : text.utf8ByteSize < 2^64)
    (paid : List Cut) (cut : Cut) :
    run c limits bytes time cfg text input = ⟨paid,.error (.denied cut)⟩ ↔
    FirstDenial (denied cfg limits bytes) (schedule c bytes time cfg text input width).reference paid cut := by
  rw [run_exact _ _ _ _ _ _ _ width]
  exact Plan.first_denial ..

end RegexRel.SourceMatch.Trust.Match42
