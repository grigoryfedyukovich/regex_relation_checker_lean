module

public import RegexRel.SourceRelation.Checked.CommandLaunch
public import RegexRel.SourceRelation.Checked.CommandRender
public import RegexRel.SourceRelation.Checked.CommandJsonProof

/-! Replay the selected output routines and the CI branch before interpreting
the write receipts. Only the last two numeric fields of a JSON draft change. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch SourceMatch.Trust
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Options defaultRule defaultSelection)
open ConfigSnapshot (Snapshot)
open BuilderDispatch (Memory)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {pin : Canonical.Capture} {cfg : NativeConfig}

structure Frame where
  bytes : ByteArray
  stdout : Bool
  code : UInt8

def failureCode (cfg : NativeConfig) : UInt8 := UInt8.ofNat cfg.ciExit.toInt.toNat

def frame (cfg : NativeConfig) (opts : Options) : Draft → Frame
  | .diagnostic e => ⟨Diagnostics.malformedBytes e,false,2⟩
  | .report r span =>
    ⟨render opts.json opts.stats r span,true,
      if MatchCLI.fails (opts.rule.getD defaultRule) r.fields.verdict then failureCode cfg else 0⟩

def renderBody (c : Certificate pin) (header : ByteArray) (json stats : Bool)
    (r : RenderReport) (span : Clock.Span) : Option ByteArray := do
  let full := MatchJSON.sum r.phases span.millis
  if json then
    let prior := MatchJSON.sum r.phases 0
    let .ready bytes 99 ← RenderContinuation.execute c.json.code c.json.returnCode.code header 99
      (.ok (MatchCLI.utf (MatchRelA4PrettyJson.pretty 8 0 (reportJSON r 0 prior)))) ⟨0,span.millis,prior,full⟩ | none
    return bytes
  else runText c.relation.command.trace.physical.program stats r span.millis full

theorem renderBody_exact (c : Certificate pin) (header : ByteArray) (json stats : Bool)
    (r : RenderReport) (span : Clock.Span) :
    renderBody c header json stats r span = some (render json stats r span) := by
  cases json
  · exact text_call_exact c.relation.command.trace.physical stats r span.millis
  · simp only [renderBody, ↓reduceIte, json_draft_schema, json_edits_ready]
    rfl

def runFrame (c : Certificate pin) (cfg : NativeConfig) (opts : Options) (header : ByteArray)
    (d : Draft) : Option Frame := do
  let control := c.relation.command.trace.delivery.code
  match d with
  | .diagnostic e => return ⟨Diagnostics.malformedBytes e,control.errorStdout,control.inputExit⟩
  | .report r span =>
    let (json,site) ← Delivery.select control opts.json
    let bytes ← renderBody c header json opts.stats r span
    let code ← Delivery.exit control (opts.rule.getD defaultRule) r.fields.verdict (failureCode cfg)
    return ⟨bytes,site != .diagnostic,code⟩

theorem runFrame_exact (c : Certificate pin) (cfg : NativeConfig) (opts : Options) (header : ByteArray)
    (d : Draft) : runFrame c cfg opts header d = some (frame cfg opts d) := by
  cases d
  · simp only [runFrame, c.relation.command.trace.delivery.checked]
    rfl
  · simp only [runFrame, Delivery.select_exact, renderBody_exact, Delivery.exit_exact]
    cases h : opts.json <;> simp only [frame, h] <;> rfl

structure Published (io : Writes) (header : Option ByteArray) (f : Frame)
    (json : Bool) (r : Delivered) : Prop where
  receipt : r = deliver io header f.bytes f.stdout json f.code
  out : BytePrefix r.stdout (stdoutFrame header f.bytes f.stdout)
  err : BytePrefix r.stderr (stderrFrame f.bytes f.stdout)
  exit : ∀ thread, r.exit = (InterruptedProcess.observe thread r.seen).map (·.status)
  exactBytes : r.complete = true → r.stdout = stdoutFrame header f.bytes f.stdout ∧
    r.stderr = stderrFrame f.bytes f.stdout ∧ r.stop = .exit f.code ∧ r.exit = some f.code.toNat
  process : r.process = if r.complete then
      some ⟨f.code,stdoutFrame header f.bytes f.stdout,stderrFrame f.bytes f.stdout⟩ else none

theorem published (io : Writes) (header : Option ByteArray) (f : Frame) (json : Bool) :
    Published io header f json (deliver io header f.bytes f.stdout json f.code) := by
  obtain ⟨out,err,done⟩ := deliver_exact io header f.bytes f.stdout json f.code
  exact ⟨rfl,out,err,Delivered.exit_recorded _,done,deliver_process ..⟩

end RegexRel.SourceRelation.Checked.Command42
