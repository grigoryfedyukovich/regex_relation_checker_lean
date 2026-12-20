module
public import RegexRel.SourceMatch.PublishFirst
public import RegexRel.SourceMatch.TextOut
public import RegexRel.SourceMatch.JsonOut
public import RegexRel.SourceMatch.EmitRun

/-! A process driver with the pin checked once at entry, followed by
the argument prepass, configuration, analyzer and two output programs.
A rejected pin or out-of-scope entry has no execution. A write failure
can still have a trace even when there is no process return. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace Publish
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

def render (input : Input) (ans : Reply) : Option (Except RunError ByteArray) :=
  if input.options.json then
    JsonOut.render input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) ans 0
  else (TextOut.run TextOut.successfulQuote input.options.stats ans 0).map Except.ok

def bytes (input : Input) (ans : Reply) : ByteArray :=
  if input.options.json then
    MatchRelF3.jsonBytes input.options.selection.backend (MatchOrient.mode input.options.selection.orientation) ans
  else MatchText.bytes input.options.stats ans

def output (input : Input) (cfg : NativeConfig) (header : ByteArray) (ans : Reply) : MatchCLI.Process :=
  ⟨Emit.status cfg input.options.rule (MatchCLI.status ans),header ++ bytes input ans,ByteArray.empty⟩

theorem render_exact (input : Input) (ans : Reply) :
    render input ans =
      if MatchCLI.elapsed (.result ans) < 2^128 then some (.ok (bytes input ans)) else none := by
  rw [render,bytes,JsonOut.render_exact,TextOut.run_rendered]
  split <;> split <;> rfl

theorem render_ok (input : Input) (ok : MatchCLI.FitsTime (.result ans)) :
    render input ans = some (.ok (bytes input ans)) := by
  unfold MatchCLI.FitsTime at ok
  rw [render_exact,ite_eq_left ok]

theorem render_reference (input : Input) (old : Nat) (ans : Reply) :
    render input ans = if input.options.json then
      MatchRelG3CliControl.jsonOutput MatchRelA4CliJson.modelPretty input.options.selection.backend
        (MatchOrient.mode input.options.selection.orientation) ans old
    else (MatchRelG3CliControl.textOutput input.options.stats ans old).map Except.ok := by
  rw [render_exact,MatchRelG3CliControl.json_output_exact,MatchRelG3CliControl.text_output_exact,bytes]
  split <;> split <;> rfl

def execute (files : BuiltinPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (input : Input) (fs : Services I S) (fmt : Format I S) (args : List String) (io : Emit.Service) :=
  Emit.run io input fs fmt (analysis files input fs states edges t ns) (render input)
    (MatchRelG3Diagnostic.debugArgs args)

def cli (pinFiles : ProcessPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (svc : Argv.Services) (args : List String) (fs : Services I S) (fmt : Format I S) (io : Emit.Service) :
    Option Emit.Trace := do
  let _ ← ProcessPin.load pinFiles
  let input ← Argv.decode svc args
  return execute pinFiles.builtin states edges t ns input fs fmt args io

def process (pinFiles : ProcessPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (svc : Argv.Services) (args : List String) (fs : Services I S) (fmt : Format I S) :=
  (cli pinFiles states edges t ns svc args fs fmt Emit.good).bind Emit.observe

theorem entry (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (states edges : Nat) (t : Time) (ns : Nat) (fs : Services I S) (fmt : Format I S) (io : Emit.Service) :
    cli pinFiles states edges t ns svc args fs fmt io =
      some (execute pinFiles.builtin states edges t ns input fs fmt args io) := by
  rw [cli,pin,Argv.decode_exact ordinary]
  rfl

theorem rejected (bad : ProcessPin.load pinFiles = none) :
    cli pinFiles states edges t ns svc args fs fmt io = none := by rw [cli,bad]; rfl

theorem outside (unsupported : Argv.decode svc args = none) :
    cli pinFiles states edges t ns svc args fs fmt io = none := by
  rw [cli,unsupported]
  cases ProcessPin.load _ <;> rfl

theorem returned (pin : ProcessPin.load pinFiles = some p) (ordinary : Argv.Ordinary svc args input)
    (states edges : Nat) (t : Time) (ns : Nat) (fs : Services I S) (fmt : Format I S) :
    process pinFiles states edges t ns svc args fs fmt =
      Emit.observe (execute pinFiles.builtin states edges t ns input fs fmt args Emit.good) := by
  rw [process,entry pin ordinary]; rfl

end Publish
end RegexRel.SourceMatch
