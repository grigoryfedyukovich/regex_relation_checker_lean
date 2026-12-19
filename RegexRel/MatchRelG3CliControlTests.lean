module

public import RegexRel.MatchRelG3CliControlRender

@[expose] public section
namespace RegexRel.MatchRelG3CliControl

open MatchConfig (Checked)
open MatchCLI (Process utf Status)
open MatchJSON (lit)

def probeHeader := utf (lit "configured\n\n")

def probeConfig : Checked :=
  ⟨RegexConfig.defaults, by simp [RegexConfig.ValidConfig, RegexConfig.defaults]⟩

local instance : DecidableEq Process := by
  intro a b
  obtain ⟨ac, ao, ae⟩ := a
  obtain ⟨bc, bo, be⟩ := b
  exact decidable_of_iff (ac = bc ∧ ao = bo ∧ ae = be) (by simp only [Process.mk.injEq])

def probeCalls : Calls Status where
  startup := .ok (probeConfig, probeHeader)
  analyze _ := some (.ok .unknown)
  renderText stats _ := some (utf (lit (if stats then "text stats\n" else "text\n")))
  renderJson _ := some (.ok (utf (lit "json\n")))
  verdict := id
  fails := MatchCLI.fails
  debugArgs := ["\"regexrel\"", "\"match\""]

def badJson : Calls Status :=
  {probeCalls with
    renderJson := fun _ => some (.error ⟨3, lit "internal error while finalizing JSON timing field \"total_ms\""⟩)}

def badAnalysis : Calls Status := {probeCalls with analyze := fun _ => some (.error (.internal "replay mismatch"))}

def probeSyntax : MatchCLI.SyntaxError := ⟨⟨1, 2⟩, "bad pattern", .lower⟩

def badSyntax : Calls Status :=
  {probeCalls with analyze := fun _ => some (.error (syntaxInput probeSyntax))}

def unsupportedSyntaxBytes : ByteArray :=
  utf (lit "input error [" ++ lit "unsupported" ++ lit "] at bytes " ++ MatchJSON.dec 1 ++
    lit ".." ++ MatchJSON.dec 2 ++ lit ": " ++ lit "bad pattern" ++
    (lit "\nhint: " ++ lit (MatchCLI.help .lower)) ++ lit "\n")

theorem cli_control_channels :
    captured.run probeCalls ⟨false, true, .unknown⟩ =
      some ⟨10, probeHeader ++ utf (lit "text stats\n"), ByteArray.empty⟩ ∧
    captured.run probeCalls ⟨true, false, .never⟩ =
      some ⟨0, probeHeader ++ utf (lit "json\n"), ByteArray.empty⟩ ∧
    captured.run badJson ⟨true, false, .unknown⟩ =
      some ⟨3, probeHeader, utf (lit "internal error while finalizing JSON timing field \"total_ms\"\n")⟩ ∧
    captured.run badAnalysis ⟨true, false, .never⟩ =
      some (MatchConfig.attach probeHeader (MatchText.internal "replay mismatch" probeCalls.debugArgs)) ∧
    captured.run badSyntax ⟨true, false, .never⟩ =
      some ⟨2, probeHeader, MatchCLI.syntaxBytes probeSyntax⟩ ∧
    captured.run {probeCalls with startup := .error ⟨2, ByteArray.empty, utf (lit "startup failed\n")⟩}
      ⟨true, false, .never⟩ = some ⟨2, ByteArray.empty, utf (lit "startup failed\n")⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · exact congrArg some (captured_internal_stderr probeHeader probeCalls.debugArgs "replay mismatch")
  · exact congrArg some (captured_syntax_stderr probeHeader probeCalls.debugArgs probeSyntax)

theorem cli_control_mutations :
    diagnosticToStdout.run badJson ⟨true, false, .unknown⟩ =
      some ⟨3, probeHeader ++ utf (lit "internal error while finalizing JSON timing field \"total_ms\"\n"),
        ByteArray.empty⟩ ∧
    chooseJsonOnFalse.run probeCalls ⟨false, false, .never⟩ =
      some ⟨0, probeHeader ++ utf (lit "json\n"), ByteArray.empty⟩ ∧
    wrongStatsField.run probeCalls ⟨false, true, .never⟩ =
      some ⟨0, probeHeader ++ utf (lit "text\n"), ByteArray.empty⟩ ∧
    changedOrdinaryExit.run probeCalls ⟨true, false, .never⟩ =
      some ⟨7, probeHeader ++ utf (lit "json\n"), ByteArray.empty⟩ ∧
    syntaxLabelChanged.run badSyntax ⟨false, true, .never⟩ =
      some ⟨2, probeHeader, unsupportedSyntaxBytes⟩ := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

end RegexRel.MatchRelG3CliControl
