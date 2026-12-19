module

public import RegexRel.MatchRelG3DiagnosticRefine

@[expose] public section
namespace RegexRel.MatchRelG3Diagnostic

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem debug_scalar_choices :
    debugChar '\'' = ['\''] ∧
    debugChar '"' = ['\\', '"'] ∧
    debugChar '\x00' = ['\\', '0'] ∧
    debugChar 'é' = ['é'] ∧
    debugChar '́' = (['\\', 'u', '{'] ++ RustDebugRadix.encodeHex 769 ++ ['}']) ∧
    debugChar '💡' = ['💡'] ∧
    debugChar '𐀀' = ['𐀀'] := by
  refine ⟨by decide +kernel, rfl, rfl, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel⟩
  change (if hasUnicodeEscape 769 then
    ['\\', 'u', '{'] ++ RustDebugRadix.encodeHex 769 ++ ['}'] else ['́']) = _
  have escaped : hasUnicodeEscape 769 = true := by decide +kernel
  rw [escaped, ite_eq_left rfl]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem reproduced_cli_arguments (header : ByteArray) (msg : String) :
    emit header ["regexrel", "a'\n\"\\\x00", "雪"] (fromInternal msg) =
      MatchConfig.attach header (MatchText.internal msg
        ["\"regexrel\"", "\"a'\\n\\\"\\\\\\0\"", "\"雪\""]) := by
  rw [emit, fromInternal, MatchRelG3CliControl.captured_internal_stderr]
  congr 2

end RegexRel.MatchRelG3Diagnostic
