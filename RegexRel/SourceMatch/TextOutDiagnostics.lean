module

public import RegexRel.SourceMatch.TextOut

/-! The two error arms in cli.mir render_analysis_error bb0–bb33.
A successful Args iterator supplies Unicode arguments. Debug is a library
service on each argument, before joining. The frontend arm never reads it.
The newline belongs to main's eprintln, after the returned message. -/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut
open MatchJSON (Text lit dec)
open MatchCLI (utf SyntaxError)
open MatchRelG3CliControl (AnalysisError Frontend RunError captured syntaxInput)
open MatchRelA4CliDraft (layout)

def frontendMessage (e : Frontend) : Text :=
  let label := match e.kind with
    | .syntax => "syntax"
    | .unsupported => "unsupported"
  let s := layout ["input error [", "] at bytes ", "..", ": ", ""]
      [lit label, dec e.start, dec e.stop, lit e.message]
  match e.hint with
  | some hint => s ++ layout ["\nhint: ", ""] [lit hint]
  | none => s

def diagnosticError (debugArgs : List String) : AnalysisError → RunError
  | .frontend e => ⟨2, frontendMessage e⟩
  | .internal m =>
    let command := String.intercalate " " debugArgs
    ⟨3, layout ["internal error: ", "\nreproduce locally with: ", "\nno data was uploaded"]
        [lit m, lit command]⟩

theorem diagnosticError_exact (debugArgs : List String) (e : AnalysisError) :
    diagnosticError debugArgs e = captured.analysisError debugArgs e := by
  cases e with
  | frontend f =>
    rcases f with ⟨kind, first, last, msg, advice⟩
    cases kind <;> cases advice <;>
      simp only [diagnosticError, frontendMessage, MatchRelG3CliControl.Image.analysisError,
        MatchRelG3CliControl.Image.kindName, captured, layout, List.append_assoc,
        List.append_nil, show lit "" = [] from rfl]
  | internal m =>
    simp only [diagnosticError, MatchRelG3CliControl.Image.analysisError, captured, layout,
      List.append_assoc]

def withArgs (args : Option (List String)) (debug : String → String) :
    AnalysisError → Option RunError
  | .frontend e => some (diagnosticError [] (.frontend e))
  | .internal m => args.map fun xs => diagnosticError (xs.map debug) (.internal m)

theorem args_available (args : List String) (debug : String → String) (e : AnalysisError) :
    withArgs (some args) debug e = some (captured.analysisError (args.map debug) e) := by
  rw [← diagnosticError_exact]
  cases e <;> rfl

theorem args_unavailable (debug : String → String) (e : AnalysisError) :
    withArgs none debug e = none ↔ ∃ m, e = .internal m := by
  cases e <;> simp [withArgs]

def diagnosticBytes (args : List String) (e : AnalysisError) : ByteArray :=
  utf (diagnosticError args e).message ++ ByteArray.mk #[10]

theorem diagnostic_lf (args : List String) (e : AnalysisError) :
    diagnosticBytes args e = utf ((diagnosticError args e).message ++ ['\n']) := by
  rw [diagnosticBytes, utf, utf, String.toByteArray_ofList, String.toByteArray_ofList,
    List.utf8Encode_append]
  rfl

theorem diagnostic_utf8 (args : List String) (e : AnalysisError) :
    (diagnosticBytes args e).IsValidUTF8 := by
  rw [diagnostic_lf, utf, String.toByteArray_ofList]
  exact ByteArray.isValidUTF8_utf8Encode

theorem finish_error (header : ByteArray) (args : List String) (e : AnalysisError) :
    captured.finish header (.error (captured.analysisError args e)) =
      ⟨(diagnosticError args e).code, header, diagnosticBytes args e⟩ := by
  rw [diagnostic_lf, diagnosticError_exact]
  rfl

theorem syntax_output (args : List String) (e : SyntaxError) :
    (diagnosticError args (syntaxInput e)).code = 2 ∧
    diagnosticBytes args (syntaxInput e) = MatchCLI.syntaxBytes e := by
  refine ⟨rfl, ?_⟩
  have h := MatchRelG3CliControl.captured_syntax_stderr ByteArray.empty args e
  rw [finish_error] at h
  exact congrArg MatchCLI.Process.err h

/-- The printed syntax spans survive arbitrary Unicode in the message,
including material that resembles a hint or a second span. -/
theorem syntax_readback (args : List String) (e : SyntaxError) :
    MatchCLI.syntaxDecode (diagnosticBytes args (syntaxInput e)) = some e :=
  (MatchCLI.syntax_iff ..).mpr (syntax_output args e).2

theorem changed_span (args other : List String) (x y : SyntaxError) (different : x.loc ≠ y.loc) :
    diagnosticBytes args (syntaxInput x) ≠ diagnosticBytes other (syntaxInput y) := by
  intro same
  have h := syntax_readback args x
  rw [same, syntax_readback] at h
  exact different (congrArg MatchCLI.SyntaxError.loc (Option.some.inj h.symm))

theorem optional_hint (args : List String) (e : Frontend) (hint : String) :
    diagnosticBytes args (.frontend {e with hint := some hint}) =
      utf (frontendMessage {e with hint := none}) ++ utf (lit "\nhint: " ++ lit hint) ++
        ByteArray.mk #[10] := by
  simp only [diagnosticBytes, diagnosticError, frontendMessage, layout, utf,
    String.toByteArray_ofList, show lit "" = [] from rfl, List.append_nil, List.utf8Encode_append]

theorem internal_output (args : List String) (m : String) :
    (diagnosticError args (.internal m)).code = 3 ∧
      diagnosticBytes args (.internal m) =
        utf (lit "internal error: " ++ lit m ++ lit "\nreproduce locally with: " ++
          lit (String.intercalate " " args) ++ lit "\nno data was uploaded" ++ ['\n']) := by
  refine ⟨rfl, ?_⟩
  rw [diagnostic_lf]
  simp only [diagnosticError, layout, List.append_assoc]

end RegexRel.SourceMatch.TextOut
