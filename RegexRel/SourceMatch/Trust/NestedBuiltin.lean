module

public import RegexRel.SourceMatch.Trust.NestedMatch
public import RegexRel.SourceMatch.Builtin

/-! Select the checked nested parser and analysis for the forward automata
call. Other backend selections continue through the configured builtin. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedBuiltin

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (Wire)
open RegexConfig (Selection)
open RustNfaArena (Resources)

def selected (s : Selection) : Prop :=
  s.backend = .automata ∧ s.orientation = .forward

instance (s : Selection) : Decidable (selected s) :=
  inferInstanceAs (Decidable (s.backend = .automata ∧ s.orientation = .forward))

def execute (files : BuiltinPin.Files) (rs : Resources) (time : Public.Time) (cfg : NativeConfig)
    (selection : Selection) (pattern subject : String) : Wire := do
  if selected selection then
    let _ ← Fix04.BuiltinPin.load files
    let c ← FrameMatch.certify files.publicFiles
    NestedMatch.execute c rs time cfg pattern subject
  else
    Builtin.analyze files rs time cfg selection pattern subject

theorem forward_return {files : BuiltinPin.Files} {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {selection : Selection} {pattern subject : String}
    (forward : selected selection) {p : MatchRelA1MirDecode.Lookup}
    (pin : Fix04.BuiltinPin.load files = some p) {c : FrameMatch.Certificate files.publicFiles}
    (certified : FrameMatch.certify files.publicFiles = some c)
    (domain : Public.Domain rs time cfg pattern subject) :
    execute files rs time cfg selection pattern subject =
      Public.analyze files.publicFiles rs time cfg pattern subject ∧
      Public.Result files.publicFiles.nfa rs time cfg pattern subject
        (execute files rs time cfg selection pattern subject) := by
  rw [execute,if_pos forward,pin,certified]
  exact NestedMatch.full_return c domain

theorem startup_failure {files : BuiltinPin.Files} {rs : Resources} {time : Public.Time}
    {cfg : NativeConfig} {selection : Selection} {pattern subject : String}
    (rejected : (if selected selection then Fix04.BuiltinPin.load files
                 else BuiltinPin.load files) = none) :
    execute files rs time cfg selection pattern subject = none := by
  unfold execute
  by_cases forward : selected selection
  · rw [if_pos forward] at rejected ⊢
    rw [rejected]
    rfl
  · rw [if_neg forward] at rejected ⊢
    exact Builtin.refuses rejected

end RegexRel.SourceMatch.Trust.NestedBuiltin
