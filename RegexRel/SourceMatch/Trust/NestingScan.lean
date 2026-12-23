module

public import RegexRel.SourceMatch.Nesting
public import RegexRel.SourceMatch.Trust.GuardMir

/-! The scan's checked blocks include the byte-indexed poll, escape bypass,
four class positions, saturating close, depth equality branch, refusal span
and message, and the parser entry's short circuit. Interpretation of standard
library calls and of the selected MIR as compiler output is the existing
frontend boundary. The accepted depth immediate is used by the scan model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestingScan

open MatchRelA4Unsupported (FrontendError)

structure Program (rows : List String) where
  limit : Nat
  image : GuardMir.check rows [79011, 79298, 79556] = true
  constant : GuardMir.depthConstant rows = some limit
  limit_eq : limit = Nesting.limit

def decode (rows : List String) : Option (Program rows) :=
  match read : GuardMir.depthConstant rows with
  | none => none
  | some limit =>
    if image : GuardMir.check rows [79011, 79298, 79556] = true then
      if eq : limit = Nesting.limit then some ⟨limit, image, read, eq⟩ else none
    else none

def Program.run {rows : List String} (p : Program rows) (text : String) :
    Except FrontendError Unit :=
  Nesting.scanAt p.limit Nesting.initial 0 text.toList

theorem Program.run_eq {rows : List String} (p : Program rows) (text : String) :
    p.run text = Nesting.scan text := by
  simp [Program.run, p.limit_eq, Nesting.scan, Nesting.scanFrom]

theorem Program.accepts_iff {rows : List String} (p : Program rows) (text : String) :
    p.run text = .ok () ↔ Nesting.deepest text ≤ 128 := by
  rw [p.run_eq]
  exact Nesting.scan_iff text

theorem Program.parse_eq {rows : List String} (p : Program rows)
    (cfg : MatchRelG3RawNfa.NativeConfig) (text : String) :
    Guarded.parse cfg text = match p.run text with
      | .error refusal => .error refusal
      | .ok () => Parse.run cfg text := by
  rw [p.run_eq]
  exact Guarded.parse_guarded cfg text

end RegexRel.SourceMatch.Trust.NestingScan
