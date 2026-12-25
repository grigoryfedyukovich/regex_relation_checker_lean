module

public import RegexRel.SourceMatch.Trust.RepeatOnline11
public import RegexRel.SourceMatch.Trust.NestingScan

/-! The real cursor parser supplies the inner result of the nesting entry.
The entry can reject without parsing. On a funded return the parsed value
is exactly the one consumed by the analyzer. Allocation refusal remains
a separate stop and is never coerced into a parse failure. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserHandoff11

open MatchRelG3RawNfa (NativeConfig)
open RustParserRecursive (Parsed)
open MatchRelA4Unsupported (FrontendError)
open NestedParserStorage (Certificate measure denial)

variable {rows bound : List String} {files : PublicPin.Files}

def execute (braces : RepeatCaller11.Program rows) (scan : NestingScan.Program bound)
    (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    Option (Except Nat (Except FrontendError Parsed)) :=
  match scan.scanData text with
  | none => none
  | some (.error _) => (scan.parseData cfg text).map Except.ok
  | some (.ok _) =>
    match (braces.run c cfg text width room held).result with
    | .error d => some (.error d.bytes)
    | .ok answer =>
      (NestEntry10.run scan.code.entry (fun () => scan.scanData text)
        (fun () => answer.map Prod.fst) Parse.diagnostic).map Except.ok

def stopped (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) : Option Nat :=
  match Nesting.scan text with
  | .error _ => none
  | .ok _ => denial room ((measure c cfg text width).hold held).cuts

theorem exact_run (braces : RepeatCaller11.Program rows) (scan : NestingScan.Program bound)
    (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    execute braces scan c cfg text width room held =
      match stopped c cfg text width room held with
      | some bytes => some (.error bytes)
      | none => (scan.parseData cfg text).map Except.ok := by
  rw [execute, scan.scanData_eq, stopped]
  cases scanned : Nesting.scan text with
  | error _ => rfl
  | ok _ =>
    simp only [braces.run_exact]
    cases denied : denial room ((measure c cfg text width).hold held).cuts with
    | some bytes =>
      obtain ⟨d, failed, rfl⟩ := (OnlineParser.declined_iff c cfg text width room held bytes).mpr denied
      rw [failed]
    | none =>
      have paid := (OnlineParser.admitted c cfg text width room held denied).2
      have answer : (measure c cfg text width).output.map Prod.fst = ParserSites.parse cfg.policy text :=
        NestedParserStorage.measure_result c cfg text width
      rw [paid]
      simp only [NestingScan.Program.parseData, scan.scanData_eq, scanned, answer, Parse.execute_exact]

theorem canonical (braces : RepeatCaller11.Program rows) (scan : NestingScan.Program bound)
    (c : Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    execute braces scan c cfg text width room held =
      some (match stopped c cfg text width room held with
      | some bytes => .error bytes
      | none => .ok (Guarded.parse cfg text)) := by
  rw [exact_run, scan.parseData_eq]
  cases stopped c cfg text width room held <;> rfl

end RegexRel.SourceMatch.Trust.ParserHandoff11
