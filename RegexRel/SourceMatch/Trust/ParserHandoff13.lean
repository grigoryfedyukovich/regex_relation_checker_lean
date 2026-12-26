module

public import RegexRel.SourceMatch.Trust.ParserHandoff11
public import RegexRel.SourceMatch.Trust.ParserIntegration13
public import RegexRel.SourceMatch.Trust.ParserBoundary13

/-! Substitute the composed parser projection into the existing reached
outer-parser entry. The nesting scan runs first. The online allocation
plan still decides refusal and supplies its cut ledger; the composed
projection runs only when the original parser would have returned.
This proves agreement of the outcomes, not equality of native resource
traces of two executions. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserHandoff13

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)

variable {mir : String} {rows : List String} {files : PublicPin.Files}

def execute (im : ParserIntegration13.Image mir)
    (entry : ParserEntry13.Image (Artifact.rows mir)) (anchors : AnchorBridge12.Image (Artifact.rows mir))
    (boundary : ParserBoundary13.Image (Artifact.rows mir))
    (braces : RepeatCaller11.Program (Artifact.rows mir)) (scan : NestingScan.Program rows)
    (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    Option (Except Nat (Except FrontendError Parsed)) :=
  match scan.scanData text with
  | none => none
  | some (.error _) => (scan.parseData cfg text).map Except.ok
  | some (.ok _) =>
    match (braces.run c cfg text width room held).result with
    | .error d => some (.error d.bytes)
    | .ok _ => do
      let parsed ← ParserIntegration13.execute im entry anchors cfg.policy text
      (NestEntry10.run scan.code.entry (fun () => scan.scanData text)
        (fun () => parsed) (ParserBoundary13.diagnostic boundary)).map Except.ok

theorem exact_run (im : ParserIntegration13.Image mir)
    (entry : ParserEntry13.Image (Artifact.rows mir)) (anchors : AnchorBridge12.Image (Artifact.rows mir))
    (boundary : ParserBoundary13.Image (Artifact.rows mir))
    (braces : RepeatCaller11.Program (Artifact.rows mir)) (scan : NestingScan.Program rows)
    (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    execute im entry anchors boundary braces scan c cfg text width room held =
      ParserHandoff11.execute braces scan c cfg text width room held := by
  rw [execute,ParserHandoff11.execute,scan.scanData_eq]
  cases scanned : Nesting.scan text with
  | error _ => rfl
  | ok _ =>
    simp only [braces.run_exact]
    cases denied : NestedParserStorage.denial room
        ((NestedParserStorage.measure c cfg text width).hold held).cuts with
    | some bytes =>
      obtain ⟨d,failed,rfl⟩ := (OnlineParser.declined_iff c cfg text width room held bytes).mpr denied
      rw [failed]
    | none =>
      have paid := (OnlineParser.admitted c cfg text width room held denied).2
      have answer : (NestedParserStorage.measure c cfg text width).output.map Prod.fst =
          ParserSites.parse cfg.policy text :=
        NestedParserStorage.measure_result c cfg text width
      rw [paid]
      simp only [ParserIntegration13.parse_exact im entry anchors cfg.policy text width,
        Option.bind_some,Bind.bind,answer,show ParserBoundary13.diagnostic boundary = Parse.diagnostic from
          funext (ParserBoundary13.diagnostic_exact boundary)]

theorem canonical (im : ParserIntegration13.Image mir)
    (entry : ParserEntry13.Image (Artifact.rows mir)) (anchors : AnchorBridge12.Image (Artifact.rows mir))
    (boundary : ParserBoundary13.Image (Artifact.rows mir))
    (braces : RepeatCaller11.Program (Artifact.rows mir)) (scan : NestingScan.Program rows)
    (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat) :
    execute im entry anchors boundary braces scan c cfg text width room held =
      some (match ParserHandoff11.stopped c cfg text width room held with
      | some bytes => .error bytes
      | none => .ok (Guarded.parse cfg text)) := by
  rw [exact_run,ParserHandoff11.canonical]
  rfl

theorem refused (im : ParserIntegration13.Image mir)
    (entry : ParserEntry13.Image (Artifact.rows mir)) (anchors : AnchorBridge12.Image (Artifact.rows mir))
    (boundary : ParserBoundary13.Image (Artifact.rows mir))
    (braces : RepeatCaller11.Program (Artifact.rows mir)) (scan : NestingScan.Program rows)
    (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held bytes : Nat)
    (refusedAt : ParserHandoff11.stopped c cfg text width room held = some bytes) :
    execute im entry anchors boundary braces scan c cfg text width room held = some (.error bytes) := by
  rw [canonical,refusedAt]

theorem admitted (im : ParserIntegration13.Image mir)
    (entry : ParserEntry13.Image (Artifact.rows mir)) (anchors : AnchorBridge12.Image (Artifact.rows mir))
    (boundary : ParserBoundary13.Image (Artifact.rows mir))
    (braces : RepeatCaller11.Program (Artifact.rows mir)) (scan : NestingScan.Program rows)
    (c : NestedParserStorage.Certificate files) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) (room held : Nat)
    (funded : ParserHandoff11.stopped c cfg text width room held = none) :
    execute im entry anchors boundary braces scan c cfg text width room held = some (.ok (Guarded.parse cfg text)) := by
  rw [canonical,funded]

end RegexRel.SourceMatch.Trust.ParserHandoff13
