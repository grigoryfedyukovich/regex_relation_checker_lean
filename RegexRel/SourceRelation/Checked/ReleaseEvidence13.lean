module

public import RegexRel.SourceRelation.Checked.Release42
public import RegexRel.SourceRelation.Checked.CommandParserHandoff13
public import RegexRel.SourceRelation.Checked.CommandOutcome13

/-! The Stage 13 projections are carried by every admitted command
certificate. New wrapper theorems preserve the original release
hypotheses and return the extra evidence on both success and
allocation-refusal branches. They remain conditional on E9 for the
first-party native execution outside the admitted projections. -/

@[expose] public section
namespace RegexRel.ReleaseEvidence13

open SourceMatch SourceMatch.Trust SourceRelation SourceRelation.Checked
open MatchRelG3RawNfa (NativeConfig)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open RustNfaArena (Nfa Resources)
open BuilderDispatch (Memory)
open Command42 (Certificate Host CommandScope ordinary)
open MatchReportValidation (Verdict)
open MatchRelA4Unsupported (ErrorKind)
open RustAstAdapter (Expr CheckedSet)

variable {pin : Canonical.Capture} {cfg : NativeConfig} {host : Host} {m : Memory}
  {rule : MatchCLI.Rule} {json stats : Bool}

structure Verified (c : Certificate pin) : Prop where
  admitted : SemanticAdmission12.admit Fix04.PublicPin.pinBodies = true
  exitAdmitted : CommandExit13.admit Fix04.PublicPin.cliBodies = true
  parser : ∀ (a : Address) (p : Policy) (input : String), input.utf8ByteSize < 2^64 →
    ParserIntegration13.execute (CommandParser13.integration c a) c.semantic.entry
      c.semantic.anchors p input = some (ParserSites.parse p input)
  guarded : ∀ cfg text width room held,
    CommandParserHandoff13.execute c cfg text width room held =
      some (match ParserHandoff11.stopped c.matcher.live.parser.parser cfg text width room held with
      | some bytes => .error bytes
      | none => .ok (Guarded.parse cfg text))
  publicParse : ∀ cfg text,
    CommandParserHandoff13.publicResult c cfg text =
       NestedOperands.parse c.matcher.live.parser.frame cfg text
  sided : ∀ {pg : CommandTrace.Program pin} (p : TextPreparation.Image pg) cfg x,
    CommandParserHandoff13.read c p cfg x = TextPreparation.read p cfg x
  subtract : ∀ (left right : List Interval),
    c.semantic.charset.subtract.val.run left right = MatchRelA3Charset.pinnedSubtract.execute left right
  union : ∀ (left right : List Interval),
    c.semantic.charset.union.val.run left right = some (MatchRelA3Charset.pinnedUnion.run left right)
  intersect : ∀ (left right : List Interval),
    c.semantic.charset.intersect.val.run left right = some (MatchRelA3Charset.pinnedIntersect.execute left right)
  dot : ∀ (mode : Alphabet) (newline : Bool) (k : Nat),
    CharsetAny13.run (CharsetAny13.linkedCalls c.semantic.charset) c.semantic.dot.code.val
      mode newline (9+k) 0 {} = some (RustCharsetAlphabet.dotIntervals mode newline)
  lookup : ∀ (xs : CheckedSet) (ch : Scalar),
    PackedLabel.contains c.semantic.charsetInputs.code.val.lookup xs ch = some (RustIntervals.test xs.val ch)
  normal : ∀ (xs : List Interval),
    ClassMatch.Normalization.run c.semantic.charsetInputs.code.val.norm xs =
      some (MatchRelA3Charset.pinnedNormalize.run xs)
  anchors : ∀ (expr : Expr),
    AnchorBridge12.validate c.semantic.anchors.code expr = some (RustParserAnchors.validateAnchors expr)
  orientation : ∀ (o : RegexConfig.Orientation),
    EnumCallers13.orientationRun c.semantic.enumCallers c.semantic.enums o =
      some (decide (o = .auto), if o = .reversed then 6 else 5)
  errorKind : ∀ (e : ErrorKind),
    EnumCallers13.errorRun c.semantic.enumCallers c.semantic.enums e =
      some (if e = .unsupported then 7 else 8)
  report : ∀ (v : Verdict),
    EnumCallers13.reportRun c.semantic.enumCallers c.semantic.enums v =
      some (if v = .no then 13 else 16)
  alphabet : ∀ (a : Alphabet),
    EnumCallers13.alphabetRun c.semantic.enumCallers c.semantic.enums a =
      some (if a = .ascii then 2 else 10)
  outcome : ∀ time caller cfg graph input actual,
    ReportOutcome13.draft c.semantic.reportOutcome c.semantic.enumCallers c.semantic.enums
      (CommandWitness13.forward c) time caller cfg graph input actual =
      RunReport.draft (CommandWitness13.forward c) time caller cfg graph input actual
  witness : ∀ rs time caller cfg graph input a,
    ForwardMatch.analyze (CommandWitness13.forward c) rs time cfg graph input = some a →
    (CommandOutcome13.workerDecision c rs time caller cfg graph input).result =
      some (WitnessReplay13.statusBit a.validation)
  exit : ∀ rule status failure,
    CommandExit13.exit c.exitSemantic.code (MatchCLI.fails rule status) failure =
      some (if MatchCLI.fails rule status then failure else 0)

theorem verified (c : Certificate pin) : Verified c :=
  ⟨c.semantic.admitted,c.exitSemantic.admitted,CommandParser13.integrated_parse_exact c,
    CommandParserHandoff13.canonical c,CommandParserHandoff13.nested_exact c,
    fun p cfg x => CommandParserHandoff13.read_exact c p cfg x,
    c.semantic.charset.subtract_exact,c.semantic.charset.union_exact,c.semantic.charset.intersect_exact,
    c.semantic.dot_exact,CommandParser13.charset_lookup_exact c,CommandParser13.charset_normalize_exact c,
    AnchorBridge12.validate_exact c.semantic.anchors,CommandWitness13.orientation_exact c,
    CommandWitness13.error_exact c,CommandWitness13.report_exact c,CommandWitness13.alphabet_exact c,
    CommandOutcome13.draft_exact c,CommandOutcome13.analysis_status c,
    c.exitSemantic.exit_exact⟩

theorem reject_bad_semantics (pin : Canonical.Capture)
    (bad : SemanticAdmission12.admit Fix04.PublicPin.pinBodies = false) :
    Command42.certify pin = none :=
  Release42.reject_bad_semantics pin bad

theorem empty (c : Certificate pin) {text : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.empty text)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c m host cfg (ordinary rule json stats) (.empty text) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done⟩ := Release42.empty c scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem overlap (c : Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .overlap left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c m host cfg (ordinary rule json stats)
      (.pair .overlap left right) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done⟩ := Release42.overlap c scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem includes (c : Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .inclusion left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c m host cfg (ordinary rule json stats)
      (.pair .inclusion left right) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done⟩ := Release42.includes c scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem equivalent (c : Certificate pin) {left right : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.relation (.pair .equivalence left right)))
    (ascii : cfg.alphabet = .ascii) (mem : m.Valid) (clock : host.clock.valid = true) :
    ∃ r out span, Release42.RelationRun c m host cfg (ordinary rule json stats)
      (.pair .equivalence left right) r out span ∧ Verified c := by
  obtain ⟨r,out,span,done⟩ := Release42.equivalent c scope ascii mem clock
  exact ⟨r,out,span,done,verified c⟩

theorem «match» (c : Certificate pin) (m : Memory) {text input : String}
    (scope : CommandScope cfg (ordinary rule json stats) (.matchText text input))
    (clock : host.clock.valid = true) :
    let mode := ordinary rule json stats
    let obs := Command42.measureMatch c.matcher cfg text input host.matchHost
    let time := obs.readings.time host.clock
    (∃ paid cut, Release42.MatchDenied c m host cfg mode text input time paid cut ∧ Verified c) ∨
    (∃ r reply draft, Release42.MatchRun c m host cfg mode text input time r reply draft ∧ Verified c) := by
  rcases Release42.«match» c m scope clock with ⟨paid,cut,denied⟩ | ⟨r,reply,draft,done⟩
  · exact .inl ⟨paid,cut,denied,verified c⟩
  · exact .inr ⟨r,reply,draft,done,verified c⟩

end RegexRel.ReleaseEvidence13
