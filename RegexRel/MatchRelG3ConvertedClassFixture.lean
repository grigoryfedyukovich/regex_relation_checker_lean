module

public import RegexRel.MatchRelG3Converted
public import RegexRel.MatchRelG3FixtureTiming

@[expose] public section
namespace RegexRel.MatchRelG3ConvertedClassFixture

open MatchConfig (Job Checked Typed request startup)
open RustAstAdapter (CheckedSet Expr)
open RustParserRecursive (Parsed)
open RustPublicParsedMatch (sourceWord)
open MatchRelG3Domain (Certified Receipt)
open MatchRelG1Resources (flatSamples)
open MatchRelG3 (frontendFixture polarityConfig fixtureMeasurements)

def job : Job :=
  {frontendFixture .unicode with rs := ⟨2, 1, 2 ^ 64 - 1⟩, pattern := "[^\\dα-γ]", subject := "雪"}

def config : Checked := polarityConfig .unicode

def label : CheckedSet :=
  ⟨[⟨0, 47⟩, ⟨58, 944⟩, ⟨948, 55295⟩, ⟨57344, 1114111⟩],
    by simp [RustIntervals.WellFormed, RustIntervals.Separated]⟩

def tree : Parsed := ⟨.charSet label ⟨0, job.pattern.utf8ByteSize⟩, job.pattern.length⟩

def measurements : MatchOrient.Run :=
  ⟨.automata, .forward, fun _ => 0, 0, fixtureMeasurements, false, false⟩

def hashes : MatchRelG3Measured.Hashes := ⟨fun _ => 0, fun _ => 0⟩

set_option maxRecDepth 4096 in
/-- The complemented class combines a shorthand and a multibyte range.
    Its exact parsed intervals exclude decimal digits, the Greek range
    and the Unicode surrogate gap. The subject 雪 is accepted. -/
theorem complemented_class_frontend (formatError : RegexConfig.Error → String) :
    100000 ≤ job.rs.wordMax ∧ Typed job.rs.wordMax job.flags ∧
      startup formatError job = .ok (config, ByteArray.empty) ∧
      ParserSites.parse (request job config).policy job.pattern = .ok tree ∧
      MatchRelD2MirClassBridge.classNode (request job config).policy job.pattern 0 = .ok tree ∧
      MatchRelB4.TextAdmitted job config ∧
      sourceWord job.subject ∈ MatchArena.source job config ∧
      RustIntervals.test label.val (RustDebugChar.ofChar 'β') = false := by
  have platform : 100000 ≤ job.rs.wordMax := by decide +kernel
  have typed : Typed job.rs.wordMax job.flags := by simp [job, frontendFixture, Typed]
  have start : startup formatError job = .ok (config, ByteArray.empty) :=
    (MatchConfig.startup_ok ..).mpr ⟨(MatchConfig.check_ok ..).mpr rfl, rfl⟩
  have parsed : ParserSites.parse (request job config).policy job.pattern = .ok tree := by
    cbv
    simp (config := { decide := true }) [RustCharsetIntersection.intersect, RustCharsetIntersection.emit,
      RustCharsetIntersection.common, RustCharsetNormalize.pushMerged,
      RustCharsetUnion.selected, RustCharsetSubtract.scan, RustCharsetSubtract.remainder,
      RustCharsetNormalize.saturatingSuccessor]
  have decoded : MatchRelD2MirClassBridge.classNode (request job config).policy job.pattern 0 = .ok tree := by
    rw [MatchRelD2MirClassBridge.class_node_with_set_ops, MatchRelB2MirClassRefine.class_node_exact]
    cbv
    simp (config := { decide := true }) [RustCharsetIntersection.intersect, RustCharsetIntersection.emit,
      RustCharsetIntersection.common, RustCharsetNormalize.pushMerged,
      RustCharsetUnion.selected, RustCharsetSubtract.scan, RustCharsetSubtract.remainder,
      RustCharsetNormalize.saturatingSuccessor]
  have room : MatchArena.Room job.rs tree.expr := by cbv
  have admitted := (MatchRelB4.text_admitted_iff job config).mpr ⟨tree, parsed, room⟩
  have size := MatchArena.startup_size platform typed start
  have semantic : sourceWord job.subject ∈ MatchArena.source job config := by
    change sourceWord job.subject ∈ RegexSourceLanguage.PatternLanguage _ job.pattern.toList
    rw [← (MatchArena.parsed_profile size parsed).2]
    change [RustDebugChar.ofChar '雪'] ∈ (Expr.charSet label ⟨0, job.pattern.utf8ByteSize⟩).denote
    rw [MatchRelB2.class_singleton_mem]
    decide +kernel
  exact ⟨platform, typed, start, parsed, decoded, admitted, semantic, by decide +kernel⟩

theorem complemented_fixture_zero_repeat_reservations (mode : MatchOrient.Mode) :
    MatchRelD2MirFromExpr.peakRepeatReservation job.rs.wordMax
      (MatchOrient.orient mode (RustParserAnchors.eraseAnchors tree.expr)) = 0 := by
  cases mode <;> simp [MatchRelD2MirFromExpr.peakRepeatReservation, MatchRelD2MirFromExpr.repeatReservations,
    tree, MatchOrient.orient, MatchOrient.backwards, RustParserAnchors.eraseAnchors,
    RustOrientation.SourceReversal.reverseExpr, RustSourceCandidates.subexprs]

/-- The same typed input runs through the converted release on every
    selection. The result is YES and exercises decoded class set operations
    and the converted initial key of each selected residual worker. -/
theorem complemented_class_release (formatError : RegexConfig.Error → String)
    (selection : RegexConfig.Selection) :
    ∃ receipt, Certified formatError job selection measurements (flatSamples 0) receipt ∧
      receipt.analysis.observation.data.verdict = .yes ∧
      MatchRelG3Converted.analyze 8 hashes job config selection measurements (flatSamples 0) =
        some (.ok (.normal (receipt.analysis.document job config measurements))) := by
  obtain ⟨platform, typed, started, parsed, _, admitted, member, _⟩ :=
    complemented_class_frontend formatError
  obtain ⟨receipt, cert, _⟩ := ((MatchRelG3Domain.certified_domain platform typed
    formatError selection measurements (flatSamples 0)).mp ⟨config, ByteArray.empty, started, admitted⟩)
  have actual : receipt.config = config :=
    congrArg Prod.fst (Except.ok.inj (cert.1.symm.trans started))
  have release := cert.2.1
  have compiled := release.compiled.1
  have width : job.subject.length + 1 ≤ (request job receipt.config).cap := by
    rw [actual]
    decide +kernel
  have fit := release.route.flat_fit 0 compiled.2.1 width
  have yes : receipt.analysis.observation.data.verdict = .yes :=
    release.route.exactVerdicts.yes.mpr ⟨fit, actual.symm ▸ member⟩
  have size := MatchArena.startup_size platform typed cert.1
  have timing := MatchRelG3.fixture_publication_numbers 0 release.route compiled size release.parsed fit
    rfl receipt.analysis.decision
  have safe : receipt.analysis.observation.data.total < 2^128 := by rw [timing.2.1]; decide +kernel
  have process := MatchRelG3Converted.configured_release 8 (by decide +kernel) (by decide +kernel)
    platform typed (by decide +kernel) (by decide +kernel) cert hashes
  rw [ite_eq_left safe, actual] at process
  exact ⟨receipt, cert, yes, process⟩

end RegexRel.MatchRelG3ConvertedClassFixture
