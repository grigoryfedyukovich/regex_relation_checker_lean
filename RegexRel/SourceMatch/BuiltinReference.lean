module

public import RegexRel.SourceMatch.BuiltinSuccess

/-! Equality to the full pre-publication interpreter used in the differential
tests. Compare the actual wire, before the lossy rendering projection. -/

@[expose] public section
namespace RegexRel.SourceMatch.Builtin

open RustNfaArena (Resources Nfa NfaWF)
open RustParserRecursive (Parsed)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Analyze (captured contract captured_analyzer_refines)
open MatchRelG3Lift (Out Wire checked)
open MatchRelG3Measured (Hashes)
open MatchReport (RawResult Record)
open MatchCLI (Request)
open MatchSource (Samples)
open RegexConfig (Selection)
open Public (Time Domain)
open MatchRelG3Domain (Certified Receipt)
open MatchConfig (Job request)
open MatchRelG3Pipeline (params record_identified)
open RustPublicParsedMatch (sourceWord)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {ext : RegexConfig.Error → String} {j : Job} {sel : Selection} {r : Receipt}
  {rs : Resources} {t : Time} {cfg : NativeConfig} {pattern subject : String}

open MatchRelG3Integrated (base grammar constructor_calls parsed)
open MatchRelB2MirClassRefine (classAlt)
open MatchRelB2MirAtomRefine (atomGrammarAlt)
open MatchRelG3Lift (lift embed parser)

theorem project (j : Job) (c : MatchConfig.Checked) (u : MatchOrient.Run)
    (sel : Selection) (samples : Samples) {tree : Parsed}
    (ok : ParserSites.parse (request j c).policy j.pattern = .ok tree) :
    MatchRelG3Analyze.run captured (lift (base hashes j.rs u samples) classAlt u.t)
        (MatchRelG3Analyzed.invocation j c sel) =
      embed (MatchRelG3Reply.projected hashes j c sel u samples) := by
  have old : (base hashes j.rs u samples).parse j.pattern (request j c) = some (.ok tree) := by
    simp only [base,MatchRelG3Execution.parse,grammar,MatchRelB2MirParseRefine.captured_inner,ok]
  have same : base hashes j.rs u samples =
      MatchRelG3Execution.services atomGrammarAlt hashes j.rs u samples := by
    unfold base MatchRelG3Execution.services
    rw [constructor_calls,MatchRelG3Execution.methods_eq,grammar,MatchRelB2MirAtomRefine.atom_grammar_alt_exact]
  have new : parser classAlt j.pattern (request j c) = some (.ok tree) := by rw [parsed,ok]
  unfold MatchRelG3Reply.projected
  rw [MatchRelG3Lift.regular _ _ _ _ tree old new, same]

theorem reference_success (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (cert : Certified ext j sel (session t sel) t.worker r)
    (args : request j r.config = cfg.request j.pattern j.subject)
    (h : Domain j.rs t cfg j.pattern j.subject) :
    reference j.rs t cfg sel j.pattern j.subject = result r := by
  have target : j.rs.wordMax < 2^64 := by rw [h.machine]; decide
  have len := h.subjectBytes.trans (by decide : 2^63 < 2^64)
  rw [reference,← args]
  refine (project j r.config (session t sel) sel t.worker cert.2.1.parsed).trans ?_
  rw [MatchRelG3Reply.execute_selected platform typed target len cert,
    ite_eq_left (times platform typed cert h.time).2]
  rfl

theorem reference_early (h : Parse.Ready pattern) {e}
    (bad : Parse.run cfg pattern = .error e) :
    run rs t cfg sel pattern subject = reference rs t cfg sel pattern subject := by
  have alt : parser classAlt pattern (cfg.request pattern subject) = some (.error e) := by
    rw [parsed]
    rw [Parse.run_exact] at bad
    rw [show (cfg.request pattern subject).policy = cfg.policy from rfl]
    cases k : ParserSites.parse cfg.policy pattern <;> rw [k] at bad
    · exact congrArg some bad
    · contradiction
  rw [run,reference,captured_analyzer_refines,captured_analyzer_refines]
  simp only [contract,services,lift,Parse.entry_exact _ _ _ h,bad,alt,
    Option.bind_eq_bind, Option.bind_some]
  rfl

end RegexRel.SourceMatch.Builtin
