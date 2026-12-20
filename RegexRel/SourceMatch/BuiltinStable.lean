module

public import RegexRel.SourceMatch.BuiltinRealization
public import RegexRel.SourceMatch.AntiExtension

/-! An alternative supply may differ after the terminal read. Even the
independent validation and full returned record remain unchanged when
the other phase durations agree. -/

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

open MatchRelD4FirstStop (terminalIndex)
open MatchSource (nanos clock)
open MatchOrient (mode send receive nfaRaw nfaCode)
open MatchOrient (emit decision)

theorem nfa_index {g slots cap deadline tick s report}
    (ran : RustNfaMatch.run g slots cap deadline tick (sourceWord s) = some report) (ms : Nat) :
    terminalIndex (nfaRaw s ms report) = report.polls := by
  have backend : MatchPolledLoop.backend g slots cap deadline tick s = some report := by
    rw [MatchPolledLoop.backend_eq]; exact ran
  have charges := MatchExactAdmission.exact_charges backend
  cases stop : report.stop with
  | decided a =>
    simp only [MatchExactAdmission.Charges, stop] at charges
    cases a <;> simp [nfaRaw,emit,nfaCode,decision,stop,terminalIndex,charges.2.1,charges.2.2]
  | timeout =>
    simp only [MatchExactAdmission.Charges, stop] at charges
    simp [nfaRaw,emit,nfaCode,stop,terminalIndex,charges.2.1,charges.2.2]
  | stateLimit key =>
    simp only [MatchExactAdmission.Charges, stop] at charges
    simp [nfaRaw,emit,nfaCode,stop,terminalIndex,charges.2.2.1,charges.2.2.2]

theorem nfa_projection (pin : BuiltinPin.load files = some p) {g : Nfa}
    (wf : NfaWF rs g) (s : String) (width : (sourceWord s).length < 2^64) (q : Request)
    (samples : Samples) :
    nfa rs samples g s q =
      (RustNfaMatch.run g rs.stateSlots q.cap q.deadline (clock samples) (sourceWord s)).map
        (fun r => nfaRaw s (clock samples r.polls) r) := by
  have len := width
  rw [MatchSubjectIdentity.source_length] at len
  rw [nfa_eq pin hashes samples g wf s len q]
  exact MatchRelC3Timed.default_raw_exact ⟨g,rs.stateSlots,q.cap,q.deadline,s,samples⟩ wf
    wf.stateSlots width

theorem method_stable (pin : BuiltinPin.load files = some p) {g : Nfa}
    (wf : NfaWF rs g) {s : String} (width : (sourceWord s).length < 2^64)
    {a b : Samples} {impl e q raw}
    (ran : (workers hashes rs a).invoke impl e g s q = some raw)
    (same : ∀ i ≤ terminalIndex raw, nanos a i = nanos b i) :
    (workers hashes rs b).invoke impl e g s q = some raw := by
  cases impl with
  | derivative => exact Brzo.run_stable width ran same
  | antimirov => exact Anti.run_stable width ran same
  | nfa =>
    change nfa rs a g s q = some raw at ran
    change nfa rs b g s q = some raw
    rw [nfa_projection pin wf s width] at ran ⊢
    obtain ⟨report,first,rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [nfa_index first] at same
    have last : clock a report.polls = clock b report.polls :=
      congrArg MatchSource.millis (same _ le_rfl)
    rw [Clock.run_extension first (fun i h => same i h.le),Option.map_some,last]

theorem Detail.stable (pin : BuiltinPin.load files = some p)
    (d : Detail files ext j t cfg sel r) (h : Domain j.rs t cfg j.pattern j.subject) (u : Time)
    (same : ∀ i ≤ r.analysis.terminal, nanos t.worker i = nanos u.worker i) :
    Orient.dispatch (workers hashes j.rs u.worker) sel r.analysis.tree r.analysis.graph
      j.subject (cfg.request j.pattern j.subject) = some r.analysis.raw := by
  have data := d.realization pin h
  obtain ⟨_,_,raw,run,_,restored⟩ := data
  have index : terminalIndex raw = r.analysis.terminal := by
    rw [← d.model.2.1.route.terminalIndex,← restored,MatchOrient.receive_payload]
    rfl
  have bound := (Orient.directed_domain h (mode sel.orientation)).scalarWidth
  rw [← index] at same
  have later := method_stable pin (MatchRelC1ReverseSeed.routedWF d.oriented.valid _) bound run same
  rw [Orient.dispatch_exact _ _ _ _ _ _ d.oriented.valid]
  exact Option.map_eq_some_iff.mpr ⟨raw,later,restored⟩

theorem Detail.same_wire (pin : BuiltinPin.load files = some p)
    (d : Detail files ext j t cfg sel r) (h : Domain j.rs t cfg j.pattern j.subject) (u : Time)
    (same : ∀ i ≤ r.analysis.terminal, nanos t.worker i = nanos u.worker i)
    (other : u.measured = t.measured) :
    analyze files j.rs u cfg sel j.pattern j.subject =
      analyze files j.rs t cfg sel j.pattern j.subject := by
  have parse := Parse.entry_exact MatchRelB2MirEndpoint.defaultAddress cfg j.pattern h.parser
  rw [(Parse.run_ok ..).mpr d.ideal.1] at parse
  have build := (Build.run_eq j.rs r.analysis.tree).trans d.ideal.2.1
  have pa : MatchSource.millis (u.parseEnd - u.parseStart) =
      MatchSource.millis (t.parseEnd - t.parseStart) := congrArg MatchJSON.Measured.parsingMs other
  have bu : MatchSource.millis (u.buildEnd - u.buildStart) =
      MatchSource.millis (t.buildEnd - t.buildStart) := congrArg MatchJSON.Measured.buildMs other
  simp only [program pin,run,captured_analyzer_refines,contract,services,parse,build,
    Option.bind_eq_bind,Option.bind_some,d.stable pin h u same,d.worker,pa,bu,other]

end RegexRel.SourceMatch.Builtin
