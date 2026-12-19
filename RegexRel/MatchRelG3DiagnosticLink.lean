module
public import RegexRel.MatchRelG3Diagnostics
@[expose] public section
namespace RegexRel.MatchRelG3Diagnostics
open MatchReport (Record)
open MatchRelA4ValidateDecode (Matches Error)
open MatchRelA4ValidateRefine (checkRecord)
open MatchRelG3Analyze (Input run captured captured_frontend_refusal)
open MatchRelG3Measured (Analyzer Hashes)
open MatchRelG3Lift (parser embed observe lift)
open MatchRelG3Integrated (base analyze)
open MatchCLI (Request Reply)
open MatchOrient (Run)
open MatchSource (Samples)
open RegexConfig (Selection)
open MatchConfig (Job Checked request startup)
open MatchRelG3Analyzed (invocation)
open MatchRelB2MirClassRefine (classAlt)
open MatchRelG3CliControl (AnalysisError)
open MatchRelA4Linked (bit)

variable {ext : RegexConfig.Error → String} {j : Job} {c : Checked} {header : ByteArray}

def Performs (m : Analyzer) (i : Input Request Selection) (t : MatchJSON.Measured) :=
  observe t.renderingMs (run captured (lift m classAlt t) i)

theorem successful_parse_effect (m : Analyzer) (i : Input Request Selection) (t : MatchJSON.Measured)
    (debug : String → String) (replay : Matches) (ms : Nat)
    (original : m.validate = checkRecord replay ms) (x : RustParserRecursive.Parsed)
    (old : m.parse i.pattern i.config = some (.ok x))
    (parse : parser classAlt i.pattern i.config = some (.ok x)) :
    Performs (withDiagnostics m debug replay ms) i t = Performs m i t ∨
    ∃ err, Performs m i t = some (.error err) := by
  have updated : (withDiagnostics m debug replay ms).parse i.pattern i.config = some (.ok x) := old
  unfold Performs
  rw [MatchRelG3Lift.regular _ _ _ _ x updated parse,MatchRelG3Lift.regular _ _ _ _ x old parse]
  rcases analysis_stability m i debug replay ms original with eq|⟨before,_,bad,_⟩
  · rw [eq]; exact .inl rfl
  · rw [bad]; exact .inr ⟨MatchRelG3Lift.internal before,rfl⟩

theorem refusal_effect (m : Analyzer) (i : Input Request Selection) (t : MatchJSON.Measured)
    (debug : String → String) (replay : Matches) (ms : Nat) (e : MatchRelA4Unsupported.FrontendError)
    (parse : parser classAlt i.pattern i.config = some (.error e)) :
    Performs (withDiagnostics m debug replay ms) i t = Performs m i t := by
  unfold Performs
  rw [captured_frontend_refusal _ _ e parse,captured_frontend_refusal _ _ e parse]
  rfl

def execute (debug : String → String) (h : Hashes) (j : Job) (c : Checked) (sel : Selection)
    (u : Run) (samples : Samples) :=
  Performs (withDiagnostics (base h j.rs u samples) debug (bit j.rs.stateSlots) u.t.validationMs)
    (invocation j c sel) u.t

theorem no_validation_failure (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (start : startup ext j = .ok (c,header))
    (h : Hashes) (sel : Selection) (u : Run) (samples : Samples)
    {x : RustParserRecursive.Parsed} (parsed : ParserSites.parse (request j c).policy j.pattern = .ok x)
    (error : AnalysisError) : analyze h j c sel u samples ≠ some (.error error) := by
  by_cases fits : MatchArena.Room j.rs x.expr
  · have admitted := (MatchRelB4.text_admitted_iff j c).mpr ⟨x,parsed,fits⟩
    obtain ⟨r,cert,_⟩ :=
      (MatchRelG3Domain.certified_domain platform typed ext sel u samples).mp ⟨c,header,start,admitted⟩
    have cfg := congrArg Prod.fst (Except.ok.inj (start.symm.trans cert.1))
    change c = r.config at cfg
    rw [cfg,MatchRelG3Integrated.admitted platform typed target addressable cert]
    split <;> simp only [ne_eq, reduceCtorEq,Option.some.injEq,not_false_eq_true]
  · rw [MatchRelG3Total.out_of_room h sel u samples parsed fits]
    exact nofun

/-- A legal configured execution cannot observe the debug formatting
callback. This includes unsupported and invalid text, or an absent build. -/
theorem execute_exact (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (addressable : j.subject.utf8ByteSize < 2^64)
    (start : startup ext j = .ok (c,header)) (debug : String → String)
    (h : Hashes) (sel : Selection) (u : Run) (samples : Samples) :
    execute debug h j c sel u samples = analyze h j c sel u samples := by
  let m := base h j.rs u samples
  let i := invocation j c sel
  let replay := bit j.rs.stateSlots
  have p := MatchRelG3Integrated.parsed j.pattern (request j c)
  cases eq : ParserSites.parse (request j c).policy j.pattern with
  | error f =>
    rw [eq] at p
    exact refusal_effect m i u.t debug replay u.t.validationMs _ p
  | ok x =>
    rw [eq] at p
    have old : m.parse i.pattern i.config = some (.ok x) := by
      simp only [m,base,i,invocation,MatchRelG3Execution.parse,MatchRelG3Integrated.grammar,
        MatchRelB2MirParseRefine.captured_inner,eq]
    rcases successful_parse_effect m i u.t debug replay u.t.validationMs rfl x old p with same|⟨e,err⟩
    · exact same
    · exact False.elim (no_validation_failure platform typed target addressable start h sel u samples eq e err)

end RegexRel.MatchRelG3Diagnostics
