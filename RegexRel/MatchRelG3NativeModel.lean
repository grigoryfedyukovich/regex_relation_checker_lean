module

public import RegexRel.MatchRelG3DiagnosticLink
public import RegexRel.MatchRelG3Converted
public import RegexRel.MatchRelA4PrettyFormatter
@[expose] public section
namespace RegexRel.MatchRelG3NativeModel
open MatchRelG3Measured (Hashes)
open MatchRelG3Diagnostics (withDiagnostics)
open MatchRelG3Diagnostic (debugString debugArgs)
open MatchRelG3Lift (lift observe)
open MatchRelG3Analyzed (invocation)
open MatchRelG3Analyze (run captured)
open MatchRelG3Total (Outcome Explains emit)
open MatchRelG3CliControl (AnalysisError executableMatchReply executable_match_process jsonOutput)
open MatchRelA4PrettyFormatter (capturedContainerPretty)
open MatchRelA4Linked (bit)
open MatchCLI (Reply Process)
open MatchConfig (Job Checked startup)
open MatchSource (Samples)
open MatchOrient (Run)
open RegexConfig (Selection Backend)
open MatchRelA3Charset (intervalBox)
variable {j : Job} {ext : RegexConfig.Error → String} {c : Checked} {header : ByteArray}

/-- A value standing for a live aligned singleton allocation. It need not
be the address of any actual allocation in an implementation. -/
structure Address where
  value : UInt64
  aligned : value &&& (intervalBox.alignment - 1) = 0
  live : value ≠ 0

def exampleAddress : Address := ⟨8, by decide, by decide⟩

def analyze (address : Address) (h : Hashes) (j : Job) (c : Checked)
    (sel : Selection) (u : Run) (samples : Samples) :=
  let m := MatchRelG3Converted.base address.value h j.rs u samples
  let service := withDiagnostics m debugString (bit j.rs.stateSlots) u.t.validationMs
  observe u.t.renderingMs (run captured (lift service MatchRelD2MirClassBridge.classAlt u.t)
    (invocation j c sel))

theorem configured (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags) (machine : j.rs.wordMax < 2^64)
    (addressable : j.subject.utf8ByteSize < 2^64)
    (start : startup ext j = .ok (c,header)) (a : Address) (h : Hashes)
    (sel : Selection) (u : Run) (samples : Samples) :
    analyze a h j c sel u samples = MatchRelG3Integrated.analyze h j c sel u samples := by
  have base : MatchRelG3Converted.base a.value h j.rs u samples =
      MatchRelG3Integrated.base h j.rs u samples := by
    simp only [MatchRelG3Converted.base,MatchRelG3Integrated.base,
      MatchRelG3Converted.methods_eq a.value a.aligned a.live,MatchRelD2MirClassBridge.class_alt_with_set_ops]
  unfold analyze
  rw [base,MatchRelD2MirClassBridge.class_alt_with_set_ops]
  exact MatchRelG3Diagnostics.execute_exact platform typed machine addressable start debugString h sel u samples

theorem json_renderer (b : Backend) (mode : MatchOrient.Mode) (prior : Nat) :
    (fun reply => jsonOutput capturedContainerPretty b mode reply prior) =
      (fun reply => jsonOutput MatchRelA4PrettyJson.prettyCall b mode reply prior) := by
  funext reply
  unfold jsonOutput
  rw [MatchRelA4PrettyFormatter.captured_container_json_publication,
    MatchRelA4PrettyJson.pretty_json_process_exact]

theorem dispatch_ext (json : Bool) (sel : Selection) (old : Nat) (args : List String)
    (first second : Checked → Option (Except AnalysisError Reply))
    (eq : ∀ cfg bytes, startup ext j = .ok (cfg,bytes) → first cfg = second cfg) :
    executableMatchReply ext j json sel old capturedContainerPretty first args =
      executableMatchReply ext j json sel old MatchRelA4PrettyJson.prettyCall second args := by
  unfold executableMatchReply
  rw [json_renderer,executable_match_process,executable_match_process]
  cases start : startup ext j with
  | error _ => rfl
  | ok pair =>
    obtain ⟨cfg,bytes⟩ := pair
    dsimp only
    rw [eq cfg bytes start]

def process (a : Address) (h : Hashes) (ext : RegexConfig.Error → String)
    (j : Job) (sel : Selection) (u : Run) (samples : Samples) (json : Bool)
    (old : Nat) (args : List String) :=
  executableMatchReply ext j json sel old capturedContainerPretty
    (fun cfg => analyze a h j cfg sel u samples) (debugArgs args)

theorem process_eq (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags) (machine : j.rs.wordMax < 2^64)
    (addressable : j.subject.utf8ByteSize < 2^64) (ext : RegexConfig.Error → String)
    (sel : Selection) (u : Run) (samples : Samples) (a : Address) (h : Hashes)
    (json : Bool) (old : Nat) (args : List String) :
    process a h ext j sel u samples json old args =
      MatchRelG3Integrated.process h ext j sel u samples json old (debugArgs args) :=
  dispatch_ext json sel old (debugArgs args) (fun cfg => analyze a h j cfg sel u samples)
    (fun cfg => MatchRelG3Integrated.analyze h j cfg sel u samples)
    (fun _ _ start => configured platform typed machine addressable start a h sel u samples)

/-- The same unique explanation governs all aligned modeled allocations,
arbitrary collision functions, chosen formats, stale drafts and raw arguments.
This is an equality of executable Lean projections under the named contracts. -/
theorem release_all_inputs (platform : 100000 ≤ j.rs.wordMax)
    (typed : MatchConfig.Typed j.rs.wordMax j.flags) (machine : j.rs.wordMax < 2^64)
    (addressable : j.subject.utf8ByteSize < 2^64)
    (ext : RegexConfig.Error → String) (sel : Selection) (u : Run) (samples : Samples) :
    ∃! result, Explains ext j sel u samples result ∧
      ∀ a h json old args, process a h ext j sel u samples json old args = emit j sel u json result := by
  obtain ⟨result,⟨ok,same⟩,unique⟩ :=
    MatchRelG3Total.match_release_verified_model platform typed machine addressable ext sel u samples
  refine ⟨result,⟨ok,fun a h json old args => ?_⟩,fun x hx =>
    unique x ⟨hx.1, MatchRelG3Total.all_processes platform typed machine addressable hx.1⟩⟩
  exact (process_eq platform typed machine addressable ext sel u samples a h json old args).trans
    (same h json old (debugArgs args))

end RegexRel.MatchRelG3NativeModel
