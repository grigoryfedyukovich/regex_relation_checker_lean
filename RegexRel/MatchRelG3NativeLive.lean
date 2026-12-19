module

public import RegexRel.MatchRelG3NativeModel
public import RegexRel.MatchRelG3LiveMaps
public import RegexRel.MatchRelB2MirEndpoint

@[expose] public section
namespace RegexRel.MatchRelG3NativeLive

open MatchRelG3NativeModel (Address)
open MatchRelG3LiveMaps (MapSeed)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open RustAstAdapter (Expr)
open MatchRelG3Measured (Hashes assembled)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Diagnostics (withDiagnostics)
open MatchRelG3Diagnostic (debugString)
open MatchRelG3Lift (Service publicError lift observe)
open MatchRelG3Analyzed (invocation)
open MatchRelG3Analyze (run captured)
open MatchRelA4Linked (bit)
open MatchCLI (Request)
open MatchConfig (Job Checked)
open MatchSource (Samples)
open MatchOrient (Run)
open RegexConfig (Selection)

def parserAddress (a : Address) : MatchRelB2MirEndpoint.Address := ⟨a.value, a.aligned, a.live⟩

/-- One endpoint execution returns the validated tree or the same wire
    failure. The error conversion runs on that returned fault. -/
def parser (a : Address) (pattern : String) (request : Request) :
    Option (Except MatchRelA4Unsupported.FrontendError RustParserRecursive.Parsed) :=
  match MatchRelB2MirEndpoint.inner request.policy pattern (parserAddress a) with
  | .ok tree => some (.ok tree)
  | .error fault => some (.error (publicError (MatchRelB2MirCaptured.captured.withDefaultHint
      (MatchRelB2MirWire.nativeError fault))))

theorem parser_exact (a : Address) (pattern : String) (request : Request) :
    parser a pattern request = MatchRelG3Lift.parser MatchRelD2MirClassBridge.classAlt pattern request := by
  unfold parser MatchRelG3Lift.parser
  rw [MatchRelB2MirEndpoint.inner_exact, MatchRelD2MirClassBridge.class_alt_with_set_ops]
  rfl

/-- Supply a different executable worker family while keeping the captured
    parser endpoint and diagnostic calls fixed. -/
def service (a : Address) (w : WorkerCalls Request) (j : Job) (u : Run) : Service :=
  let m := {assembled w j.rs u with
    parse := MatchRelG3Execution.parse MatchRelD2MirClassBridge.classAlt,
    compile := MatchRelG3Execution.compile j.rs}
  let checks := withDiagnostics m debugString (bit j.rs.stateSlots) u.t.validationMs
  {lift checks MatchRelD2MirClassBridge.classAlt u.t with parse := parser a}

theorem service_exact (a : Address) (w : WorkerCalls Request) (j : Job) (u : Run) :
    let m := {assembled w j.rs u with
      parse := MatchRelG3Execution.parse MatchRelD2MirClassBridge.classAlt,
      compile := MatchRelG3Execution.compile j.rs}
    service a w j u =
      lift (withDiagnostics m debugString (bit j.rs.stateSlots) u.t.validationMs)
        MatchRelD2MirClassBridge.classAlt u.t := by
  have same : parser a = MatchRelG3Lift.parser MatchRelD2MirClassBridge.classAlt := by
    funext pattern request
    exact parser_exact a pattern request
  unfold service
  rw [same]
  rfl

def analyzeWith (a : Address) (w : WorkerCalls Request) (j : Job) (c : Checked) (sel : Selection) (u : Run) :=
  observe u.t.renderingMs (run captured (service a w j u) (invocation j c sel))

theorem analyze_with_eq (a : Address) (w : WorkerCalls Request)
    (h : Hashes) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples)
    (workers : w = MatchRelG3Converted.methods a.value h j.rs samples) :
    analyzeWith a w j c sel u = MatchRelG3NativeModel.analyze a h j c sel u samples := by
  unfold analyzeWith MatchRelG3NativeModel.analyze
  rw [workers, service_exact]
  rfl

def analyze {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples) :=
  analyzeWith a (MatchRelG3LiveMaps.methods brz anti a.value h j.rs samples) j c sel u

theorem analyze_eq {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : Selection) (u : Run) (samples : Samples) :
    analyze brz anti a h j c sel u samples = MatchRelG3NativeModel.analyze a h j c sel u samples :=
  analyze_with_eq a _ h j c sel u samples
    (MatchRelG3LiveMaps.methods_eq brz anti a.value a.aligned a.live h j.rs samples)

theorem addressable_calls {B A : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : Selection) (samples : Samples)
    (expr : Expr) (addressable : j.subject.utf8ByteSize < 2^64) :
    let mode := MatchOrient.mode sel.orientation
    let input := MatchOrient.send mode j.subject
    let tree := MatchOrient.orient mode expr
    let request := MatchConfig.request j c
    let reserve := fun slots => decide (slots ≤ j.rs.wordMax)
    let workers := MatchRelG3LiveMaps.methods brz anti a.value h j.rs samples
    workers.brzozowski tree input request =
      MatchRelG3LiveMaps.derivative brz a.value reserve j.rs.wordMax h.derivative samples tree input request ∧
    workers.antimirov tree input request =
      MatchRelG3LiveMaps.partials anti a.value reserve j.rs.wordMax h.partials samples tree input request :=
  MatchRelG3LiveMaps.oriented_entries brz anti a.value h j.rs samples (MatchOrient.mode sel.orientation)
    expr j.subject (MatchConfig.request j c) addressable

end RegexRel.MatchRelG3NativeLive
