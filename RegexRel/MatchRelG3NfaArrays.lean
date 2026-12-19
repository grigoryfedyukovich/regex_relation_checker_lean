module

public import RegexRel.MatchRelG3Seen
public import RegexRel.MatchRelA4StepArrays

@[expose] public section
namespace RegexRel.MatchRelG3NfaArrays

open MatchRelC3Timed (Invocation pinnedDefault pinnedWorker)
open MatchRelG3LiveMaps (MapSeed)
open RustResidualAlgebra (Reg)
open RustAntimirovSearch (NormalForm)
open MatchRelD1MirInit (EdgeKey)
open MatchRelG3NativeModel (Address)
open MatchRelG3Measured (Hashes assembled)
open MatchRelG3Dispatch (WorkerCalls)
open MatchRelG3Diagnostics (withDiagnostics)
open MatchRelG3Diagnostic (debugString)
open MatchRelG3Lift (Service lift observe)
open MatchRelG3Analyzed (invocation)
open MatchRelG3Analyze (run captured)
open RustNfaArena (Nfa Resources)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchOrient (Run)

def raw {S : Type} (seen : MatchRelC3Seen.Calls S) (input : Invocation) : Option MatchReport.RawResult :=
  (MatchRelC3Seen.execute seen pinnedDefault pinnedWorker MatchRelA4StepArrays.methods input).toOption.map
    (fun out => out.report.raw)

theorem raw_eq {S : Type} (seen : MatchRelC3Seen.Calls S) (input : Invocation) :
    raw seen input = MatchRelC3Seen.raw seen input := by
  unfold raw MatchRelC3Seen.raw
  rw [MatchRelA4StepArrays.methods_exact]

def validateBit (slots : Nat) (g : Nfa) (subject : String) : Option Bool :=
  (MatchRelA4Matches.execute MatchRelA4Matches.pinnedMatches MatchRelA4StepArrays.methods g slots
    (sourceWord subject)).map (·.value)

theorem validate_bit_eq (slots : Nat) :
    validateBit slots = MatchRelA4Linked.bit slots := by
  funext g subject
  unfold validateBit MatchRelA4Linked.bit MatchRelA4Linked.replay
  rw [MatchRelA4StepArrays.methods_exact]

def methods {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address)
    (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  {MatchRelG3TwoMaps.methods brz anti outer a.value h rs samples with
    nfa := fun graph subject q => raw seen ⟨graph, rs.stateSlots, q.cap, q.deadline, subject, samples⟩}

theorem methods_eq {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address)
    (h : Hashes) (rs : Resources) (samples : Samples) :
    methods brz anti outer seen a h rs samples = MatchRelG3Seen.methods brz anti outer seen a h rs samples := by
  simp only [methods, MatchRelG3Seen.methods, raw_eq]

def service (a : Address) (w : WorkerCalls Request) (j : Job) (u : Run) : Service :=
  let m := {assembled w j.rs u with
    parse := MatchRelG3Execution.parse MatchRelD2MirClassBridge.classAlt,
    compile := MatchRelG3Execution.compile j.rs}
  let checks := withDiagnostics m debugString (validateBit j.rs.stateSlots) u.t.validationMs
  {lift checks MatchRelD2MirClassBridge.classAlt u.t with parse := MatchRelG3NativeLive.parser a}

theorem service_eq (a : Address) (w : WorkerCalls Request) (j : Job) (u : Run) :
    service a w j u = MatchRelG3NativeLive.service a w j u := by
  simp only [service, MatchRelG3NativeLive.service, validate_bit_eq]

def analyze {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address) (h : Hashes)
    (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :=
  let w := methods brz anti outer seen a h j.rs samples
  observe u.t.renderingMs (run captured (service a w j u) (invocation j c sel))

theorem analyze_eq {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (laws : MatchRelC3Seen.Laws seen)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze brz anti outer seen a h j c sel u samples = MatchRelG3NativeModel.analyze a h j c sel u samples := by
  dsimp only [analyze]
  rw [methods_eq, service_eq]
  exact MatchRelG3Seen.analyze_eq brz anti outer seen laws a h j c sel u samples

/-- Duplicate seed suppression and empty transition reuse the same physical
    storage in either captured lower method. -/
theorem storage_controls :
    MatchRelA4ClosureStorage.execute MatchRelA4ClosureStorage.arrays MatchRelA4Closure.capturedClosure
      MatchRelA4Closure.controlGraph 3 [0, 0] = some [0, 1, 2] ∧
    MatchRelA4StepArrays.methods.advance RustNfaStep.Controls.graph 3 [0] RustNfaStep.Controls.snow =
      some [1, 2] ∧
    MatchRelA4StepArrays.methods.advance RustNfaStep.Controls.graph 3 [0] RustNfaStep.Controls.ascii =
      some [] := by
  decide +kernel

end RegexRel.MatchRelG3NfaArrays
