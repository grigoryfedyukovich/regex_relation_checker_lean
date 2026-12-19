module

public import RegexRel.MatchRelA4ArrayReach
public import RegexRel.MatchRelG3NfaArrays

@[expose] public section
namespace RegexRel.MatchRelG3ArraySearch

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
open RustNfaArena (Nfa Resources NfaWF)
open RustPublicParsedMatch (sourceWord)
open MatchConfig (Job Checked)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchOrient (Run)

def raw {S : Type} (seen : MatchRelC3Seen.Calls S) (inputs : Invocation) : Option MatchReport.RawResult :=
  (MatchRelC3Seen.execute seen pinnedDefault pinnedWorker MatchRelA4AcceptArrays.methods inputs).toOption.map
    (fun out => out.report.raw)

def validateBit (slots : Nat) (g : Nfa) (subject : String) : Option Bool :=
  (MatchRelA4Matches.execute MatchRelA4Matches.pinnedMatches MatchRelA4AcceptArrays.methods g slots
    (sourceWord subject)).map (·.value)

theorem nfa_timed_and_replay_eq {S : Type} (seen : MatchRelC3Seen.Calls S) :
    raw seen = MatchRelG3NfaArrays.raw seen ∧ validateBit = MatchRelG3NfaArrays.validateBit := by
  constructor
  · funext inputs
    unfold raw MatchRelG3NfaArrays.raw
    rw [MatchRelA4AcceptArrays.methods_eq]
  · funext slots g subject
    unfold validateBit MatchRelG3NfaArrays.validateBit
    rw [MatchRelA4AcceptArrays.methods_eq]

theorem replay_membership {rs : Resources} {g : Nfa} (wf : NfaWF rs g) (subject : String) :
    ∃ answer, validateBit rs.stateSlots g subject = some answer ∧
      (answer = true ↔ sourceWord subject ∈ (RustNfaArena.interpret g wf).toMathlib.accepts) := by
  rw [(nfa_timed_and_replay_eq (MatchRelC3Seen.bucketCalls fun _ => 0)).2,
    MatchRelG3NfaArrays.validate_bit_eq]
  obtain ⟨observation, info, _⟩ := MatchRelA4Linked.validator_refines wf wf.stateSlots subject
  exact ⟨_, info.2.1, info.2.2.1⟩

def methods {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address)
    (h : Hashes) (rs : Resources) (samples : Samples) : WorkerCalls Request :=
  {MatchRelG3NfaArrays.methods brz anti outer seen a h rs samples with
    nfa := fun graph subject q => raw seen ⟨graph, rs.stateSlots, q.cap, q.deadline, subject, samples⟩}

def service (a : Address) (w : WorkerCalls Request) (j : Job) (u : Run) : Service :=
  let m := {assembled w j.rs u with
    parse := MatchRelG3Execution.parse MatchRelD2MirClassBridge.classAlt,
    compile := MatchRelG3Execution.compile j.rs}
  let checks := withDiagnostics m debugString (validateBit j.rs.stateSlots) u.t.validationMs
  {lift checks MatchRelD2MirClassBridge.classAlt u.t with parse := MatchRelG3NativeLive.parser a}

def analyze {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (a : Address) (h : Hashes)
    (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :=
  let w := methods brz anti outer seen a h j.rs samples
  observe u.t.renderingMs (run captured (service a w j u) (invocation j c sel))

theorem analyze_eq {B A T S : Type} (brz : MapSeed Reg B) (anti : MapSeed NormalForm A)
    (outer : MapSeed EdgeKey T) (seen : MatchRelC3Seen.Calls S) (laws : MatchRelC3Seen.Laws seen)
    (a : Address) (h : Hashes) (j : Job) (c : Checked) (sel : RegexConfig.Selection) (u : Run) (samples : Samples) :
    analyze brz anti outer seen a h j c sel u samples = MatchRelG3NativeModel.analyze a h j c sel u samples := by
  obtain ⟨timed, replay⟩ := nfa_timed_and_replay_eq seen
  have known := MatchRelG3NfaArrays.analyze_eq brz anti outer seen laws a h j c sel u samples
  simpa only [analyze, methods, timed, MatchRelG3NfaArrays.analyze, MatchRelG3NfaArrays.methods,
    service, MatchRelG3NfaArrays.service, replay] using known

end RegexRel.MatchRelG3ArraySearch
