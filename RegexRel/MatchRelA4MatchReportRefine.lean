module

public import RegexRel.MatchRelA4MatchReportCaptured
public import RegexRel.RustNfaArena

@[expose] public section
namespace RegexRel.MatchRelA4MatchReport

open MatchCLI (Status)
open MatchJSON (Settings Phases)
open MatchReport (Code Evidence Record RawResult)
open RustNfaArena (Nfa)

def modelWitness (value relation : String) : Evidence := ⟨value,relation,value.toList.length⟩

def modelBase {Backend : Type} (a : BaseArguments Settings Nat Backend) : Record :=
  let p : MatchReport.Parameters := ⟨a.config,a.leftStates,a.parseElapsed,a.buildElapsed⟩
  let phases := MatchReport.basePhases p a.outcome
  ⟨a.verdict,a.witness,a.id,a.message,none,a.config,
    ⟨a.leftStates,a.outcome.visited,a.outcome.generated⟩,phases,MatchJSON.sum phases 0⟩

def modelCalls {Backend : Type} : Calls Nfa Settings Nat Backend Record :=
  ⟨fun g => g.states.length,modelWitness,modelBase,Record.verdict,
    fun x input => {x with input := some input}⟩

def executeProject {Backend : Type} (image : Image) (g : Nfa) (input : String)
    (outcome : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) : Record :=
  execute image modelCalls g input outcome cfg parse build backend

/-- Visible model fields before witness validation. Backend identity and
fields beyond the Record projection belong to the base constructor. -/
theorem captured_report_refines {Backend : Type} (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) :
    executeProject capturedReport g input r cfg parse build backend =
      MatchReport.fromOutcome ⟨cfg,g.states.length,parse,build⟩ input r := by
  rcases r with ⟨code,witness,relation,visited,generated,analysis,extraction⟩
  cases code <;> rfl

/-- Any concrete callback representation satisfying the stated call and
projection contracts has the same visible pre-validation record. -/
theorem captured_report_transport {Backend Report : Type}
    (calls : Calls Nfa Settings Nat Backend Report) (view : Report → Record)
    (length : calls.leftSize = fun g => g.states.length) (witness : calls.witnessNew = modelWitness)
    (base : ∀ args, view (calls.baseReport args) = modelBase args)
    (verdict : ∀ x, calls.verdict x = (view x).verdict)
    (update : ∀ x s, view (calls.writeInput x s) = {view x with input := some s})
    (g : Nfa) (input : String) (r : RawResult) (cfg : Settings)
    (parse build : Nat) (backend : Backend) :
    view (execute capturedReport calls g input r cfg parse build backend) =
      MatchReport.fromOutcome ⟨cfg,g.states.length,parse,build⟩ input r := by
  rw [← captured_report_refines g input r cfg parse build backend]
  have argsEq : arguments capturedReport calls g r cfg parse build backend =
      arguments capturedReport (modelCalls (Backend := Backend)) g r cfg parse build backend := by
    unfold arguments
    rw [length,witness]
    rfl
  let a := arguments capturedReport (modelCalls (Backend := Backend)) g r cfg parse build backend
  unfold executeProject execute
  simp only [argsEq,verdict,base]
  change view (if (modelBase a).verdict = capturedReport.attachOn then
    calls.writeInput (calls.baseReport a) input else calls.baseReport a) =
      (if (modelBase a).verdict = capturedReport.attachOn then
        {modelBase a with input := some input} else modelBase a)
  split <;> simp only [update,base]

/-- The unary projected base constructor needs an exact u128 total. A
sum outside that domain is reported here as an unavailable model result. -/
def executeModel {Backend : Type} (image : Image) (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) : Option Record :=
  let x := executeProject image g input r cfg parse build backend
  if x.total < 2^128 then some x else none

theorem captured_report_width {Backend : Type} (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) :
    executeModel capturedReport g input r cfg parse build backend =
      if parse + build + r.analysis + r.extraction < 2^128 then
        some (MatchReport.fromOutcome ⟨cfg,g.states.length,parse,build⟩ input r) else none := by
  unfold executeModel
  rw [captured_report_refines, MatchReport.assemble]
  simp only [MatchReport.baseReport,MatchReport.basePhases,MatchJSON.sum,Nat.add_zero]
  rfl

theorem captured_report_branches {Backend : Type} (g : Nfa) (input : String)
    (r : RawResult) (cfg : Settings) (parse build : Nat) (backend : Backend) :
    let x := executeProject capturedReport g input r cfg parse build backend
    x.id = MatchReport.ident r.code ∧ x.detail = MatchReport.message r.code ∧
      (x.verdict = .yes ↔ r.code = .found) ∧
      (x.verdict = .no ↔ r.code = .exhausted) ∧
      (x.verdict = .unknown ↔ r.code = .limit ∨ r.code = .timeout ∨ r.code = .unsupported) ∧
      x.input = (if r.code = .exhausted then some input else none) ∧
      x.witness = (if r.code = .found then r.witness.map MatchReport.makeWitness else none) ∧
      x.cfg = cfg ∧ x.counters = ⟨g.states.length,r.visited,r.generated⟩ ∧
      x.phases = ⟨parse,build,r.analysis,r.extraction,0⟩ := by
  dsimp only
  rw [captured_report_refines,MatchReport.assemble]
  rcases r with ⟨code,witness,relation,visited,generated,analysis,extraction⟩
  cases code <;> simp [MatchReport.baseReport,MatchReport.basePhases,
    MatchReport.verdictOf,MatchReport.chosen]

def probeGraph : Nfa := ⟨[⟨[],[]⟩],0,0⟩
def probeSettings : Settings := ⟨false,4,1,10,false⟩
def probeResult (code : Code) : RawResult := ⟨code,some "水",some "input_relation",2,3,4,5⟩

theorem captured_report_mutations :
    let subject := "original input"
    let run := fun p code => executeProject p probeGraph subject (probeResult code) probeSettings 6 7 ()
    (run capturedReport .timeout).id = "match.timeout" ∧
    (run {capturedReport with timeout := {capturedReport.timeout with id := "match.clock_limit"}}
      .timeout).id = "match.clock_limit" ∧
    (run capturedReport .found).witness = some ⟨"水","in_language",1⟩ ∧
    (run {capturedReport with relation := "changed"} .found).witness = some ⟨"水","changed",1⟩ ∧
    (run {capturedReport with
      found := capturedReport.exhausted
      exhausted := capturedReport.found} .found).input = some subject ∧
    (run capturedReport .exhausted).input = some subject ∧
    (run {capturedReport with attachOn := .yes} .exhausted).input = none ∧
    (run {capturedReport with attachOn := .yes} .found).input = some subject := by
  decide +kernel

end RegexRel.MatchRelA4MatchReport
