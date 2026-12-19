module

public import RegexRel.MatchReportValidation
public import RegexRel.MatchJSON

@[expose] public section
namespace RegexRel.MatchRelA4ValidateDecode

open MatchReportValidation (Verdict Witness)
open RustNfaArena (Nfa)

structure Timings where
  phases : MatchJSON.Phases
  renderingMs : Nat
  totalMs : Nat

/-- The immutable payload represents all other report and statistics fields. -/
structure Report (Payload : Type u) where
  verdict : Verdict
  witness : Option Witness
  timings : Timings
  payload : Payload

inductive Error where
  | internal (message : String)
  deriving DecidableEq, Repr

structure Services where
  now : Option Nat
  elapsedMillis : Nat → Option Nat
  debugInput : String → String
  refreshTotal : MatchJSON.Phases → Nat → Nat → Option Nat

structure Template where
  beforeSubject : String
  beforeClaim : String
  beforeActual : String

/-- Values read from the validator's checked CFG and linked constants. -/
structure Plan where
  firstTag : Nat
  secondTag : Nat
  verifyListed : Bool
  verifyUnlisted : Bool
  comparisonVerdict : Verdict
  errorOnEqual : Bool
  relation : String
  template : Template

abbrev Matches := Nfa → String → Option Bool
abbrev Completion (Payload : Type u) := Option (Report Payload × Except Error Unit)

def verdictTag : Verdict → Nat
  | .yes => 0
  | .no => 1
  | .unknown => 2
  | .unsupported => 3

def Plan.shouldValidate (p : Plan) (v : Verdict) : Bool :=
  if verdictTag v = p.firstTag ∨ verdictTag v = p.secondTag
  then p.verifyListed else p.verifyUnlisted

def Plan.claimed (p : Plan) (v : Verdict) : Bool :=
  decide (v = p.comparisonVerdict)

def Plan.isError (p : Plan) (actual claimed : Bool) : Bool :=
  if p.errorOnEqual then decide (actual = claimed) else decide (actual ≠ claimed)

def Template.message (t : Template) (debugSubject : String) (claimed actual : Bool) : String :=
  t.beforeSubject ++ debugSubject ++ t.beforeClaim ++ toString claimed ++ t.beforeActual ++ toString actual

def relabel (relation : String) (w : Option Witness) : Option Witness :=
  w.map fun witness => { witness with relation }

def Report.finishUpdate (r : Report Payload) (relation : String) (elapsed total : Nat) : Report Payload :=
  let phases := { r.timings.phases with validate := elapsed }
  let timings := { r.timings with phases := phases, totalMs := total }
  { r with witness := relabel relation r.witness, timings := timings }

/-- On normal completion, assign validation elapsed time before refreshing the
    total. The u128 guard makes the external duration range explicit. -/
def Plan.finish (p : Plan) (svc : Services) (report : Report Payload) (started : Nat) : Option (Report Payload × Except Error Unit) := do
  let elapsed ← svc.elapsedMillis started
  if elapsed < 2^128 then
    let phases := { report.timings.phases with validate := elapsed }
    let total ← svc.refreshTotal phases report.timings.renderingMs report.timings.totalMs
    return (report.finishUpdate p.relation elapsed total, .ok ())
  else none

/-- The interpreter for the admitted validator shape. `none` represents a
    failure of an external contract, distinct from the returned Rust error. -/
def Plan.run (p : Plan) (replay : Matches) (svc : Services) (report : Report Payload)
    (g : Nfa) (input : String) : Option (Report Payload × Except Error Unit) := do
  if p.shouldValidate report.verdict then
    let started ← svc.now
    let actual ← replay g input
    let claimed := p.claimed report.verdict
    if p.isError actual claimed then
      return (report, .error (.internal (p.template.message (svc.debugInput input) claimed actual)))
    else p.finish svc report started
  else return (report, .ok ())

theorem relabel_keeps_witness (relation : String) (w : Option Witness) :
    (relabel relation w).map Witness.value = w.map Witness.value ∧
    (relabel relation w).map Witness.codepoints = w.map Witness.codepoints ∧
    (relabel relation w).map Witness.relation = w.map (fun _ => relation) := by
  cases w <;> exact ⟨rfl, rfl, rfl⟩

theorem finish_success (p : Plan) (svc : Services) (r : Report Payload) (started elapsed total : Nat)
    (sampled : svc.elapsedMillis started = some elapsed) (fits : elapsed < 2^128)
    (refreshed : svc.refreshTotal { r.timings.phases with validate := elapsed }
      r.timings.renderingMs r.timings.totalMs = some total) :
    p.finish svc r started = some (r.finishUpdate p.relation elapsed total, .ok ()) := by
  simp only [Plan.finish, sampled, Option.bind_eq_bind, Option.bind_some, ite_eq_left fits, refreshed]
  rfl

theorem run_skips (p : Plan) (replay : Matches) (svc : Services) (r : Report Payload) (g : Nfa) (input : String)
    (skipped : p.shouldValidate r.verdict = false) :
    p.run replay svc r g input = some (r, .ok ()) := by
  simp [Plan.run, skipped]

theorem run_observes_original (p : Plan) (replay : Matches) (svc : Services) (r : Report Payload)
    (g : Nfa) (input : String) (decided : p.shouldValidate r.verdict = true) (started : Nat)
    (time : svc.now = some started) :
    p.run replay svc r g input = (replay g input).bind fun actual =>
      let claimed := p.claimed r.verdict
      if p.isError actual claimed then
        some (r, .error (.internal (p.template.message (svc.debugInput input) claimed actual)))
      else p.finish svc r started := by
  simp [Plan.run, decided, time]

theorem elapsed_millis_fits (seconds remainder : Nat) (bounded : seconds < 2^64)
    (subsecond : remainder < 1000) : 1000 * seconds + remainder < 2^128 := by
  omega


end RegexRel.MatchRelA4ValidateDecode
