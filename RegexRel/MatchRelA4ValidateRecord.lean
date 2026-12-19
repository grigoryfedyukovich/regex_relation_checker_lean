module

public import RegexRel.MatchRelA4ValidateRefine
public import RegexRel.MatchRelA4ReportLeaves
public import RegexRel.MatchReport

@[expose] public section
namespace RegexRel.MatchRelA4ValidateRefine

open MatchRelA4ValidateDecode
open MatchRelA4ValidateCaptured (captured)
open RustNfaArena (Nfa)

def toVerdict : MatchCLI.Status → MatchReportValidation.Verdict
  | .yes => .yes
  | .no => .no
  | .unknown => .unknown
  | .unsupported => .unsupported

def toStatus : MatchReportValidation.Verdict → MatchCLI.Status
  | .yes => .yes
  | .no => .no
  | .unknown => .unknown
  | .unsupported => .unsupported

def toWitness (w : MatchReport.Evidence) : MatchReportValidation.Witness :=
  ⟨w.value, w.relation, w.codepoints⟩

def toEvidence (w : MatchReportValidation.Witness) : MatchReport.Evidence :=
  ⟨w.value, w.relation, w.codepoints⟩

def ofRecord (x : MatchReport.Record) : Report MatchReport.Record :=
  ⟨toVerdict x.verdict, x.witness.map toWitness, ⟨x.phases, 0, x.total⟩, x⟩

def toRecord (r : Report MatchReport.Record) : MatchReport.Record :=
  { r.payload with
    verdict := toStatus r.verdict
    witness := r.witness.map toEvidence
    phases := r.timings.phases
    total := r.timings.totalMs }

theorem record_round_trip (x : MatchReport.Record) : toRecord (ofRecord x) = x := by
  rcases x with ⟨v, w, id, detail, input, cfg, counters, phases, total⟩
  cases v <;> cases w <;> rfl

theorem record_finish (x : MatchReport.Record) (v : Nat) :
    let phases := { x.phases with validate := v }
    toRecord ((ofRecord x).finishUpdate "in_language" v (MatchJSON.sum phases 0)) = MatchReport.commitCheck x v := by
  rcases x with ⟨status, witness, id, detail, input, cfg, counters, phases, total⟩
  cases status <;> cases witness <;> rfl

def recordServices (debugInput : String → String) (v : Nat) : Services :=
  ⟨some 0, fun _ => some v, debugInput, MatchRelA4ReportLeaves.refreshTotal⟩

/-- The debug callback supplies the native Rust string `Debug` contract when
    publication reaches the mismatch branch. -/
def checkRecordWithDebug (debugInput : String → String) (replay : Matches) (v : Nat)
    (x : MatchReport.Record) (g : Nfa) (s : String) : Option (MatchReport.Record × Except Error Unit) :=
  (captured.run replay (recordServices debugInput v) (ofRecord x) g s).map fun (r, result) => (toRecord r, result)

/-- Convenience wrapper for the successful publication bridge. Lean's string
    representation supplies diagnostics for its standalone error path. -/
def checkRecord (replay : Matches) (v : Nat) (x : MatchReport.Record) (g : Nfa) (s : String) :
    Option (MatchReport.Record × Except Error Unit) :=
  checkRecordWithDebug reprStr replay v x g s

theorem checkRecordWithDebug_success (debugInput : String → String) (replay : Matches) (v : Nat)
    (p : MatchReport.Parameters) (s : String) (r : MatchReport.RawResult) (g : Nfa) (actual : Bool)
    (observed : replay g s = some actual) (agreed : MatchReport.agrees r.code actual)
    (room : (MatchReport.afterCheck p s r v).total < 2^128) :
    checkRecordWithDebug debugInput replay v (MatchReport.fromOutcome p s r) g s =
      some (MatchReport.afterCheck p s r v, .ok ()) := by
  let x := MatchReport.fromOutcome p s r
  let phase := { x.phases with validate := v }
  have claim_eq : MatchReportValidation.claim (ofRecord x).verdict = MatchReport.claim r.code := by
    change MatchReportValidation.claim (ofRecord (MatchReport.fromOutcome p s r)).verdict = _
    rw [MatchReport.assemble]
    cases code : r.code <;>
      simp [ofRecord, MatchReport.baseReport, MatchReport.verdictOf, toVerdict,
        MatchReportValidation.claim, MatchReport.claim, code]
  cases status : MatchReport.claim r.code with
  | none =>
    have skipped := claim_eq.trans status
    have unchanged : MatchReport.afterCheck p s r v = x := by
      simp [MatchReport.afterCheck, status, x]
    rw [unchanged]
    unfold checkRecordWithDebug
    rw [captured_nondetermining replay _ _ g s skipped]
    simp only [Option.map_some, record_round_trip]
  | some b =>
    have decided : MatchReport.afterCheck p s r v = MatchReport.commitCheck x v := by
      simp [MatchReport.afterCheck, status, x]
    have totalFits : MatchJSON.sum phase 0 < 2^128 := by
      rw [decided] at room
      exact room
    have elapsedFits : v < 2^128 := by
      change x.phases.parse + x.phases.build + x.phases.backend + x.phases.extract + v + 0 < 2^128 at totalFits
      omega
    have sampled : (recordServices debugInput v).refreshTotal phase 0 x.total = some (MatchJSON.sum phase 0) := by
      change MatchRelA4ReportLeaves.refreshTotal phase 0 x.total = _
      rw [MatchRelA4ReportLeaves.refresh_total_exact, ite_eq_left totalFits]
    have checked := captured_success replay (recordServices debugInput v) (ofRecord x) g s 0 v
      (MatchJSON.sum phase 0) b (claim_eq.trans status) rfl
      (observed.trans (congrArg some (agreed b status))) rfl elapsedFits sampled
    unfold checkRecordWithDebug
    rw [checked, decided]
    exact congrArg (fun updated => some (updated, Except.ok ())) (record_finish x v)

theorem checkRecord_success (replay : Matches) (v : Nat) (p : MatchReport.Parameters) (s : String)
    (r : MatchReport.RawResult) (g : Nfa) (actual : Bool) (observed : replay g s = some actual)
    (agreed : MatchReport.agrees r.code actual) (room : (MatchReport.afterCheck p s r v).total < 2^128) :
    checkRecord replay v (MatchReport.fromOutcome p s r) g s = some (MatchReport.afterCheck p s r v, .ok ()) :=
  checkRecordWithDebug_success reprStr replay v p s r g actual observed agreed room


end RegexRel.MatchRelA4ValidateRefine
