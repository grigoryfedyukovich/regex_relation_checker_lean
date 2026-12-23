module

public import RegexRel.SourceMatch.Trust.ArenaOwnership

/-! Ordinary-return cleanup of the Match analyzer after validation. The
return-place value and a report local are separate owners. A validation
failure retains the draft until after constructing the returned error. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MatchCleanup

open MatchRelG3Lift (Out Wire internal)
open MatchRelG3CliControl (AnalysisError)
open MatchRelG3Analyze (Cleanup)
open MatchRelA4ValidateDecode (Error)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Nfa Resources)
open RustParserRecursive (Parsed)
open ParserCleanup (Drop readDrop)
open MatchRoute (analyzeBody)

structure Program where
  passedGraph : Drop
  passedExpr : Drop
  rejectedReport : Drop
  rejectedGraph : Drop
  rejectedExpr : Drop
  deriving DecidableEq, Repr

def canonical : Program := ⟨⟨37,31⟩,⟨6,34⟩,⟨55,32⟩,⟨37,33⟩,⟨6,34⟩⟩

def candidate (mir : String) : Option Program := do
  let code ← stripSuffix "\n}\n" (analyzeBody.codeAt (Artifact.rows mir))
  let bs ← (code.splitOn "\n\n").zipIdx.mapM fun (raw, pc) => MatchExecution.readBlock raw pc
  guard ((← bs[28]?).statements ==
    ["_63 = move _55;", "_0 = Result::<report::Report, AnalyzeError>::Ok(move _63);"])
  return ⟨← readDrop bs 28, ← readDrop bs 31, ← readDrop bs 30,
    ← readDrop bs 32, ← readDrop bs 33⟩

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if analyzeBody.check (Artifact.rows mir) && decide (p = canonical) then some p else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) :
    PublicPin.Bound analyzeBody (Artifact.rows mir) ∧ p = canonical := by
  obtain ⟨q,_,checked⟩ := Option.bind_eq_some_iff.mp ok
  split at checked
  · rename_i accepted
    cases checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨PublicPin.Body.check_iff.mp accepted.1,accepted.2⟩
  · contradiction

structure Frame (Expr Graph Report : Type) where
  expression : Option Expr
  graph : Option Graph
  report : Option Report
  released : List Cleanup := []

def Frame.takeReport (s : Frame X G R) : Option (R × Frame X G R) :=
  s.report.map fun r => (r,{s with report := none})

def Frame.release (s : Frame X G R) (op : Drop) (target : Nat) : Option (Frame X G R) := do
  guard (op.next == target)
  match op.localId with
  | 6 => s.expression.map fun _ => {s with expression := none, released := s.released ++ [.expression]}
  | 37 => s.graph.map fun _ => {s with graph := none, released := s.released ++ [.graph]}
  | 55 => s.report.map fun _ => {s with report := none, released := s.released ++ [.report]}
  | _ => none

def Frame.finish (s : Frame X G R) (ret : Except E R) :
    Option (Except E R × List Cleanup) :=
  if s.expression.isNone && s.graph.isNone && s.report.isNone then some (ret,s.released)
  else none

def cleanup (p : Program) (s : Frame X G R) (validation : Except E Unit) :
    Option (Except E R × List Cleanup) := do
  match validation with
  | .ok () =>
    let (moved,after) ← s.takeReport
    let after ← after.release p.passedGraph 31
    let after ← after.release p.passedExpr 34
    after.finish (.ok moved)
  | .error e =>
    let after ← s.release p.rejectedReport 32
    let after ← after.release p.rejectedGraph 33
    let after ← after.release p.rejectedExpr 34
    after.finish (.error e)

theorem moved_report (expression : X) (graph : G) (report : R) :
    cleanup canonical ⟨some expression,some graph,some report,[]⟩ (.ok () : Except E Unit) =
      some (.ok report,[.graph,.expression]) := rfl

theorem failed_validation (expression : X) (graph : G) (report : R) (why : E) :
    cleanup canonical ⟨some expression,some graph,some report,[]⟩ (.error why) =
      some (.error why,[.report,.graph,.expression]) := rfl

theorem moved_report_unavailable (expression : X) (graph : G) (report : R) :
    (do let (_, after) ← (⟨some expression,some graph,some report,[]⟩ : Frame X G R).takeReport
        after.release ⟨55,31⟩ 31) = none := rfl

theorem missing_report_refuses_failure (expression : X) (graph : G) (e : E) :
    cleanup canonical (R := R) ⟨some expression,some graph,none,[]⟩ (.error e) = none := rfl

def finish (p : Program) (tree : Parsed) (g : Nfa) (report : MatchReport.Record)
    (validation : Except Error Unit) : Wire :=
  cleanup p ⟨some tree,some g,some (.inl report : Out),[]⟩ (validation.mapError internal)

theorem finish_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) (tree : Parsed)
    (g : Nfa) (report : MatchReport.Record) (validation : Except Error Unit) :
    finish p tree g report validation = MatchRoute.finish time cfg pattern input (.ok (report,validation)) := by
  rw [(admitted ok).2]
  cases validation with
  | ok u => cases u; rfl
  | error e => rfl

structure Certificate (files : PublicPin.Files) where
  base : ArenaOwnership.Certificate files
  program : Program
  checked : decode base.base.base.base.prior.base.shared.outer.core.exec.base.report.text = some program

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ArenaOwnership.certify files
  match checked : decode base.base.base.base.prior.base.shared.outer.core.exec.base.report.text with
  | none => none
  | some p => return ⟨base,p,checked⟩

theorem analyzed_not_frontend {files : PublicPin.Files} (c : DecodedMatch.Certificate files)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (g : Nfa) (input : String)
    (diag : MatchRelA4Unsupported.FrontendError) :
    DecodedMatch.analyzePrepared c rs time cfg g input ≠ some (.error diag) := by
  intro failed
  unfold DecodedMatch.analyzePrepared at failed
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp failed
  obtain ⟨_,_,wrong⟩ := Option.map_eq_some_iff.mp made
  cases wrong

def execute {files : PublicPin.Files} (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire := do
  match ← ArenaOwnership.prepare c.base rs cfg pattern with
  | .error e => MatchRoute.finish time cfg pattern input (.error e)
  | .ok (tree,g) =>
    match ← DecodedMatch.analyzePrepared c.base.base.base rs time cfg g input with
    | .error _ => none
    | .ok (report,validation) => finish c.program tree g report validation

theorem execute_exact {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = ArenaOwnership.execute c.base rs time cfg pattern input := by
  unfold execute ArenaOwnership.execute SharedRoute.consume
  cases prepare : ArenaOwnership.prepare c.base rs cfg pattern with
  | none => rfl
  | some got =>
    cases got with
    | error => rfl
    | ok got =>
      rcases got with ⟨tree,g⟩
      simp only [Bind.bind, Option.bind_some]
      cases checked : DecodedMatch.analyzePrepared c.base.base.base rs time cfg g input with
      | none => rfl
      | some result =>
        cases result with
        | error e => exact False.elim (analyzed_not_frontend c.base.base.base rs time cfg g input e checked)
        | ok result =>
          rcases result with ⟨report,validation⟩
          exact finish_exact c.checked time cfg pattern input tree g report validation

theorem public_eq {files : PublicPin.Files} (c : Certificate files)
    (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (ArenaOwnership.public_eq c.base domain)

open MatchReportValidation (Witness claim)
open MatchRelA4ValidateDecode (Matches Services Report relabel)
open MatchRelA4ValidateCaptured (captured)
open MatchRelA4Matches (Operand)

structure WitnessEdit where
  present : Nat
  absent : Nat
  temp : Nat
  allocatedNext : Nat
  dropField : Nat
  dropNext : Nat
  writeField : Nat
  source : Operand
  writeNext : Nat
  relation : String
  deriving DecidableEq

def witnessEdit : WitnessEdit := ⟨18,21,30,19,1,20,1,.move 30,21,"in_language"⟩

/-- Read the projected witness borrow, the optional branch, the owned
temporary, and both field operations from validate_match_witness. -/
def witnessCandidate (mir : String) : Option WitnessEdit := do
  let rows := Artifact.rows mir
  let code ← stripSuffix "\n}\n" (PublicPin.pin14671.codeAt rows)
  let bs ← (code.splitOn "\n\n").zipIdx.mapM fun (raw, pc) => MatchExecution.readBlock raw pc
  let .branch (.move 28) [(1,present),(0,absent)] 26 ← decodeBranch (← bs[17]?).terminator | none
  let [_, constant] := (← bs[18]?).statements | none
  guard (constant == "_31 = const report::relation::IN_LANGUAGE;")
  let [link] := rows.filter (·.startsWith "const IN_LANGUAGE: &str = const \"") | none
  let relation ← between "const IN_LANGUAGE: &str = const \"" "\";" link
  let (out,alloc) ← splitPair " = <str as ToOwned>::to_owned(move _31) -> " (← bs[18]?).terminator
  let (drop,next) ← splitPair ": std::string::String)) -> "
    (← stripPrefix "drop(((*_29)." (← bs[19]?).terminator)
  let [assign] := (← bs[20]?).statements | none
  let (dest,src) ← splitPair ": std::string::String) = " (← stripPrefix "((*_29)." assign)
  let writeNext ← label (← between "goto -> " ";" (← bs[20]?).terminator)
  return ⟨present,absent,← localIndex out,← decodeSuccessor alloc,← drop.toNat?,
    ← decodeSuccessor next,← dest.toNat?,← decodeOperand (← stripSuffix ";" src),writeNext,relation⟩

def decodeWitness (mir : String) : Option WitnessEdit := do
  let edit ← witnessCandidate mir
  if PublicPin.pin14671.check (Artifact.rows mir) && decide (edit = witnessEdit) then some edit else none

theorem decode_witness_exact {mir : String} {p : WitnessEdit} (ok : decodeWitness mir = some p) :
    PublicPin.Bound PublicPin.pin14671 (Artifact.rows mir) ∧ p = witnessEdit := by
  obtain ⟨q,_,checked⟩ := Option.bind_eq_some_iff.mp ok
  split at checked
  · rename_i accepted
    cases checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact ⟨PublicPin.Body.check_iff.mp accepted.1,accepted.2⟩
  · contradiction

structure WitnessFrame where
  relation : Option String
  temporary : Option String
  dropped : List String := []

def WitnessFrame.dropField (frame : WitnessFrame) (field : Nat) : Option WitnessFrame := do
  guard (field == 1)
  let old ← frame.relation
  return {frame with relation := none, dropped := frame.dropped ++ [old]}

def WitnessFrame.writeField (frame : WitnessFrame) (field temp : Nat) (src : Operand) :
    Option WitnessFrame := do
  let .move register := src | none
  guard (register == temp && field == 1 && frame.relation.isNone)
  let fresh ← frame.temporary
  return {frame with relation := some fresh, temporary := none}

def replaceWitness (p : WitnessEdit) (w : Option Witness) : Option (Option Witness × List String) := do
  match w with
  | none =>
    guard (p.absent == 21)
    return (none,[])
  | some witness =>
    guard (p.present == 18 && p.allocatedNext == 19)
    let frame : WitnessFrame := ⟨some witness.relation,some p.relation,[]⟩
    let after ← frame.dropField p.dropField
    guard (p.dropNext == 20)
    let after ← after.writeField p.writeField p.temp p.source
    guard (p.writeNext == 21 && after.temporary.isNone)
    return (some {witness with relation := ← after.relation},after.dropped)

theorem replacement_moves_and_drops (w : Witness) :
    replaceWitness witnessEdit (some w) = some (some {w with relation := "in_language"},[w.relation]) :=
  rfl

theorem replacement_cannot_overwrite_live (old fresh : String) :
    (⟨some old,some fresh,[]⟩ : WitnessFrame).writeField 1 30 (.move 30) = none := rfl

theorem replacement_cannot_reuse_temp (old : String) :
    (do let after ← (⟨some old,some witnessEdit.relation,[]⟩ : WitnessFrame).dropField 1
        let after ← after.writeField 1 30 (.move 30)
        let after ← after.dropField 1
        after.writeField 1 30 (.move 30)) = none := rfl

structure Validation (Payload : Type) where
  report : Report Payload
  status : Except Error Unit
  released : List String := []

def Validation.project (v : Validation P) : Report P × Except Error Unit :=
  (v.report,v.status)

/-- Replacement at bb18–20 precedes elapsed time and refresh. The absent
arm bypasses both allocation and destruction and reaches the same clock. -/
def finishWitness (p : WitnessEdit) (svc : Services) (r : Report P) (started : Nat) :
    Option (Validation P) := do
  let (witness,released) ← replaceWitness p r.witness
  let elapsed ← svc.elapsedMillis started
  if elapsed < 2^128 then
    let phases := {r.timings.phases with validate := elapsed}
    let total ← svc.refreshTotal phases r.timings.renderingMs r.timings.totalMs
    return ⟨{r with witness, timings := {r.timings with phases, totalMs := total}},.ok (),released⟩
  else none

theorem finish_witness_exact (svc : Services) (r : Report P) (started : Nat) :
    (finishWitness witnessEdit svc r started).map Validation.project = captured.finish svc r started := by
  unfold finishWitness MatchRelA4ValidateDecode.Plan.finish
  cases r with
  | mk verdict witness timings payload =>
    cases witness <;>
      simp only [replaceWitness, Bind.bind]
    all_goals
      cases sample : svc.elapsedMillis started with
      | none => rfl
      | some elapsed =>
        simp only [Option.bind_some]
        by_cases room : elapsed < 2^128
        · simp only [room, ↓reduceIte]
          cases svc.refreshTotal _ _ _ <;> rfl
        · simp only [room, ↓reduceIte]
          rfl

def validateWitness {rows : List String} (p : WitnessEdit) (branches : ReportBranchCertificate rows)
    (replay : Matches) (svc : Services) (r : Report P) (g : Nfa) (input : String) :
    Option (Validation P) :=
  if branches.edges.route r.verdict = 4 then some ⟨r,.ok (),[]⟩ else do
    let claimed ← claim r.verdict
    let started ← svc.now
    let actual ← replay g input
    if branches.edges.mismatch.select (actual != claimed) = 16 then
      finishWitness p svc r started
    else some ⟨r,.error (MatchRelA4ValidateRefine.mismatch svc input claimed actual),[]⟩

theorem validate_witness_exact {mir : String} {p : WitnessEdit} (pinned : decodeWitness mir = some p)
    (branches : ReportBranchCertificate (Artifact.rows mir)) (replay : Matches)
    (svc : Services) (r : Report P) (g : Nfa) (input : String) :
    (validateWitness p branches replay svc r g input).map Validation.project =
      decodedValidation branches replay svc r g input := by
  rw [(decode_witness_exact pinned).2]
  unfold validateWitness decodedValidation
  by_cases skipped : branches.edges.route r.verdict = 4
  · simp [skipped,Validation.project]
  · simp only [skipped,↓reduceIte,Bind.bind,Option.map_bind,Function.comp_apply]
    congr
    funext claimed
    congr
    funext started
    congr
    funext actual
    split
    · exact finish_witness_exact svc r started
    · rfl

theorem agreed_releases {mir : String} {p : WitnessEdit} (pinned : decodeWitness mir = some p)
    (branches : ReportBranchCertificate (Artifact.rows mir)) (replay : Matches)
    (svc : Services) (r : Report P) (g : Nfa) (input : String) (claimed : Bool)
    (started elapsed total : Nat) (verdict : claim r.verdict = some claimed)
    (now : svc.now = some started) (observed : replay g input = some claimed)
    (sampled : svc.elapsedMillis started = some elapsed) (fits : elapsed < 2^128)
    (refreshed : svc.refreshTotal {r.timings.phases with validate := elapsed}
      r.timings.renderingMs r.timings.totalMs = some total) :
    validateWitness p branches replay svc r g input =
      some ⟨r.finishUpdate "in_language" elapsed total,.ok (),
        r.witness.toList.map Witness.relation⟩ := by
  rw [(decode_witness_exact pinned).2, validateWitness, certified_report_dispatch,
    verdict, now, observed]
  simp only [Option.isSome_some, Nat.reduceEqDiff, ↓reduceIte, Bind.bind, Option.bind_some,
    certified_report_compare]
  unfold finishWitness
  cases owned : r.witness <;>
    simp only [replaceWitness, Bind.bind, Option.bind_some, sampled,
      fits, ↓reduceIte, refreshed]
  all_goals
    simp only [MatchRelA4ValidateDecode.Report.finishUpdate,relabel,owned]
    rfl

theorem disagree_retains {mir : String} {p : WitnessEdit}
    (branches : ReportBranchCertificate (Artifact.rows mir)) (replay : Matches)
    (svc : Services) (r : Report P) (g : Nfa) (input : String) (claimed actual : Bool)
    (started : Nat) (verdict : claim r.verdict = some claimed)
    (now : svc.now = some started) (observed : replay g input = some actual) (different : actual ≠ claimed) :
    validateWitness p branches replay svc r g input =
      some ⟨r,.error (MatchRelA4ValidateRefine.mismatch svc input claimed actual),[]⟩ := by
  unfold validateWitness
  rw [certified_report_dispatch, verdict]
  simp [now,observed,certified_report_compare,different]

structure PayloadCertificate (files : PublicPin.Files) where
  base : Certificate files
  witness : WitnessEdit
  checked : decodeWitness base.base.base.base.base.prior.base.shared.outer.core.exec.base.report.text = some witness

def certifyPayload (files : PublicPin.Files) : Option (PayloadCertificate files) := do
  let base ← certify files
  match checked : decodeWitness base.base.base.base.base.prior.base.shared.outer.core.exec.base.report.text with
  | none => none
  | some witness => return ⟨base,witness,checked⟩

def analyzePayload {files : PublicPin.Files} (c : PayloadCertificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (graph : Nfa) (input : String) :
    Option MatchPipeline.Analyzed := do
  let base := c.base.base.base.base
  let methods := EdgeRoute.methods (CombinedMatch.stepper base.base.prior.base)
  let cert := base.base.prior.base.shared.outer.core.exec
  let x := Public.invocation rs time.worker cfg graph input
  let actual ← (DecodedMatch.worker cert.program (Seen.calls Public.collisions) methods x).toOption
  let draft ← SourceMatch.Report.draft cfg time.measured graph input actual.live.report
  let report := cert.base.report
  let iterator := {base.base.prior.iter with edges := CombinedMatch.stepper base.base.prior.base}
  let updated ← validateWitness c.witness report.report (ScalarRoute.replay iterator x.slots)
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) graph input
  return .ok (MatchRelA4ValidateRefine.toRecord updated.report,updated.status)

theorem analyze_payload_exact {files : PublicPin.Files} (c : PayloadCertificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (graph : Nfa) (input : String) :
    analyzePayload c rs time cfg graph input =
      DecodedMatch.analyzePrepared c.base.base.base.base rs time cfg graph input := by
  unfold analyzePayload DecodedMatch.analyzePrepared
  simp only [Bind.bind, Option.map_bind, Function.comp_apply]
  congr
  funext actual
  congr
  funext draft
  rw [← validate_witness_exact c.checked]
  cases validateWitness c.witness _ _ _ (MatchRelA4ValidateRefine.ofRecord draft) graph input <;> rfl

def executePayload {files : PublicPin.Files} (c : PayloadCertificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) : Wire := do
  match ← ArenaOwnership.prepare c.base.base rs cfg pattern with
  | .error e => MatchRoute.finish time cfg pattern input (.error e)
  | .ok (tree,g) =>
    match ← analyzePayload c rs time cfg g input with
    | .error _ => none
    | .ok (report,validation) => finish c.base.program tree g report validation

theorem execute_payload_exact {files : PublicPin.Files} (c : PayloadCertificate files)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    executePayload c rs time cfg pattern input = execute c.base rs time cfg pattern input := by
  simp only [executePayload,execute,analyze_payload_exact]

theorem public_payload_eq {files : PublicPin.Files} (c : PayloadCertificate files)
    (domain : Public.Domain rs time cfg pattern input) :
    executePayload c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_payload_exact c rs time cfg pattern input).trans (public_eq c.base domain)

end RegexRel.SourceMatch.Trust.MatchCleanup
