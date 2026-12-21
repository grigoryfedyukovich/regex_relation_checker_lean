module

public import RegexRel.SourceMatch.Trust.MatchPipeline
public import RegexRel.SourceMatch.Trust.WorkerLoop
public import RegexRel.SourceMatch.TimedAccounting

/-! Checked execution of the scalar Match worker and its report.

Decode the printed nfa_match_input body from the same capture as the
frontend and validator. The executable reads the original UTF-8 subject,
threads a live seen table through the decoded scalar branches and move
schedule, and feeds the actual terminal record to the draft and validator.
A released local is unavailable on the remainder of its cleanup path.
The post-mortem live record and action list are logical observations.
They do not return ownership to the caller.

The NFA methods retain their service hypotheses. Hashing uses a concrete
collision model, with arbitrary hash functions admitted by the simulation.
Clock origin and readings, clock widths, allocation, container primitives,
successful destructors and library calls retain the public domain contracts.
No hardware allocator, unwind or native compiler semantics is asserted.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MatchExecution

open MatchRelA4Matches (Methods)
open MatchRelC3Seen (Calls LiveRunning)
open MatchRelC3Timed (Fault Invocation Status)
open MatchSource (nanos asNanos)
open MatchRelG3RawNfa (NativeConfig resultRecord)
open RustNfaArena (Resources)
open RustNfaMatch (Key)
open Timed (Output)

structure Cleanup where
  accepted : List Nat
  interrupted : List Nat
  candidate : Nat
  deriving DecidableEq, Repr

structure Program where
  seed : Nat
  iter : BoolEdges
  control : WorkerEdges
  addition : AdditionSite
  owner : OwnerPlan
  layouts : WorkerResults
  cleanup : Cleanup
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨0, ⟨13,12⟩, pinnedWorkerEdges, pinnedAddition, pinnedOwnerPlan, pinnedWorkerResults,
    ⟨[8,7],[8,7],37⟩⟩

/-- Check every block label, including the final return. Preserve printed
operation order and separate the terminator before decoding operands. -/
def readBlock (raw : String) (i : Nat) : Option PublicPin.Block := do
  let code ← between ("    bb" ++ toString i ++ ": {\n") "\n    }" raw
  let operations ← (code.splitOn "\n").mapM (stripPrefix "        ")
  return ⟨operations.dropLast, ← operations.getLast?⟩

def readBody (rows : List String) : Option (List PublicPin.Block) := do
  let code ← stripSuffix "\n}\n" (PublicPin.pin6609.codeAt rows)
  let chunks := code.splitOn "\n\n"
  guard (chunks.length = 50)
  chunks.zipIdx.mapM fun (raw, pc) => readBlock raw pc

def dropSite (bs : List PublicPin.Block) (pc target : Nat) : Option Nat := do
  let .drop reg next ← decodeDrop (← bs[pc]?).terminator | none
  guard (next = target)
  return reg

def readCleanup (bs : List PublicPin.Block) : Option Cleanup := do
  guard ((← bs[49]?).terminator == "return;")
  return ⟨[← dropSite bs 45 46, ← dropSite bs 46 49],
    [← dropSite bs 47 48, ← dropSite bs 48 49], ← dropSite bs 30 47⟩

/-- Decode before checking the release profile. A well-formed altered
switch can therefore be exercised as a candidate while failing admission. -/
def candidate (rows : List String) : Option Program := do
  let bs ← readBody rows
  let [init] := (← bs[6]?).statements | none
  let initialCounter ← natural (← between "_13 = const " "_usize;" init)
  let .call 7 .start [.copy 1] 3 ← decodeCall (← bs[2]?).terminator | none
  let .call 15 .chars [.copy 2] 7 ← decodeCall (← bs[6]?).terminator | none
  let .call 14 .intoIter [.move 15] 8 ← decodeCall (← bs[7]?).terminator | none
  let .call 17 .nextChar [.copy 18] 10 ← decodeCall (← bs[9]?).terminator | none
  let [discr] := (← bs[10]?).statements | none
  let (19,.discriminant 17) ← decodeAssignment discr | none
  let .branch (.move 19) [(0,last),(1,scalar)] 11 ← decodeBranch (← bs[10]?).terminator | none
  let addition ← decodeAddition (← bs[20]?)
  guard (readsSum addition (← bs[addition.successor]?))
  return ⟨initialCounter,⟨last,scalar⟩,← decodeWorkerEdges bs,addition,
    ← decodeOwnerPlan bs,← decodeWorkerResults bs,← readCleanup bs⟩

def entryDecls := ["    let mut _14: std::str::Chars<'_>;",
  "    let mut _15: std::str::Chars<'_>;", "    let mut _17: std::option::Option<char>;",
  "    let mut _18: &mut std::str::Chars<'_>;", "    let mut _19: isize;"]

def decode (rows : List String) : Option Program := do
  let p ← candidate rows
  if PublicPin.pin6609.check rows = true ∧
     (entryDecls ++ loopDeclarations ++ workerCounterTypes ++ workerBranchTypes).all
       (PublicPin.pin6609.localDecls rows).contains = true ∧ p = canonical
  then some p else none

theorem decode_exact {rows : List String} {p : Program} (ok : decode rows = some p) :
    PublicPin.Bound PublicPin.pin6609 rows ∧ candidate rows = some p ∧ p = canonical := by
  obtain ⟨q,h,success⟩ := Option.bind_eq_some_iff.mp ok
  split at success
  · rename_i accepted
    cases success
    exact ⟨PublicPin.Body.check_iff.mp accepted.1,h,accepted.2.2⟩
  · contradiction

/-- In the logical cleanup frame, reject a repeated, foreign or missing
drop. For a capacity refusal the rejected candidate is still live before
bb30. Timeout never constructs it. -/
def release : List Nat → List Nat → Bool
  | live, [] => live.isEmpty
  | live, r :: rest => if r ∈ live then release (live.erase r) rest else false

/-- A drop list succeeds exactly when its local names form the multiset
of live owners. In particular a second drop of a unique owner fails. -/
theorem release_iff (live drops : List Nat) :
    release live drops = true ↔ drops.Perm live := by
  induction drops generalizing live with
  | nil => cases live <;> simp [release]
  | cons r rest ih =>
    rw [release,List.cons_perm_iff_perm_erase]
    by_cases h : r ∈ live <;> simp [h,ih]

def Cleanup.closes (c : Cleanup) : Status → Bool
  | .found | .exhausted => release [8,7] c.accepted
  | .timeout => release [8,7] c.interrupted
  | .stateLimit => release [37,8,7] (c.candidate :: c.interrupted)

theorem closes {rows : List String} {p : Program} (ok : decode rows = some p)
    (status : Status) : p.cleanup.closes status = true := by
  rw [(decode_exact ok).2.2]
  cases status <;> rfl

def nextSite (p : Program) (hasScalar : Bool) : Nat := p.iter.select hasScalar

theorem next_site_exact {rows : List String} {p : Program} (ok : decode rows = some p)
    (hasScalar : Bool) : nextSite p hasScalar = if hasScalar then 12 else 13 := by
  rw [(decode_exact ok).2.2]
  cases hasScalar <;> rfl

variable {T : Type}

def terminal (p : Program) (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (status : Status) (stop : RustNfaMatch.Stop) (action : Timed.Action) :
    Except Fault (Output T) :=
  let result := (p.layouts.layout status).pack "in_language" x.subject (seen.len s.seen)
      s.generated (nanos x.samples s.reads)
  if p.cleanup.closes status then
    .ok ⟨⟨result,s,stop,s.reads+1⟩,offset,[action]⟩
  else .error .callFailed

def finish (p : Program) (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) : Except Fault (Output T) :=
  let ns := nanos x.samples s.reads
  match m.accept x.graph s.subset with
  | none => .error .callFailed
  | some yes =>
    let status := if p.control.accepted.select yes = 39 then Status.found else Status.exhausted
    terminal p seen x offset s status (.decided yes) (.done ns yes)

def abort (p : Program) (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (sample : Nat) (refused : Option Key) :
    Except Fault (Output T) :=
  let ns := nanos x.samples s.reads
  match refused with
  | none => terminal p seen x offset s .timeout .timeout (.timeout ch sample ns)
  | some key => terminal p seen x offset s .stateLimit (.stateLimit key) (.limit ch key sample ns)

theorem finish_exact (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) : finish canonical seen m x offset s = Timed.eof seen m x offset s := by
  unfold finish Timed.eof
  cases m.accept x.graph s.subset with
  | none => rfl
  | some yes => cases yes <;> rfl

theorem abort_exact (seen : Calls T) (x : Invocation) (offset : Nat) (s : LiveRunning T)
    (ch : Scalar) (sample : Nat) (refused : Option Key) :
    abort canonical seen x offset s ch sample refused =
      .ok (Timed.abortLoop seen x offset s ch sample refused) := by
  cases refused <;> rfl

/-- bb33–34 saves the candidate before dropping the old subset. The returned
value comes from the new owner, not from the call result temporary. -/
def commit (p : Program) (offsetState : LiveRunning T) (ch : Scalar) (sample : Nat)
    (key : Key) (installed : Bool) (table : T)
    (resume : LiveRunning T → Except Fault (Output T)) : Except Fault (Output T) :=
  let owners := p.owner.entry offsetState.subset key
  match (p.owner.commit owners).bind (· p.owner.current) with
  | none => .error .callFailed
  | some subset =>
    (resume {offsetState with subset, seen := table, cursor := offsetState.cursor + 1}).map
      (Output.prepend (.pass ch key installed sample))

def retain (p : Program) (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (sample : Nat) (key : Key)
    (resume : LiveRunning T → Except Fault (Output T)) : Except Fault (Output T) :=
  match p.control.seen.select (seen.contains s.seen key) with
  | 33 => commit p s ch sample key false s.seen resume
  | 25 =>
    match p.control.capacity.select (decide (x.cap ≤ seen.len s.seen)) with
    | 27 => abort p seen x offset s ch sample (some key)
    | 31 =>
      let inserted := seen.insert s.seen (seen.cloneKey key)
      commit p s ch sample key true inserted.2 resume
    | _ => .error .callFailed
  | _ => .error .callFailed

def attempt (p : Program) (seen : Calls T) (m : Methods) (x : Invocation)
    (offset : Nat) (s : LiveRunning T) (ch : Scalar)
    (resume : LiveRunning T → Except Fault (Output T)) : Except Fault (Output T) :=
  let sample := nanos x.samples s.reads
  let polled := {s with reads := s.reads + 1}
  match p.control.deadline.select (decide (asNanos x.deadlineMs ≤ sample)) with
  | 16 => abort p seen x offset polled ch sample none
  | 20 =>
    match p.addition.step (2^64) s.generated with
    | .error fault => .error fault
    | .ok (21,counter) =>
      match m.advance x.graph x.slots s.subset ch with
      | none => .error .callFailed
      | some key => retain p seen x offset {polled with generated := counter} ch sample key resume
    | .ok _ => .error .callFailed
  | _ => .error .callFailed

def drive (p : Program) (seen : Calls T) (m : Methods) (x : Invocation) :
    Nat → Nat → LiveRunning T → Except Fault (Output T)
  | 0, _, _ => .error .callFailed
  | fuel+1, offset, s =>
    match Subject.read x.subject.toByteArray offset with
    | none => .error .callFailed
    | some none =>
      if nextSite p false = 13 then finish p seen m x offset s else .error .callFailed
    | some (some (ch,after)) =>
      if nextSite p true = 12 then attempt p seen m x after s ch (drive p seen m x fuel after)
      else .error .callFailed

def execute (p : Program) (seen : Calls T) (m : Methods) (x : Invocation) :
    Except Fault (Output T) :=
  match m.start x.graph x.slots with
  | none => .error .callFailed
  | some initial =>
    let owned := seen.cloneKey initial
    let table := (seen.insert seen.new owned).2
    drive p seen m x (x.subject.length + 1) 0 ⟨initial,table,0,p.seed,0⟩

theorem commit_exact (s : LiveRunning T) (ch : Scalar) (sample : Nat) (key : Key)
    (installed : Bool) (table : T) (resume : LiveRunning T → Except Fault (Output T)) :
    commit canonical s ch sample key installed table resume =
      (resume {s with subset := key, seen := table, cursor := s.cursor + 1}).map
        (Output.prepend (.pass ch key installed sample)) := rfl

theorem retain_exact (seen : Calls T) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (sample : Nat) (key : Key)
    (resume : LiveRunning T → Except Fault (Output T)) :
    retain canonical seen x offset s ch sample key resume =
      Timed.retainKey seen x offset s ch sample key resume := by
  unfold retain Timed.retainKey
  cases hit : seen.contains s.seen key with
  | true => rfl
  | false =>
    by_cases full : x.cap ≤ seen.len s.seen
    · rw [decide_eq_true full]
      simp only [Bool.false_eq_true, ↓reduceIte,ge_iff_le,full,abort_exact]
      rfl
    · rw [decide_eq_false full]
      simp only [Bool.false_eq_true, ↓reduceIte,ge_iff_le,full]
      rfl

theorem charge (value : Nat) :
    canonical.addition.step (2^64) value =
      if (Timed.addOne value).2 then .error .overflow else .ok (21,(Timed.addOne value).1) :=
  rfl

theorem attempt_exact (seen : Calls T) (m : Methods) (x : Invocation) (offset : Nat)
    (s : LiveRunning T) (ch : Scalar) (resume : LiveRunning T → Except Fault (Output T)) :
    attempt canonical seen m x offset s ch resume =
      Timed.attempt seen m x offset s ch resume := by
  unfold attempt Timed.attempt
  by_cases late : asNanos x.deadlineMs ≤ nanos x.samples s.reads
  · simp only [decide_eq_true late, ge_iff_le, ite_eq_left late]
    exact abort_exact ..
  · simp only [decide_eq_false late, ge_iff_le, ite_eq_right late, charge]
    cases (Timed.addOne s.generated).2 with
    | true => rfl
    | false =>
      cases m.advance x.graph x.slots s.subset ch with
      | none => rfl
      | some key => exact retain_exact ..

set_option maxRecDepth 8000 in
theorem drive_exact (seen : Calls T) (m : Methods) (x : Invocation) (fuel offset : Nat)
    (s : LiveRunning T) :
    drive canonical seen m x fuel offset s = Timed.drive seen m x fuel offset s := by
  induction fuel generalizing offset s with
  | zero => rfl
  | succ n ih =>
    rw [drive,Timed.drive]
    simp only [show nextSite canonical true = 12 from rfl,
      show nextSite canonical false = 13 from rfl, ↓reduceIte]
    cases Subject.read x.subject.toByteArray offset with
    | none => rfl
    | some item =>
      cases item with
      | none => exact finish_exact ..
      | some item =>
        obtain ⟨ch,after⟩ := item
        have tail : drive canonical seen m x n after = Timed.drive seen m x n after :=
          funext (ih after)
        change attempt canonical seen m x after s ch (drive canonical seen m x n after) = _
        rw [tail,attempt_exact]

/-- On admitted rows, this equality covers all fuels, overflow and
method failures, with no machine-width or totality preconditions. -/
theorem execute_exact {rows : List String} {p : Program} (ok : decode rows = some p)
    (seen : Calls T) (m : Methods) (x : Invocation) :
    execute p seen m x = Timed.run seen m x := by
  rw [(decode_exact ok).2.2,execute,Timed.run]
  cases m.start x.graph x.slots with
  | none => rfl
  | some initial => exact drive_exact ..


structure Certificate (files : PublicPin.Files) where
  base : MatchPipeline.Certificate files
  program : Program
  decoded : decode (Artifact.rows base.report.text) = some program

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← MatchPipeline.certify files
  match h : decode (Artifact.rows base.report.text) with
  | none => none
  | some program => return ⟨base,program,h⟩

open RustNfaArena (Nfa NfaWF)
open RustPublicParsedMatch (sourceWord)
open MatchRelC3Timed (CallsAgree BackendResult)

variable {files : PublicPin.Files}

/-- The actual worker construction is the input to the decoded validator.
In particular the subject for the replay is the original invocation subject.
The backend summary is never extracted from the mathematical comparison run. -/
def validate (cert : Certificate files) (m : Methods) (cfg : NativeConfig)
    (timing : MatchJSON.Measured) (x : Invocation) (backend : BackendResult) :
    Option (MatchReport.Record × Except MatchRelA4ValidateDecode.Error Unit) := do
  let draft ← Report.draft cfg timing x.graph x.subject backend
  let report := cert.base.report
  (decodedValidation report.report (replayFromMatches report.validator m x.slots)
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString timing.validationMs)
    (MatchRelA4ValidateRefine.ofRecord draft) x.graph x.subject).map
      (fun (updated, status) => (MatchRelA4ValidateRefine.toRecord updated,status))

def analyzePrepared (cert : Certificate files) (m : Methods) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (graph : Nfa) (subject : String) :
    Option MatchPipeline.Analyzed := do
  let x := Public.invocation rs time.worker cfg graph subject
  let actual ← (execute cert.program (Seen.calls Public.collisions) m x).toOption
  (validate cert m cfg time.measured x actual.live.report).map Except.ok

def analyze (cert : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern subject : String) :
    Option MatchPipeline.Analyzed := do
  let prepared ← MatchPipeline.prepare cert.base rs cfg pattern
  match prepared with
  | .error e => return .error e
  | .ok (_,graph) => analyzePrepared cert cert.base.link rs time cfg graph subject

/-- Amortize image admission over multiple invocations, retaining the
same parser object as the proof-carrying image. -/
def prepareCached (cert : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) : Option MatchPipeline.Prepared := do
  let p := cert.base.parser
  let parsed ← Parser.run p (Parser.recursiveWith p.alternation MatchRelB2MirEndpoint.defaultAddress
    cfg.policy) Parser.anchorsCall pattern
  match parsed with
  | .error diagnostic => pure (.error diagnostic)
  | .ok tree =>
    let graph ← Compiler.fromExpr cert.base.compiler rs (RustParserAnchors.eraseAnchors tree.expr)
    pure (.ok (tree, graph))

theorem prepare_cached_eq (cert : Certificate files) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) :
    prepareCached cert rs cfg pattern = MatchPipeline.prepare cert.base rs cfg pattern := by
  simp [prepareCached,MatchPipeline.prepare,Parser.runText,cert.base.parserDecoded]
  rfl

def analyzeCached (cert : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) : Option MatchPipeline.Analyzed := do
  let prepared ← prepareCached cert rs cfg pattern
  match prepared with
  | .error e => return .error e
  | .ok (_,graph) => analyzePrepared cert cert.base.link rs time cfg graph subject

theorem analyze_cached_eq (cert : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) :
    analyzeCached cert rs time cfg pattern subject = analyze cert rs time cfg pattern subject := by
  rw [analyzeCached, prepare_cached_eq, analyze]

def run (files : PublicPin.Files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) : Option MatchPipeline.Analyzed := do
  let cert ← certify files
  analyze cert rs time cfg pattern subject

/-- Construct an actual execution for any agreeing graph methods and
any concrete hash function, including a constant hash. A refused key is
absent from the hash table. The trace includes the extra terminal read. -/
theorem worker_total (cert : Certificate files) (hash : Seen.Hash) (m : Methods)
    (x : Invocation) {rs : Resources} (wf : NfaWF rs x.graph)
    (room : x.graph.states.length ≤ x.slots) (agree : CallsAgree m x.graph x.slots)
    (width : (sourceWord x.subject).length < 2^64) :
    ∃ model out, NfaProfile.Runs x model ∧
      execute cert.program (Seen.calls hash) m x = .ok out ∧
      Timed.Correct (Seen.laws hash) x 0 model out ∧
      out.live.elapsedReads = model.polls + 1 ∧
      out.live.report.visitedStates = 1 + (out.trace.filterMap Timed.Action.installed).length ∧
      (∀ key, model.stop = .stateLimit key →
        key ∉ Seen.project out.live.state.seen ∧ x.cap ≤ out.live.report.visitedStates) ∧
      Timed.follows (Timed.blocks out.trace) = true := by
  obtain ⟨model,out,ran,physical,good⟩ :=
    Timed.run_total (Seen.calls hash) (Seen.laws hash) m x wf room agree width
  obtain ⟨count,_,refused⟩ := Timed.seen_accounting physical good
  refine ⟨model,out,ran,?_,good,good.observations.2.1,count,refused,good.path.control_flow⟩
  rw [execute_exact cert.decoded,physical]

/-- This equality includes mismatched claims and failed services. It
requires no worker invariant and holds for an arbitrary incoming report. -/
theorem validate_backend (cert : Certificate files) (m : Methods) (cfg : NativeConfig)
    (timing : MatchJSON.Measured) (x : Invocation) (backend : BackendResult) :
    validate cert m cfg timing x backend =
      Report.run m cfg timing x.graph x.slots x.subject backend := by
  simp only [validate, Report.run, decoded_validation_eq_captured,
    certified_report_with_refresh cert.base.report.validator cert.base.report.timings m x.slots timing]
  rfl

/-- A forged Boolean backend verdict cannot return validator success
when replay of this very subject disagrees. The returned draft is unchanged. -/
theorem reject_inverted_claim (cert : Certificate files) (m : Methods) (cfg : NativeConfig)
    (timing : MatchJSON.Measured) (x : Invocation) (backend : BackendResult)
    (record : MatchReport.Record) (actual : Bool)
    (draft : Report.draft cfg timing x.graph x.subject backend = some record)
    (observed : Report.replay m x.slots x.graph x.subject = some actual)
    (wrong : record.verdict = if actual then .no else .yes) :
    validate cert m cfg timing x backend =
      some (record, .error (MatchRelA4ValidateRefine.mismatch
        (MatchRelA4ValidateRefine.recordServices MatchRelG3Diagnostic.debugString timing.validationMs)
        x.subject (!actual) actual)) := by
  have claim : MatchReportValidation.claim (MatchRelA4ValidateRefine.ofRecord record).verdict =
      some (!actual) := by
    cases actual <;> simp only [MatchRelA4ValidateRefine.ofRecord, wrong] <;> rfl
  rw [validate_backend, Report.run, draft]
  simp only [Option.bind]
  unfold Report.validate MatchRelA4ValidateRefine.checkRecordWithDebug
  rw [MatchRelA4ValidateRefine.captured_mismatch _ _ _ _ _ 0 (!actual) actual
    claim rfl observed (by cases actual <;> decide)]
  simp only [Option.map_some, MatchRelA4ValidateRefine.record_round_trip]

theorem validate_exact (cert : Certificate files) (m : Methods) (cfg : NativeConfig)
    (timing : MatchJSON.Measured) (x : Invocation) {hash : Seen.Hash}
    {model : RustNfaMatch.Report} {out : Output Seen.Table}
    (good : Timed.Correct (Seen.laws hash) x 0 model out) :
    validate cert m cfg timing x out.live.report =
      canonicalReport cert.base.report m cfg timing x model := by
  rw [canonicalReport, decoded_backend_project, ← good.observations.1]
  rfl

theorem prepared_of_run (cert : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (subject : String)
    (wf : NfaWF rs graph) (room : graph.states.length ≤ rs.stateSlots)
    (width : (sourceWord subject).length < 2^64)
    (m : Methods) (agree : CallsAgree m graph rs.stateSlots)
    {model : RustNfaMatch.Report}
    (ran : NfaProfile.Runs (Public.invocation rs time.worker cfg graph subject) model) :
    analyzePrepared cert m rs time cfg graph subject =
    (canonicalReport cert.base.report m cfg time.measured
      (Public.invocation rs time.worker cfg graph subject) model).map Except.ok := by
  let x := Public.invocation rs time.worker cfg graph subject
  obtain ⟨out,physical,good⟩ :=
    Timed.run_exact (Seen.calls Public.collisions) (Seen.laws Public.collisions)
      m x wf room agree width ran
  change ((execute cert.program (Seen.calls Public.collisions) m x).toOption.bind
    (fun o => (validate cert m cfg time.measured x o.live.report).map Except.ok)) = _
  rw [execute_exact cert.decoded,physical]
  exact congrArg (Option.map Except.ok) (validate_exact cert m cfg time.measured x good)

/-- The replacement methods are constrained only at the current graph and
its canonical subsets, and apply to both the worker and validator. -/
theorem prepared_agreement (cert : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (graph : Nfa) (subject : String)
    (wf : NfaWF rs graph) (room : graph.states.length ≤ rs.stateSlots)
    (width : (sourceWord subject).length < 2^64)
    (m : Methods) (agree : CallsAgree m graph rs.stateSlots) :
    analyzePrepared cert m rs time cfg graph subject =
      analyzePrepared cert cert.base.link rs time cfg graph subject := by
  let x := Public.invocation rs time.worker cfg graph subject
  have standard := cert.base.agreement graph rs.stateSlots
  obtain ⟨model,_,ran,_⟩ := worker_total cert Public.collisions m x wf room agree width
  rw [prepared_of_run cert rs time cfg graph subject wf room width m agree ran,
      prepared_of_run cert rs time cfg graph subject wf room width cert.base.link standard ran,
      replace_report_validator cert.base.report (x := x) wf room m agree,
      replace_report_validator cert.base.report (x := x) wf room cert.base.link standard]

theorem frontend_failure (cert : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern subject : String) (size : pattern.utf8ByteSize < 2^64)
    {diagnostic : MatchRelA4Unsupported.FrontendError}
    (failed : Parse.run cfg pattern = .error diagnostic) :
    analyze cert rs time cfg pattern subject = some (.error diagnostic) := by
  simp [analyze,MatchPipeline.prepare_exact cert.base rs cfg pattern size,failed]

/-- Original input text, checked parser and compiler, decoded timed loop,
actual backend report and validation. The execution witness here includes
the concrete collision table, offset, trace and all elapsed reads. -/
theorem checked_analysis_refines {rs : Resources} {time : Public.Time} {cfg : NativeConfig}
    {pattern subject : String} (cert : Certificate files)
    (domain : Public.Domain rs time cfg pattern subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy pattern.toList) :
    ∃ tree graph model observed outcome out,
      Public.Detail files.nfa rs time cfg pattern subject tree graph model observed outcome ∧
      let x := Public.invocation rs time.worker cfg graph subject
      let record := resultRecord cfg time.measured graph time.worker subject model
      MatchPipeline.prepare cert.base rs cfg pattern = some (.ok (tree, graph)) ∧
      execute cert.program (Seen.calls Public.collisions) cert.base.link x = .ok out ∧
      Timed.Correct (Seen.laws Public.collisions) x 0 model out ∧
      validate cert cert.base.link cfg time.measured x out.live.report = some (record, .ok ()) ∧
      analyze cert rs time cfg pattern subject = some (.ok (record, .ok ())) ∧
      Public.analyze files rs time cfg pattern subject = some (.ok (.inl record), [.graph,.expression]) ∧
      Public.Answer (Public.Fit rs time cfg pattern subject)
        (Public.Member cfg pattern subject) record := by
  obtain ⟨tree, graph, model, observed, outcome, detail, _, _, finished, publicResult, answer⟩ :=
    checked_public_match_report_refines cert.base.report domain admitted
  let x := Public.invocation rs time.worker cfg graph subject
  have agree := cert.base.agreement graph rs.stateSlots
  obtain ⟨out,physical,good⟩ :=
    Timed.run_exact (Seen.calls Public.collisions) (Seen.laws Public.collisions)
      cert.base.link x detail.layout.wf detail.layout.slots agree domain.scalarWidth detail.worker.model
  have actual := (execute_exact cert.decoded (Seen.calls Public.collisions) cert.base.link x).trans physical
  have prepared : MatchPipeline.prepare cert.base rs cfg pattern = some (.ok (tree, graph)) := by
    have bytes := domain.parser.bytes.trans_lt (by decide : MatchRelB2MirSafety.sliceLimit < 2 ^ 64)
    simp [MatchPipeline.prepare_exact cert.base rs cfg pattern bytes, detail.parsed, detail.built]
  have reported := (replace_report_validator cert.base.report (x := x) detail.layout.wf detail.layout.slots
    cert.base.link agree cfg time.measured model).trans finished
  have checked := (validate_exact cert cert.base.link cfg time.measured x good).trans reported
  refine ⟨tree, graph, model, observed, outcome,out,detail,prepared,actual,good,checked,?_,publicResult,answer⟩
  simp only [analyze,prepared,Bind.bind,Option.bind]
  rw [prepared_of_run cert rs time cfg graph subject detail.layout.wf detail.layout.slots
    domain.scalarWidth cert.base.link agree detail.worker.model,reported]
  rfl

end RegexRel.SourceMatch.Trust.MatchExecution
