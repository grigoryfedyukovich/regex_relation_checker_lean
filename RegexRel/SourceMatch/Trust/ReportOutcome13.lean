module

public import RegexRel.SourceMatch.Trust.EnumCallers13
public import RegexRel.SourceMatch.Trust.WitnessReplay13

/-! Decode the five outcome-dispatch arms of report_from_match_outcome,
including the status switch, concrete verdicts, witness presence, and
diagnostic texts. The projected status ordinals use the existing
BackendStatus model; physical Rust discriminant representation is still
an external correspondence issue. The symbolic IN_LANGUAGE constant
is checked at the closure call and interpreted by the existing model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ReportOutcome13

open PublicPin (Body pin15156 pin15354 pin15365)
open CharsetGraph12 (bodyFor certify)
open MatchRelA4MatchReport (capturedReport Branch)
open MatchCLI (Status)
open MatchReport (Code RawResult Record)
open MatchJSON (Settings)
open RustNfaArena (Nfa Resources)
open MatchRelG3RawNfa (NativeConfig)
open LiveBuild (Plan)
open RunReport (Cut Allocation Draft reserve textAllocation)

structure Arm where
  verdict : Status
  witness : Bool
  id : String
  message : String
  deriving DecidableEq, Repr

def Arm.branch (a : Arm) : Branch := ⟨a.verdict,a.witness,a.id,a.message⟩

def status : String → Option Status
  | "Yes" => some .yes
  | "No" => some .no
  | "Unknown" => some .unknown
  | "Unsupported" => some .unsupported
  | _ => none

def readStatus (line reg : String) : Option Status := do
  status (← RepeatGuard10.enclosed line (reg ++ " = Verdict::") ";")

def readTuple (line verdict witness : String) : Option (String × String) := do
  let encoded ← RepeatGuard10.enclosed line
    ("_12 = (move " ++ verdict ++ ", move " ++ witness ++ ", const \"") "\");"
  let [id,msg] := encoded.splitOn "\", const \"" | none
  return (id,msg)

def readNone (b : Body) (pc : Nat) (verdict witness : String) : Option Arm := do
  let block ← b.blocks[pc]?
  let [tag,absent,tuple] := block.statements | none
  guard (absent == witness ++ " = std::option::Option::<Witness>::None;" &&
    block.terminator == "goto -> bb9;")
  let fields ← readTuple tuple verdict witness
  return ⟨← readStatus tag verdict,false,fields.1,fields.2⟩

def readFound (b closure : Body) : Option Arm := do
  guard (EscapeValue13.wiring b pin15156 [7] && EscapeValue13.wiring closure pin15365 [0,1])
  let start ← b.blocks[6]?
  let [tag,source] := start.statements | none
  guard (source == "_17 = &(_3.1: std::option::Option<std::string::String>);" &&
    start.terminator == "_16 = <std::option::Option<std::string::String> as Clone>::clone(move _17) -> [return: bb7, unwind unreachable];")
  let finish ← b.blocks[8]?
  let [tuple] := finish.statements | none
  guard (finish.terminator == "goto -> bb9;")
  let fields ← readTuple tuple "_14" "_15"
  return ⟨← readStatus tag "_14",true,fields.1,fields.2⟩

structure Program where
  dispatch : RepeatGuard10.Switch
  found : Arm
  exhausted : Arm
  limit : Arm
  timeout : Arm
  unsupported : Arm
  attachOn : Status
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨[(0,6),(1,5),(2,4),(3,3),(4,2)],1⟩,
    ⟨.yes,true,"match.yes","input belongs to the language"⟩,
    ⟨.no,false,"match.no","input does not belong to the language"⟩,
    ⟨.unknown,false,"match.state_limit","analysis reached the configured product-state limit"⟩,
    ⟨.unknown,false,"match.timeout","analysis reached the configured timeout"⟩,
    ⟨.unknown,false,"match.unsupported","this backend does not implement this entry point directly (internal error)"⟩,
    .no⟩

def read (bs : List Body) : Option Program := do
  let b ← bodyFor pin15156 bs
  guard (b.blocks.length == 17 && EscapeValue13.wiring b pin15156 [1,9,10,11,12,13,14,15,16])
  let head ← b.blocks[0]?
  guard (head.statements == ["_13 = discriminant((_3.0: analysis::BackendStatus));"])
  return ⟨← ParserControls13.readSwitch head.terminator "switchInt(move _13) -> [",
    ← readFound b (← bodyFor pin15365 bs),
    ← readNone b 5 "_18" "_19", ← readNone b 4 "_20" "_21",
    ← readNone b 3 "_22" "_23", ← readNone b 2 "_24" "_25",
    ← status (← EnumCallers13.readPromotion (← bodyFor pin15354 bs) "Verdict")⟩

def templates : List Body := [pin15156,pin15354,pin15365]
def decodeBodies (bs : List Body) : Option {p : Program // p = canonical} := certify canonical (read bs)
def admit (bs : List Body) : Bool := (decodeBodies bs).isSome

structure Image (rows : List String) where
  code : {p : Program // p = canonical}
  decoded : decodeBodies Fix04.PublicPin.pinBodies = some code
  bound : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true

def load (rows : List String) : Option (Image rows) := do
  match h : decodeBodies Fix04.PublicPin.pinBodies with
  | none => none
  | some p => if hb : templates.all (fun t => (bodyFor t Fix04.PublicPin.pinBodies).any (·.check rows)) = true then
      some ⟨p,h,hb⟩ else none

def tag : Code → Nat
  | .found => 0
  | .exhausted => 1
  | .limit => 2
  | .timeout => 3
  | .unsupported => 4

def branch (p : Program) (k : Code) : Option Branch :=
  match p.dispatch.target (tag k) with
  | 6 => some p.found.branch
  | 5 => some p.exhausted.branch
  | 4 => some p.limit.branch
  | 3 => some p.timeout.branch
  | 2 => some p.unsupported.branch
  | _ => none

theorem branch_exact (im : Image rows) (k : Code) :
    branch im.code.val k = some (capturedReport.branch k) := by
  rw [im.code.property]
  cases k <;> rfl

def modelImage (p : Program) : Option MatchRelA4MatchReport.Image := do
  return ⟨← branch p .found, ← branch p .exhausted, ← branch p .limit,
    ← branch p .timeout, ← branch p .unsupported,p.attachOn,"in_language"⟩

theorem image_exact (im : Image rows) :
    modelImage im.code.val = some capturedReport := by
  rw [im.code.property]
  rfl

def witnessAllocations (image : MatchRelA4MatchReport.Image) (raw : RawResult) : List Allocation :=
  if (image.branch raw.code).useWitness then
    match raw.witness with
    | none => []
    | some value => [textAllocation .witnessValue value,textAllocation .witnessRelation image.relation]
  else []

/-- The diagnostic-input reservation consumes the reached enum equality
    caller destination, not a separately supplied test. -/
def attach {rows : List String} {parser : ParserBranch12.Image rows}
    (caller : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (p : PublicMatchOwnership.Program) (input : String) (record : Record)
    (owners : List Allocation) : Plan Cut Draft :=
  let finish := fun requests => reserve owners requests fun owned =>
    .done ((PublicMatchOwnership.attach p input record).map fun (result,released) =>
      ⟨result,released,owned⟩)
  match EnumCallers13.reportRun caller enums (MatchRelA4ValidateRefine.ofRecord record).verdict with
  | some 13 => finish [textAllocation .diagnosticInput input]
  | some 16 => finish []
  | _ => .done none

theorem attach_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (caller : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (p : PublicMatchOwnership.Program) (input : String) (record : Record)
    (owners : List Allocation) :
    attach caller enums p input record owners = RunReport.attach p input record owners := by
  unfold attach RunReport.attach
  rw [EnumCallers13.report_exact]
  cases h : record.verdict <;> simp only [MatchRelA4ValidateRefine.ofRecord,h,MatchRelA4ValidateRefine.toVerdict] <;> rfl

/-- Use the decoded image for both witness allocation and base arguments.
    Reuse the checked base constructor and the exact existing ownership
    schedule. No native allocation trace is invented. -/
def draft {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enumCaller : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    Plan Cut Draft :=
  match modelImage im.code.val with
  | none => .done none
  | some image =>
    let backend := actual.live.report
    reserve (RunReport.initialOwners actual) (witnessAllocations image backend.raw) fun witnessOwners =>
      match MatchRelA4MatchReport.executeWitness image backend.raw with
      | none => .done none
      | some witness =>
        match RunReport.resolvedRuntime cfg with
        | none => .done none
        | some values =>
          let args := MatchRelA4MatchReport.arguments image MatchRelA4MatchReport.modelCalls graph
            backend.raw cfg.settings time.measured.parsingMs time.measured.buildMs MatchRelG3ApiEntry.defaultBackend
          let args := {args with witness}
          if (MatchRelA4MatchReport.modelBase args).total < 2^128 then
            reserve witnessOwners (RunReport.baseAllocations
              {values with assumptions := .strings (ReportText.assumptions c.text caller.settings)}
              args.id args.message) fun owners =>
              match (MatchRelA4BaseReport.runBase MatchRelA4BaseReport.pinnedBase values args).bind
                  (MatchRelA4BaseReport.project cfg.settings) with
              | none => .done none
              | some record => attach enumCaller enums c.base.diagnostic input record
                  (owners.filter fun o => !o.isBackend)
          else .done none

theorem draft_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enumCaller : EnumCallers13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    draft im enumCaller enums c time caller cfg graph input actual =
      RunReport.draft c time caller cfg graph input actual := by
  simp only [draft,image_exact,RunReport.draft,attach_exact]
  rfl

/-- Compose the decoded draft with the independent replay decision. The
    worker receipt supplies the backend values and the draft supplies
    the actual report verdict and retained owners. -/
def decision {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enumCaller : EnumCallers13.Image rows)
    (witness : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    Plan Cut Bool :=
  (draft im enumCaller enums c time caller cfg graph input actual).bind fun d =>
    WitnessReplay13.plan witness enums c rs graph input d.owners
      (MatchRelA4ValidateRefine.ofRecord d.record).verdict

theorem decision_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enumCaller : EnumCallers13.Image rows)
    (witness : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker) :
    (decision im enumCaller witness enums c rs time caller cfg graph input actual).result =
      (RunReport.draft c time caller cfg graph input actual).result.bind fun d =>
        WitnessDispatch13.expected (MatchRelA4ValidateRefine.ofRecord d.record).verdict
          (WitnessReplay13.observed c rs graph input) := by
  simp only [decision,Plan.result_bind,draft_exact,WitnessReplay13.plan_exact]

theorem analysis_status {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image rows) (enumCaller : EnumCallers13.Image rows)
    (witness : WitnessDispatch13.Image rows) (enums : EnumBridge12.Image parser)
    (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (caller cfg : NativeConfig) (graph : Nfa) (input : String) (actual : ForwardMatch.Worker)
    (a : PublicMatchExecution.Analysis)
    (returned : (RunReport.plan c rs time caller cfg graph input actual).result = some a) :
    (decision im enumCaller witness enums c rs time caller cfg graph input actual).result =
      some (WitnessReplay13.statusBit a.validation) := by
  simp only [RunReport.plan,RunReport.track_result,RunReport.untracked,Plan.result_bind,Plan.result_mapValue] at returned
  cases got : (RunReport.draft c time caller cfg graph input actual).result with
  | none => simp [got] at returned
  | some d =>
    simp only [got,Option.bind_some] at returned
    cases validated : (RunReport.validationPlan c rs time graph input d).result with
    | none => simp [validated] at returned
    | some out =>
      simp only [validated,Option.map_some] at returned
      cases returned
      simp only [decision,Plan.result_bind,draft_exact,got,Option.bind_some]
      exact WitnessReplay13.validation_status witness enums c rs time graph input d out validated

end RegexRel.SourceMatch.Trust.ReportOutcome13
