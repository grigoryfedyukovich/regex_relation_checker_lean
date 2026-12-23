module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.SourceMatch.Trust.LeafAnalyzeValidation

/-! Execute the independent witness comparison and the typed mismatch
publication. The verdict Eq compares actual tags. The admitted callback
supplies the NFA bit for the original subject. On a mismatch the decoded
format arguments and template produce the internal error before any
witness replacement, clock update or analyzer release. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafWitnessValidation

open LeafDotFrames (fields)
open MatchRelA4ValidateDecode (Error Matches Report Services verdictTag)
open MatchReportValidation (Verdict claim)
open MatchRelG3RawNfa (NativeConfig)
open MatchCleanup (Validation WitnessEdit finishWitness)
open PublicMatchExecution (Analysis ImageText)
open PublicPin (Block pin14671 pin14879 pin64098)
open RustNfaArena (Nfa Resources)

inductive Argument where
  | subject | claimed | observed
  deriving DecidableEq, Repr

structure Message where
  beforeSubject : String
  beforeClaim : String
  beforeObserved : String
  arguments : List Argument
  deriving DecidableEq, Repr

structure Code where
  promoted : Verdict
  message : Message
  deriving DecidableEq

def canonical : Code :=
  ⟨.yes,⟨"match(", ") reported ", " but independent NFA replay says ",
    [.subject,.claimed,.observed]⟩⟩

/-- The derived Debug body gives an independent ordinal-to-variant check
for the Verdict representation used by the validator. -/
def verdictDebug : PublicPin.Body :=
  ⟨64037,64044,64080,
    "fn report::<impl at src/report.rs:13:23: 13:28>::fmt(_1: &Verdict, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",
    1,[
      ⟨["_4 = discriminant((*_1));"], "switchInt(move _4) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1];"⟩,
      ⟨[], "unreachable;"⟩,
      ⟨["_3 = const \"Unsupported\";"], "goto -> bb6;"⟩,
      ⟨["_3 = const \"Unknown\";"], "goto -> bb6;"⟩,
      ⟨["_3 = const \"No\";"], "goto -> bb6;"⟩,
      ⟨["_3 = const \"Yes\";"], "goto -> bb6;"⟩,
      ⟨[], "_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb7, unwind unreachable];"⟩,
      ⟨[], "return;"⟩]⟩

def verdictNamed : String → Option Verdict
  | "Yes" => some .yes
  | "No" => some .no
  | "Unknown" => some .unknown
  | "Unsupported" => some .unsupported
  | _ => none

def readTags (blocks : List Block) : Option (List (Verdict × Nat)) := do
  let head ← blocks[0]?
  guard (head.statements == ["_4 = discriminant((*_1));"])
  let .branch (.move 4) branches 1 ← decodeBranch head.terminator | none
  branches.mapM fun (tag,pc) => do
    let block ← blocks[pc]?
    let [assign] := block.statements | none
    guard (block.terminator == "goto -> bb6;")
    let name ← between "_3 = const \"" "\";" assign
    return (← verdictNamed name,tag)

def decodeTags (mir : String) : Option (List (Verdict × Nat)) := do
  guard (verdictDebug.check (Artifact.rows mir))
  readTags verdictDebug.blocks

theorem verdict_tags_exact {mir : String} (bound : PublicPin.Bound verdictDebug (Artifact.rows mir)) :
    decodeTags mir = some [(Verdict.yes,0),(.no,1),(.unknown,2),(.unsupported,3)] := by
  simp only [decodeTags, PublicPin.Body.check_iff.mpr bound, guard, ↓reduceIte, Pure.pure,
    Bind.bind, Option.bind_some]
  decide +kernel

def readPromotion (blocks : List Block) : Option Verdict := do
  let [block] := blocks | none
  guard (block.terminator == "return;")
  let [value,borrow] := block.statements | none
  guard (borrow == "_0 = &_1;")
  if value == "_1 = Verdict::Yes;" then return .yes
  if value == "_1 = Verdict::No;" then return .no
  none

def readSegments (width count : Nat) (quoted : String) : Option (String × String × String) := do
  let bytes ← LexicalRoute.bytes quoted.toList
  guard (bytes.length == width && count == 3)
  let (first, 192 :: rest) ← LexicalRoute.shortLiteral bytes | none
  let (second, 192 :: rest) ← LexicalRoute.shortLiteral rest | none
  let (third, [192,0]) ← LexicalRoute.shortLiteral rest | none
  return (first,second,third)

def boolRole : Nat → Option Argument
  | 1 => some .claimed
  | 2 => some .observed
  | _ => none

def readMessage (blocks : List Block) : Option Message := do
  let first ← blocks[9]?
  let second ← blocks[10]?
  let third ← blocks[11]?
  let collect ← blocks[12]?
  let format ← blocks[13]?
  let use ← blocks[14]?
  let publish ← blocks[15]?
  let exit ← blocks[25]?
  let [input,claim,observed,tuple,debugRef] := first.statements | none
  guard ([input,claim,observed,tuple] ==
    ["_17 = &_3;", "_18 = &_8;", "_19 = &_7;", "_16 = (move _17, move _18, move _19);"])
  let [debugAlias] ← fields debugRef "_§ = no_retag copy (_16.0: &&str);" | none
  let [debugSlot,debugArg] ← fields first.terminator
    "_§ = core::fmt::rt::Argument::<'_>::new_debug::<&str>(copy _§) -> [return: bb10, unwind unreachable];" | none
  guard (debugAlias == debugArg)
  let [claimRef] := second.statements | none
  let [observedRef] := third.statements | none
  let [claimAlias, claimField] ← fields claimRef "_§ = no_retag copy (_16.§: &bool);" | none
  let [observedAlias, observedField] ← fields observedRef "_§ = no_retag copy (_16.§: &bool);" | none
  let [claimSlot, claimArg] ← fields second.terminator
    "_§ = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _§) -> [return: bb11, unwind unreachable];" | none
  let [observedSlot, observedArg] ← fields third.terminator
    "_§ = core::fmt::rt::Argument::<'_>::new_display::<bool>(copy _§) -> [return: bb12, unwind unreachable];" | none
  guard (claimAlias == claimArg && observedAlias == observedArg)
  let roles : List (Nat × Argument) :=
    [(debugSlot,.subject),(claimSlot,← boolRole claimField),(observedSlot,← boolRole observedField)]
  guard (decide ((roles.map Prod.fst).Nodup))
  let [array,compiled,shared] := collect.statements | none
  let [a,b,c] ← fields array "_20 = [move _§, move _§, move _§];" | none
  guard (decide ([a,b,c] : List Nat).Nodup && shared == "_25 = &_20;")
  let decodedRoles ← [a,b,c].mapM (fun slot => List.lookup slot roles)
  let bytes ← between "_24 = const b\"" "\";" compiled
  let [width,count] ← fields collect.terminator
    "_15 = Arguments::<'_>::new::<§, §>(move _24, copy _25) -> [return: bb13, unwind unreachable];" | none
  let (beforeSubject,beforeClaim,beforeObserved) ← readSegments width count bytes
  guard (format.statements.isEmpty &&
    format.terminator == "_14 = format(move _15) -> [return: bb14, unwind unreachable];")
  guard (use.statements.isEmpty &&
    use.terminator == "_13 = must_use::<std::string::String>(move _14) -> [return: bb15, unwind unreachable];")
  guard (publish.statements == ["_12 = AnalyzeError::Internal(move _13);",
    "_0 = Result::<(), AnalyzeError>::Err(move _12);"] && publish.terminator == "goto -> bb25;")
  guard (exit.statements.isEmpty && exit.terminator == "return;")
  return ⟨beforeSubject,beforeClaim,beforeObserved,decodedRoles⟩

def read (validator promoted equality : List Block) : Option Code := do
  guard (LeafAnalyzeReturns.checkEquality equality)
  let start ← validator[5]?
  let verdict ← validator[7]?
  let compare ← validator[8]?
  guard (start.statements.isEmpty && start.terminator == "_6 = Instant::now() -> [return: bb6, unwind unreachable];")
  guard (verdict.statements ==
    ["_9 = &((*_1).4: report::Verdict);", "_10 = const analysis::validate_match_witness::promoted[0];"] &&
    verdict.terminator == "_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];")
  guard (compare.statements == ["_11 = Ne(copy _7, copy _8);"])
  return ⟨← readPromotion promoted, ← readMessage validator⟩

def pinned : Option Code := read pin14671.blocks pin14879.blocks pin64098.blocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem pinned_exact : pinned = some canonical := by decide +kernel

def decode (mir : String) : Option Code := do
  let rows := Artifact.rows mir
  guard ([pin14671,pin14879,pin64098].all (·.check rows))
  pinned

def Message.render (message : Message) (debug : String → String) (input : String)
    (claimed actual : Bool) : Option Error := do
  let argument := fun
    | Argument.subject => debug input
    | .claimed => toString claimed
    | .observed => toString actual
  let [one,two,three] := message.arguments.map argument | none
  let formatted := message.beforeSubject ++ one ++ message.beforeClaim ++ two ++
    message.beforeObserved ++ three
  return .internal formatted

theorem message_exact (svc : Services) (input : String) (claimed actual : Bool) :
    canonical.message.render svc.debugInput input claimed actual =
      some (MatchRelA4ValidateRefine.mismatch svc input claimed actual) := rfl

theorem compare_exact (verdict : Verdict) (determinate : (claim verdict).isSome = true) :
    claim verdict = some (verdictTag verdict == verdictTag canonical.promoted) := by
  cases verdict <;> first | rfl | contradiction

structure Receipt (P : Type) where
  result : Validation P
  blocks : List Nat
  compared : Option (Bool × Bool)

def execute {rows : List String} (code : Code) (edit : WitnessEdit)
    (branches : ReportBranchCertificate rows) (replay : Matches) (svc : Services)
    (report : Report P) (graph : Nfa) (input : String) : Option (Receipt P) :=
  if branches.edges.route report.verdict = 4 then
    some ⟨⟨report,.ok (),[]⟩, [0,1,3,4,25], none⟩
  else do
    let started ← svc.now
    let actual ← replay graph input
    let claimed := verdictTag report.verdict == verdictTag code.promoted
    let entered := [0,2,3,5,6,7,8]
    let compared := some (actual,claimed)
    match branches.edges.mismatch.select (actual != claimed) with
    | 16 =>
      let result ← finishWitness edit svc report started
      let witnessSteps := if report.witness.isSome then [18,19,20] else []
      return ⟨result,entered ++ [16,17] ++ witnessSteps ++ [21,22,23,24,25],compared⟩
    | 9 =>
      let error ← code.message.render svc.debugInput input claimed actual
      return ⟨⟨report,.error error,[]⟩,entered ++ [9,10,11,12,13,14,15,25],compared⟩
    | _ => none

def run {rows : List String} (edit : WitnessEdit) (branches : ReportBranchCertificate rows)
    (replay : Matches) (svc : Services) (report : Report P) (graph : Nfa) (input : String) :
    Option (Receipt P) :=
  pinned.bind fun code => execute code edit branches replay svc report graph input

theorem execute_exact {rows : List String} (edit : WitnessEdit) (branches : ReportBranchCertificate rows)
    (replay : Matches) (svc : Services) (report : Report P) (graph : Nfa) (input : String) :
    (execute canonical edit branches replay svc report graph input).map Receipt.result =
      MatchCleanup.validateWitness edit branches replay svc report graph input := by
  unfold execute MatchCleanup.validateWitness
  by_cases skipped : branches.edges.route report.verdict = 4
  · simp [skipped]
  · have determined : (claim report.verdict).isSome = true := by
      rw [certified_report_dispatch] at skipped
      cases seen : (claim report.verdict).isSome <;> simp [seen] at skipped ⊢
    rw [compare_exact report.verdict determined]
    simp only [skipped, ↓reduceIte, Bind.bind, Option.bind_some, Option.map_bind, Function.comp_apply]
    congr 1
    funext started
    congr 1
    funext actual
    rw [certified_report_compare]
    by_cases same : actual = (verdictTag report.verdict == verdictTag canonical.promoted)
    · simp only [same, ↓reduceIte, Option.map_bind]
      cases finishWitness edit svc report started <;> rfl
    · simp [same,message_exact]

theorem run_exact {rows : List String} (edit : WitnessEdit) (branches : ReportBranchCertificate rows)
    (replay : Matches) (svc : Services) (report : Report P) (graph : Nfa) (input : String) :
    (run edit branches replay svc report graph input).map Receipt.result =
      MatchCleanup.validateWitness edit branches replay svc report graph input := by
  unfold run
  rw [pinned_exact]
  exact execute_exact edit branches replay svc report graph input

theorem library_code {mir : String} (image : PublicPin.Image mir.toUTF8 Fix04.PublicPin.pinBodies) :
    decode mir = pinned := by
  have validator := image.read (List.mem_of_getElem? (i := 26) (a := pin14671) rfl)
  have promotion := image.read (List.mem_of_getElem? (i := 27) (a := pin14879) rfl)
  have equality := image.read (List.mem_of_getElem? (i := 158) (a := pin64098) rfl)
  simp [decode,guard,PublicPin.Body.check_iff.mpr validator,
    PublicPin.Body.check_iff.mpr promotion,PublicPin.Body.check_iff.mpr equality]

def validate {files : PublicPin.Files} (c : ForwardMatch.Certificate files) (rs : Resources) (time : Public.Time)
    (graph : Nfa) (input : String) (record : MatchReport.Record) :=
  let report := (ForwardMatch.route c).base.shared.outer.core.exec.base.report
  let it := (ForwardMatch.route c).iter.program
  let replay : Matches := fun receiver subject =>
    ((ScalarRoute.executeBytes it (ForwardMatch.methods c) receiver rs.stateSlots subject.toUTF8).result.bind
      MatchRelA4Matches.Result.observe).map (·.exit.bit)
  run c.base.witness report.report replay
    (reportServicesFromTimings report.timings MatchRelG3Diagnostic.debugString time.measured.validationMs)
    (MatchRelA4ValidateRefine.ofRecord record) graph input

theorem validate_exact {files : PublicPin.Files} (c : ForwardMatch.Certificate files) (rs : Resources)
    (time : Public.Time) (graph : Nfa) (input : String) (record : MatchReport.Record) :
    (validate c rs time graph input record).map Receipt.result =
      ForwardMatch.validate c rs time graph input record := by
  unfold validate ForwardMatch.validate
  exact run_exact _ _ _ _ _ _ _

def analyze {files : PublicPin.Files} (c : ForwardMatch.Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (graph : Nfa) (input : String) : Option Analysis := do
  let actual ← (ForwardMatch.worker c rs time cfg graph input).toOption
  let (record,released) ← ForwardMatch.draft c cfg time graph input actual actual.live.report
  let updated ← validate c rs time graph input record
  return ⟨actual,MatchRelA4ValidateRefine.toRecord updated.result.report,
    updated.result.status,released,updated.result.released⟩

theorem analyze_exact {files : PublicPin.Files} (c : ForwardMatch.Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (graph : Nfa) (input : String) :
    analyze c rs time cfg graph input = ForwardMatch.analyze c rs time cfg graph input := by
  unfold analyze ForwardMatch.analyze
  simp only [Bind.bind]
  congr 1
  funext actual
  congr 1
  funext drafted
  rcases drafted with ⟨record,released⟩
  rw [← validate_exact]
  cases validate c rs time graph input record <;> rfl

theorem mismatch_retains {rows : List String} (edit : WitnessEdit) (branches : ReportBranchCertificate rows)
    (replay : Matches) (svc : Services) (report : Report P) (graph : Nfa) (input : String)
    (claimed actual : Bool) (started : Nat) (verdict : claim report.verdict = some claimed)
    (now : svc.now = some started) (observed : replay graph input = some actual)
    (different : actual ≠ claimed) :
    run edit branches replay svc report graph input =
      some ⟨⟨report,.error (MatchRelA4ValidateRefine.mismatch svc input claimed actual),[]⟩,
        [0,2,3,5,6,7,8,9,10,11,12,13,14,15,25], some (actual,claimed)⟩ := by
  have determined : (claim report.verdict).isSome = true := by simp [verdict]
  have exactClaim : claimed = (verdictTag report.verdict == verdictTag canonical.promoted) :=
    Option.some.inj (verdict.symm.trans (compare_exact report.verdict determined))
  unfold run
  rw [pinned_exact]
  simp only [Option.bind_some, execute, certified_report_dispatch, determined, ↓reduceIte, Nat.reduceEqDiff,
    now, observed, Bind.bind, ← exactClaim, certified_report_compare, different, message_exact]
  rfl

theorem mismatch_residual {rows : List String} (edit : WitnessEdit) (branches : ReportBranchCertificate rows)
    (replay : Matches) (svc : Services) (report : Report P) (graph : Nfa) (input : String)
    (claimed actual : Bool) (started : Nat) (verdict : claim report.verdict = some claimed)
    (now : svc.now = some started) (observed : replay graph input = some actual)
    (different : actual ≠ claimed) :
    ((run edit branches replay svc report graph input).bind fun receipt =>
      LeafAnalyzeValidation.run receipt.result.status) =
      some ⟨.error (LeafAnalyzeValidation.encode (MatchRelA4ValidateRefine.mismatch svc input claimed actual)),
        [26,27,29],30⟩ := by
  rw [mismatch_retains edit branches replay svc report graph input claimed actual started
    verdict now observed different, Option.bind_some, LeafAnalyzeValidation.run_exact]

end RegexRel.SourceMatch.Trust.LeafWitnessValidation
