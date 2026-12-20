module

public import RegexRel.SourceMatch.Trust.Refinement
public import RegexRel.MatchRelC3TimedImage

@[expose] public section
namespace RegexRel.SourceMatch.Trust

structure BoolEdges where
  whenFalse : Nat
  whenTrue : Nat
  deriving DecidableEq, Repr

def BoolEdges.select (edges : BoolEdges) (value : Bool) : Nat :=
  if value then edges.whenTrue else edges.whenFalse

def decodeBoolEdges (flag : Nat) (text : String) : Option BoolEdges := do
  let .branch (.move reg) [(0, onFalse)] onTrue ← decodeBranch text | none
  guard (reg == flag)
  return ⟨onFalse, onTrue⟩

def decodeEmptySwitch (blocks : List PublicPin.Block) (atBlock flag : Nat) : Option BoolEdges := do
  let block ← blocks[atBlock]?
  guard block.statements.isEmpty
  decodeBoolEdges flag block.terminator

structure WorkerEdges where
  deadline : BoolEdges
  seen : BoolEdges
  capacity : BoolEdges
  accepted : BoolEdges
  deriving DecidableEq, Repr

/-- Recognize the comparison and direct-call operands feeding four
worker branches. Return the corresponding decoded branch targets. -/
def decodeWorkerEdges (blocks : List PublicPin.Block) : Option WorkerEdges := do
  let configuredDeadline ← blocks[1]?
  let currentElapsed ← blocks[12]?
  let duration ← blocks[14]?
  let membership ← blocks[23]?
  let size ← blocks[25]?
  let capacity ← blocks[26]?
  let acceptance ← blocks[37]?
  guard (configuredDeadline.statements == ["_6 = copy ((*_3).2: u64);"] &&
    configuredDeadline.terminator == "_5 = Duration::from_millis(move _6) -> [return: bb2, unwind unreachable];")
  guard (currentElapsed.statements == ["_20 = copy ((_17 as Some).0: char);", "_24 = &_4;"] &&
    currentElapsed.terminator == "_23 = Instant::elapsed(move _24) -> [return: bb14, unwind unreachable];")
  guard (duration.statements == ["_22 = &_23;", "_25 = &_5;"] &&
    duration.terminator == "_21 = <Duration as PartialOrd>::ge(move _22, move _25) -> [return: bb15, unwind unreachable];")
  guard (membership.statements == ["_41 = &_8;", "_42 = &_37;"] &&
    membership.terminator == "_40 = HashSet::<Vec<usize>>::contains::<Vec<usize>>(move _41, copy _42) -> [return: bb24, unwind unreachable];")
  guard (size.statements == ["_45 = &_8;"] &&
    size.terminator == "_44 = HashSet::<Vec<usize>>::len(move _45) -> [return: bb26, unwind unreachable];")
  guard (capacity.statements == ["_46 = copy ((*_3).1: usize);", "_43 = Ge(move _44, move _46);"])
  guard (acceptance.statements.isEmpty &&
    acceptance.terminator == "_66 = Nfa::is_accepting(copy _1, copy _67) -> [return: bb38, unwind unreachable];")
  return ⟨← decodeEmptySwitch blocks 15 21, ← decodeEmptySwitch blocks 24 40,
    ← decodeBoolEdges 43 capacity.terminator, ← decodeEmptySwitch blocks 38 66⟩

def pinnedWorkerEdges : WorkerEdges := ⟨⟨20, 16⟩, ⟨25, 33⟩, ⟨31, 27⟩, ⟨43, 39⟩⟩

theorem decoded_worker_edges : decodeWorkerEdges PublicPin.pin6609.blocks = some pinnedWorkerEdges := by
  decide +kernel

def workerBranchTypes : List String :=
  ["    let mut _6: u64;", "    let mut _21: bool;", "    let _23: std::time::Duration;",
   "        let _5: std::time::Duration;", "    let mut _40: bool;",
   "    let mut _43: bool;", "    let mut _44: usize;", "    let mut _46: usize;",
   "    let mut _66: bool;"]

structure WorkerBranchCertificate (rows : List String) where
  bound : PublicPin.Bound PublicPin.pin6609 rows
  types : workerBranchTypes.all (PublicPin.pin6609.localDecls rows).contains = true
  edges : WorkerEdges
  decoded : decodeWorkerEdges PublicPin.pin6609.blocks = some edges

def certifyWorkerBranches (rows : List String) : Option (WorkerBranchCertificate rows) :=
  if checked : PublicPin.pin6609.check rows = true then
    if types : workerBranchTypes.all (PublicPin.pin6609.localDecls rows).contains = true then
      some ⟨PublicPin.Body.check_iff.mp checked, types, pinnedWorkerEdges, decoded_worker_edges⟩
    else none
  else none

theorem WorkerBranchCertificate.edges_eq {rows} (cert : WorkerBranchCertificate rows) :
    cert.edges = pinnedWorkerEdges :=
  Option.some.inj (cert.decoded.symm.trans decoded_worker_edges)

theorem certified_worker_deadline {rows} (cert : WorkerBranchCertificate rows) (elapsed limit : Nat) :
    cert.edges.deadline.select (decide (limit ≤ elapsed)) =
      if MatchRelC3Timed.pinnedWorker.deadlineTest.test elapsed limit =
         MatchRelC3Timed.pinnedWorker.expiresWhen then 16 else 20 := by
  rw [cert.edges_eq]
  by_cases late : limit ≤ elapsed <;> simp [BoolEdges.select, pinnedWorkerEdges,
    MatchRelC3Timed.pinnedWorker, MatchRelC3Timed.Compare.test, late]

/-- A hash hit bypasses the capacity test. On a miss the length is
compared to Config.1 with Ge, including equality in the refusal branch. -/
theorem certified_worker_capacity {rows} (cert : WorkerBranchCertificate rows)
    (hit : Bool) (length cap : Nat) :
    (if cert.edges.seen.select hit = 33 then 33
      else cert.edges.capacity.select (decide (cap ≤ length))) =
      if hit then 33 else
        if MatchRelC3Timed.pinnedWorker.capacityTest.test length cap =
           MatchRelC3Timed.pinnedWorker.refusesWhen then 27 else 31 := by
  rw [cert.edges_eq]
  cases hit <;> by_cases full : cap ≤ length <;>
    simp [BoolEdges.select, pinnedWorkerEdges, MatchRelC3Timed.pinnedWorker,
      MatchRelC3Timed.Compare.test, full]

theorem certified_worker_acceptance {rows} (cert : WorkerBranchCertificate rows) (accepted : Bool) :
    cert.edges.accepted.select accepted =
      if accepted = MatchRelC3Timed.pinnedWorker.findsWhen then 39 else 43 := by
  rw [cert.edges_eq]
  cases accepted <;> rfl

open MatchReportValidation (Verdict claim)
open MatchRelA4ValidateDecode (verdictTag)

structure ReportEdges where
  determiningCases : List (Nat × Nat)
  determiningFallback : Nat
  validation : BoolEdges
  mismatch : BoolEdges
  deriving DecidableEq, Repr

def decodeReportEdges (blocks : List PublicPin.Block) : Option ReportEdges := do
  let entry ← blocks[0]?
  let skip ← blocks[1]?
  let validate ← blocks[2]?
  let replay ← blocks[6]?
  let verdict ← blocks[7]?
  let compare ← blocks[8]?
  guard (entry.statements == ["_5 = discriminant(((*_1).4: report::Verdict));"])
  let .branch (.move 5) cases fallback ← decodeBranch entry.terminator | none
  guard (skip.statements == ["_4 = const false;"] && skip.terminator == "goto -> bb3;")
  guard (validate.statements == ["_4 = const true;"] && validate.terminator == "goto -> bb3;")
  guard (replay.statements.isEmpty &&
    replay.terminator == "_7 = Nfa::matches(copy _2, copy _3) -> [return: bb7, unwind unreachable];")
  guard (verdict.statements == ["_9 = &((*_1).4: report::Verdict);",
    "_10 = const analysis::validate_match_witness::promoted[0];"] &&
    verdict.terminator == "_8 = <Verdict as PartialEq>::eq(move _9, move _10) -> [return: bb8, unwind unreachable];")
  guard (compare.statements == ["_11 = Ne(copy _7, copy _8);"])
  return ⟨cases, fallback, ← decodeEmptySwitch blocks 3 4, ← decodeBoolEdges 11 compare.terminator⟩

def pinnedReportEdges : ReportEdges := ⟨[(0, 2), (1, 2)], 1, ⟨4, 5⟩, ⟨16, 9⟩⟩

theorem decoded_report_edges : decodeReportEdges PublicPin.pin14671.blocks = some pinnedReportEdges := by
  decide +kernel

def reportBranchTypes : List String :=
  ["    let mut _4: bool;", "    let mut _5: isize;",
   "        let _7: bool;", "            let _8: bool;", "    let mut _11: bool;"]

def promotedYes (body : PublicPin.Body) : Bool :=
  (body.blocks.map (fun block => (block.statements, block.terminator))) == [
    (["_1 = Verdict::Yes;", "_0 = &_1;"], "return;")]

theorem pinned_promoted_yes : promotedYes PublicPin.pin14879 = true := by decide +kernel

structure ReportBranchCertificate (rows : List String) where
  validator : PublicPin.Bound PublicPin.pin14671 rows
  promotion : PublicPin.Bound PublicPin.pin14879 rows
  promoted : promotedYes PublicPin.pin14879 = true
  types : reportBranchTypes.all (PublicPin.pin14671.localDecls rows).contains = true
  edges : ReportEdges
  decoded : decodeReportEdges PublicPin.pin14671.blocks = some edges

def certifyReportBranches (rows : List String) : Option (ReportBranchCertificate rows) :=
  if validator : PublicPin.pin14671.check rows = true then
    if promotion : PublicPin.pin14879.check rows = true then
      if types : reportBranchTypes.all (PublicPin.pin14671.localDecls rows).contains = true then
        some ⟨PublicPin.Body.check_iff.mp validator, PublicPin.Body.check_iff.mp promotion,
          pinned_promoted_yes, types, pinnedReportEdges, decoded_report_edges⟩
      else none
    else none
  else none

theorem ReportBranchCertificate.edges_eq {rows} (cert : ReportBranchCertificate rows) :
    cert.edges = pinnedReportEdges :=
  Option.some.inj (cert.decoded.symm.trans decoded_report_edges)

def ReportEdges.route (edges : ReportEdges) (verdict : Verdict) : Nat :=
  let caseBlock := (edges.determiningCases.lookup (verdictTag verdict)).getD edges.determiningFallback
  edges.validation.select (caseBlock == 2)

theorem certified_report_dispatch {rows} (cert : ReportBranchCertificate rows) (verdict : Verdict) :
    cert.edges.route verdict = if (claim verdict).isSome then 5 else 4 := by
  rw [cert.edges_eq]
  cases verdict <;> rfl

theorem certified_report_compare {rows} (cert : ReportBranchCertificate rows)
    (actual claimed : Bool) :
    cert.edges.mismatch.select (actual != claimed) = if actual = claimed then 16 else 9 := by
  rw [cert.edges_eq]
  cases actual <;> cases claimed <;> rfl

end RegexRel.SourceMatch.Trust
