module

public import RegexRel.SourceMatch.Trust.Refinement

@[expose] public section
namespace RegexRel.SourceMatch.Trust

structure TimingStage where
  input : Nat
  inputLocal : Nat
  accLocal : Nat
  resultLocal : Nat
  next : Nat
  deriving DecidableEq, Repr

def decodeTimingRead (text : String) : Option (Nat × Nat) := do
  let (lhs, rhs) ← splitPair " = " text
  return (← localIndex lhs, ← natural (← between "copy ((*_1)." ": u128);" rhs))

def decodeTimingLow (text : String) : Option (Nat × Nat) := do
  let (lhs, rhs) ← splitPair " = " text
  return (← localIndex lhs, ← localIndex (← between "move (" ".0: u128);" rhs))

def decodeTimingAdd (text : String) : Option (Nat × Nat × Nat) := do
  let (lhs, rhs) ← splitPair " = " text
  let (x, y) ← splitPair ", " (← between "AddWithOverflow(" ");" rhs)
  return (← localIndex lhs,
    ← localIndex (← stripPrefix "copy " x), ← localIndex (← stripPrefix "copy " y))

def decodeTimingAssert (text : String) : Option (Nat × Nat × Nat × Nat) := do
  let body ← stripPrefix "assert(!move (" text
  let (out, arguments) ← splitPair
    ".1: bool), \"attempt to compute `{} + {}`, which would overflow\", " body
  let (operands, target) ← splitPair ") -> [success: " arguments
  let (left, right) ← splitPair ", " operands
  return (← localIndex out,
    ← localIndex (← stripPrefix "move " left), ← localIndex (← stripPrefix "move " right),
    ← label (← stripSuffix ", unwind unreachable];" target))

def decodeTimingStage (seed : Bool) (previous : Nat) (block : PublicPin.Block) :
    Option (Nat × TimingStage) := do
  let [store, read, add] := block.statements | none
  let (acc, origin) ← if seed then decodeTimingRead store else decodeTimingLow store
  if !seed then guard (origin == previous)
  let (inputLocal, input) ← decodeTimingRead read
  let (result, x, y) ← decodeTimingAdd add
  let (assertResult, assertX, assertY, next) ← decodeTimingAssert block.terminator
  guard (acc == x && inputLocal == y && assertResult == result && assertX == x && assertY == y)
  return (origin, ⟨input, inputLocal, acc, result, next⟩)

def decodeTimingWrite (block : PublicPin.Block) : Option (Nat × Nat) := do
  let [assign] := block.statements | none
  guard (block.terminator == "return;")
  let (lhs, rhs) ← splitPair " = " assign
  return (← natural (← between "((*_1)." ": u128)" lhs),
    ← localIndex (← between "move (" ".0: u128);" rhs))

structure TimingProgram where
  first : Nat
  rest : List Nat
  destination : Nat
  deriving DecidableEq, Repr

/-- Follow five checked additions from the initial field, verifying each
fallthrough label and the local producer of the continuing low limb. -/
def decodeTimings (blocks : List PublicPin.Block) : Option TimingProgram := do
  let [entry, second, third, fourth, fifth, commit] := blocks | none
  let (first, a) ← decodeTimingStage true 0 entry
  let (_, b) ← decodeTimingStage false a.resultLocal second
  let (_, c) ← decodeTimingStage false b.resultLocal third
  let (_, d) ← decodeTimingStage false c.resultLocal fourth
  let (_, e) ← decodeTimingStage false d.resultLocal fifth
  guard ([a.next, b.next, c.next, d.next, e.next] == [1, 2, 3, 4, 5])
  let (destination, source) ← decodeTimingWrite commit
  guard (source == e.resultLocal)
  return ⟨first, [a.input, b.input, c.input, d.input, e.input], destination⟩

def pinnedTimingProgram : TimingProgram := ⟨0, [1, 2, 3, 4, 5], 6⟩

theorem decoded_timings : decodeTimings PublicPin.pin65743.blocks = some pinnedTimingProgram := by
  decide +kernel

def checkedAccumulate (width : Nat) : Nat → List Nat → Option Nat
  | acc, [] => if acc < width then some acc else none
  | acc, value :: values =>
    let sum := acc + value
    if sum < width then checkedAccumulate width sum values else none

theorem checked_accumulate_exact (width acc : Nat) (values : List Nat) :
    checkedAccumulate width acc values =
      if acc + values.sum < width then some (acc + values.sum) else none := by
  induction values generalizing acc with
  | nil => simp [checkedAccumulate]
  | cons value values ih =>
    rw [checkedAccumulate, List.sum_cons]
    by_cases safe : acc + value < width
    · rw [ite_eq_left safe, ih, Nat.add_assoc]
    · rw [ite_eq_right safe, ite_eq_right]
      omega

def TimingProgram.refresh (program : TimingProgram) (fields : Nat → Nat) : Option (Nat → Nat) :=
  (checkedAccumulate (2^128) (fields program.first) (program.rest.map fields)).map fun total field =>
    if field = program.destination then total else fields field

def timingDeclarations : List String :=
  ["    let mut _0: ();", "    let mut _2: u128;",
   "    let mut _3: u128;", "    let mut _4: u128;", "    let mut _5: u128;",
   "    let mut _6: u128;", "    let mut _7: u128;", "    let mut _8: (u128, bool);",
   "    let mut _9: u128;", "    let mut _10: (u128, bool);", "    let mut _11: u128;",
   "    let mut _12: (u128, bool);", "    let mut _13: u128;", "    let mut _14: (u128, bool);",
   "    let mut _15: u128;", "    let mut _16: (u128, bool);"]

structure TimingCertificate (rows : List String) where
  body : PublicPin.Bound PublicPin.pin65743 rows
  types : timingDeclarations.all (PublicPin.pin65743.localDecls rows).contains = true
  program : TimingProgram
  decoded : decodeTimings PublicPin.pin65743.blocks = some program

def certifyTimings (rows : List String) : Option (TimingCertificate rows) :=
  if checked : PublicPin.pin65743.check rows = true then
    if types : timingDeclarations.all (PublicPin.pin65743.localDecls rows).contains = true then
      some ⟨PublicPin.Body.check_iff.mp checked, types, pinnedTimingProgram, decoded_timings⟩
    else none
  else none

theorem certified_refresh_total {rows} (cert : TimingCertificate rows) (fields : Nat → Nat) :
    cert.program.refresh fields =
      let total := fields 0 + fields 1 + fields 2 + fields 3 + fields 4 + fields 5
      if total < 2^128 then some (fun field => if field = 6 then total else fields field)
      else none := by
  have fixed := Option.some.inj (cert.decoded.symm.trans decoded_timings)
  rw [fixed, TimingProgram.refresh, checked_accumulate_exact]
  simp only [pinnedTimingProgram, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_assoc]
  split <;> rfl

theorem certified_refresh_preserves_other_fields {rows} (cert : TimingCertificate rows)
    (fields updated : Nat → Nat) (returned : cert.program.refresh fields = some updated)
    {field : Nat} (other : field ≠ 6) : updated field = fields field := by
  rw [certified_refresh_total] at returned
  dsimp only at returned
  split at returned
  · obtain rfl := Option.some.inj returned
    exact ite_eq_right other
  · contradiction

def timingValues (phases : MatchJSON.Phases) (rendering previous : Nat) : Nat → Nat
  | 0 => phases.parse
  | 1 => phases.build
  | 2 => phases.backend
  | 3 => phases.extract
  | 4 => phases.validate
  | 5 => rendering
  | _ => previous

def refreshFromTimings {rows} (cert : TimingCertificate rows)
    (phases : MatchJSON.Phases) (rendering previous : Nat) : Option Nat :=
  (cert.program.refresh (timingValues phases rendering previous)).map (· 6)

theorem certified_refresh_service {rows} (cert : TimingCertificate rows)
    (phases : MatchJSON.Phases) (rendering previous : Nat) :
    refreshFromTimings cert phases rendering previous =
      MatchRelA4ReportLeaves.refreshTotal phases rendering previous := by
  rw [refreshFromTimings, certified_refresh_total, MatchRelA4ReportLeaves.refresh_total_exact]
  change (if MatchJSON.sum phases rendering < 2^128 then
      some (fun field => if field = 6 then MatchJSON.sum phases rendering
        else timingValues phases rendering previous field) else none).map (· 6) = _
  split <;> rfl

def reportServicesFromTimings {rows} (cert : TimingCertificate rows)
    (debug : String → String) (elapsed : Nat) : MatchRelA4ValidateDecode.Services :=
  { MatchRelA4ValidateRefine.recordServices debug elapsed with
    refreshTotal := refreshFromTimings cert }

theorem certified_report_services {rows} (cert : TimingCertificate rows)
    (debug : String → String) (elapsed : Nat) :
    reportServicesFromTimings cert debug elapsed =
      MatchRelA4ValidateRefine.recordServices debug elapsed := by
  have service : refreshFromTimings cert = MatchRelA4ReportLeaves.refreshTotal := by
    funext phases rendering previous
    exact certified_refresh_service cert phases rendering previous
  simp only [reportServicesFromTimings, service, MatchRelA4ValidateRefine.recordServices]

theorem certified_report_with_refresh {rows} (validator : MatchesCertificate rows)
    (timings : TimingCertificate rows) (m : MatchRelA4Matches.Methods) (slots : Nat)
    (timing : MatchJSON.Measured) (record : MatchReport.Record) (graph : RustNfaArena.Nfa)
    (subject : String) :
    ((MatchRelA4ValidateCaptured.captured.run (replayFromMatches validator m slots)
      (reportServicesFromTimings timings MatchRelG3Diagnostic.debugString timing.validationMs)
      (MatchRelA4ValidateRefine.ofRecord record) graph subject).map
        (fun (r, out) => (MatchRelA4ValidateRefine.toRecord r, out))) =
      Report.validate m timing graph slots subject record := by
  simp only [certified_report_services, certified_report_replay, Report.validate,
    MatchRelA4ValidateRefine.checkRecordWithDebug]

end RegexRel.SourceMatch.Trust
