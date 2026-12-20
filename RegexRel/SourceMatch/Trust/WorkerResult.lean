module

public import RegexRel.SourceMatch.Trust.RouteBranches

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open MatchRelC3Timed (BackendResult Layout Status TextValue)
open MatchRelA4Matches (Operand)

structure ResultFields where
  status : Operand
  witness : Operand
  relation : Operand
  visited : Operand
  generated : Operand
  analysis : Operand
  extraction : Nat
  deriving DecidableEq, Repr

/-- The named fields distinguish two usize counters and two u128 times.
Checking names as well as local operands rejects same-type transpositions. -/
def decodeResultFields (text : String) : Option ResultFields := do
  let inside ← between "_0 = BackendResult { " " };" text
  let [status, witness, relation, visited, generated, analysis, extraction] :=
    splitTokens inside ", " | none
  return ⟨← decodeOperand (← stripPrefix "status: " status),
    ← decodeOperand (← stripPrefix "witness: " witness),
    ← decodeOperand (← stripPrefix "relation: " relation),
    ← decodeOperand (← stripPrefix "visited_states: " visited),
    ← decodeOperand (← stripPrefix "generated_transitions: " generated),
    ← decodeOperand (← stripPrefix "analysis_ms: " analysis),
    ← natural (← between "witness_extraction_ms: const " "_u128" extraction)⟩

def decodeStatus (destination : Nat) (text : String) : Option Status := do
  let (left, right) ← splitPair " = " text
  guard ((← localIndex left) == destination)
  match ← between "BackendStatus::" ";" right with
  | "Timeout" => some .timeout
  | "StateLimit" => some .stateLimit
  | "Found" => some .found
  | "Exhausted" => some .exhausted
  | _ => none

structure ResultWiring where
  build : Nat
  statusBlock : Nat
  locals : ResultFields
  witness : TextValue
  relation : TextValue

def decodeResultLayout (blocks : List PublicPin.Block) (wiring : ResultWiring) : Option Layout := do
  let construction ← blocks[wiring.build]?
  let fields ← decodeResultFields (← construction.statements.getLast?)
  guard (fields == wiring.locals)
  let .move statusLocal := fields.status | none
  let statusBlock ← blocks[wiring.statusBlock]?
  let status ← decodeStatus statusLocal (← statusBlock.statements.head?)
  return ⟨status, wiring.witness, wiring.relation, .visited, .generated, fields.extraction⟩

def timeoutWiring : ResultWiring :=
  ⟨19, 16, ⟨.move 26, .move 27, .move 28, .move 29, .move 31, .move 32, 0⟩, .absent, .absent⟩

def limitWiring : ResultWiring :=
  ⟨30, 27, ⟨.move 47, .move 48, .move 49, .move 50, .move 52, .move 53, 0⟩, .absent, .absent⟩

def foundWiring : ResultWiring :=
  ⟨42, 39, ⟨.move 69, .move 70, .move 72, .move 75, .move 77, .copy 62, 0⟩, .original, .relation⟩

def exhaustedWiring : ResultWiring :=
  ⟨44, 43, ⟨.move 78, .move 79, .move 80, .move 81, .move 83, .copy 62, 0⟩, .absent, .absent⟩

/-- Check the producers of the text, counters and elapsed values before
using the textual record assignments. Named library operations enter here
as their established service contracts. -/
def checkResultProducers (blocks : List PublicPin.Block) : Bool :=
  let operationsAt := fun (pc : Nat) =>
    blocks[pc]?.map fun b => b.statements ++ [b.terminator]
  operationsAt 16 == some ["_26 = BackendStatus::Timeout;",
    "_27 = std::option::Option::<std::string::String>::None;",
    "_28 = std::option::Option::<std::string::String>::None;", "_30 = &_8;",
    "_29 = HashSet::<Vec<usize>>::len(move _30) -> [return: bb17, unwind unreachable];"] &&
  operationsAt 17 == some ["_31 = copy _13;", "_35 = &_4;",
    "_34 = Instant::elapsed(move _35) -> [return: bb18, unwind unreachable];"] &&
  operationsAt 18 == some ["_33 = &_34;",
    "_32 = Duration::as_millis(move _33) -> [return: bb19, unwind unreachable];"] &&
  operationsAt 27 == some ["_47 = BackendStatus::StateLimit;",
    "_48 = std::option::Option::<std::string::String>::None;",
    "_49 = std::option::Option::<std::string::String>::None;", "_51 = &_8;",
    "_50 = HashSet::<Vec<usize>>::len(move _51) -> [return: bb28, unwind unreachable];"] &&
  operationsAt 28 == some ["_52 = copy _13;", "_56 = &_4;",
    "_55 = Instant::elapsed(move _56) -> [return: bb29, unwind unreachable];"] &&
  operationsAt 29 == some ["_54 = &_55;",
    "_53 = Duration::as_millis(move _54) -> [return: bb30, unwind unreachable];"] &&
  operationsAt 35 == some ["_63 = &_64;",
    "_62 = Duration::as_millis(move _63) -> [return: bb36, unwind unreachable];"] &&
  operationsAt 39 == some ["_69 = BackendStatus::Found;",
    "_71 = <str as ToOwned>::to_owned(copy _2) -> [return: bb40, unwind unreachable];"] &&
  operationsAt 40 == some ["_70 = std::option::Option::<std::string::String>::Some(move _71);",
    "_74 = const report::relation::IN_LANGUAGE;",
    "_73 = <str as ToOwned>::to_owned(move _74) -> [return: bb41, unwind unreachable];"] &&
  operationsAt 41 == some ["_72 = std::option::Option::<std::string::String>::Some(move _73);",
    "_76 = &_8;", "_75 = HashSet::<Vec<usize>>::len(move _76) -> [return: bb42, unwind unreachable];"] &&
  ((blocks[42]?.bind fun block => block.statements.head?) == some "_77 = copy _13;") &&
  operationsAt 43 == some ["_78 = BackendStatus::Exhausted;",
    "_79 = std::option::Option::<std::string::String>::None;",
    "_80 = std::option::Option::<std::string::String>::None;", "_82 = &_8;",
    "_81 = HashSet::<Vec<usize>>::len(move _82) -> [return: bb44, unwind unreachable];"] &&
  ((blocks[44]?.bind fun block => block.statements.head?) == some "_83 = copy _13;")

structure WorkerResults where
  timeout : Layout
  stateLimit : Layout
  found : Layout
  exhausted : Layout
  deriving DecidableEq, Repr

def decodeWorkerResults (blocks : List PublicPin.Block) : Option WorkerResults := do
  guard (checkResultProducers blocks)
  return ⟨← decodeResultLayout blocks timeoutWiring, ← decodeResultLayout blocks limitWiring,
    ← decodeResultLayout blocks foundWiring, ← decodeResultLayout blocks exhaustedWiring⟩

def pinnedWorkerResults : WorkerResults :=
  let program := MatchRelC3Timed.pinnedWorker
  ⟨program.timeout, program.limit, program.found, program.exhausted⟩

theorem decoded_worker_results :
    decodeWorkerResults PublicPin.pin6609.blocks = some pinnedWorkerResults := by
  decide +kernel

structure WorkerResultCertificate (rows : List String) where
  bound : PublicPin.Bound PublicPin.pin6609 rows
  results : WorkerResults
  decoded : decodeWorkerResults PublicPin.pin6609.blocks = some results

def certifyWorkerResults (rows : List String) : Option (WorkerResultCertificate rows) :=
  if checked : PublicPin.pin6609.check rows = true then
    some ⟨PublicPin.Body.check_iff.mp checked, pinnedWorkerResults, decoded_worker_results⟩
  else none

def WorkerResults.layout (results : WorkerResults) : Status → Layout
  | .timeout => results.timeout
  | .stateLimit => results.stateLimit
  | .found => results.found
  | .exhausted => results.exhausted

theorem certified_worker_report {rows} (cert : WorkerResultCertificate rows)
    (outcome : Status) (subject : String) (visited generated elapsed : Nat) :
    (cert.results.layout outcome).pack "in_language" subject visited generated elapsed =
      match outcome with
      | .timeout => ⟨.timeout, none, none, visited, generated, MatchSource.millis elapsed, 0⟩
      | .stateLimit => ⟨.stateLimit, none, none, visited, generated, MatchSource.millis elapsed, 0⟩
      | .found => ⟨.found, some subject, some "in_language", visited, generated, MatchSource.millis elapsed, 0⟩
      | .exhausted => ⟨.exhausted, none, none, visited, generated, MatchSource.millis elapsed, 0⟩ := by
  have fixed := Option.some.inj (cert.decoded.symm.trans decoded_worker_results)
  rw [fixed]
  cases outcome <;> rfl

end RegexRel.SourceMatch.Trust
