module

public import RegexRel.SourceMatch.Trust.NestMir10

/-! Decode the three callers' normal-return CFGs. The decoded operands preserve
place numbers, projections, access modes, enum tags and branch destinations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.BudgetCode11

open PublicPin (Body Block)
open NestMir10 (strip)

def number (text : String) : Option Nat := do
  let n ← text.toNat?
  guard (toString n == text)
  return n

def gotoTarget (term : String) : Option Nat :=
  (strip term "goto -> bb" ";").bind number

inductive Query where
  | empty | overlap | includes | equivalent | fullMatch
  deriving DecidableEq, Repr

def Query.tag : Query → Nat
  | .empty => 0
  | .overlap => 1
  | .includes => 2
  | .equivalent => 3
  | .fullMatch => 4

inductive Route where
  | empty | binary | fullMatch
  deriving DecidableEq, Repr

def Route.start : Route → Nat
  | .empty => 74374
  | .binary => 73830
  | .fullMatch => 75947

def Route.signature : Route → String
  | .empty =>
    "fn analyze_empty_with_backend(_1: &str, _2: &Config, _3: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"
  | .binary =>
    "fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"
  | .fullMatch =>
    "fn analyze_match_with_backend(_1: &str, _2: &str, _3: &Config, _4: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"

inductive Access where
  | copy | move
  deriving DecidableEq, Repr

structure Operand where
  access : Access
  reg : Nat
  deriving DecidableEq, Repr

inductive Variant where
  | ok | err | some | broken
  deriving DecidableEq, Repr

inductive Rhs where
  | operand (value : Operand)
  | borrow (mutable : Bool) (reg : Nat)
  | payload (mode : Option Access) (variant : Variant) (reg : Nat)
  | discriminant (reg : Nat)
  | cap (reg : Nat)
  | kind (reg : Nat)
  | promoted (route : Route) (index : Nat)
  | query (query : Query)
  | text (text : String)
  | bool (value : Bool)
  | timeout | noneSize
  | someSize (value : Operand)
  | sizes (left : Option Operand) (right : Operand)
  | durations (parse : Operand) (build : Option Operand)
  | result (ok : Bool) (value : Operand)
  | internal (value : Operand)
  | formatTuple (value : Operand)
  | formatRef (reg : Nat)
  | formatArray (value : Operand)
  | formatText (text : String)
  deriving DecidableEq, Repr

inductive Service where
  | now | elapsed | parse | equalKind | intoError | unsupported | required | build
  | remaining | refusal
  | backend (route : Route)
  | report (route : Route)
  | validate (route : Route)
  | tryBranch | residual
  | debug | arguments | format | mustUse
  deriving DecidableEq, Repr

inductive Term where
  | call (out : Nat) (function : Service) (args : List Operand) (next : Nat)
  | branch (value : Operand) (arms : List (Nat × Nat)) (other : Nat)
  | jump (next : Nat)
  | drop (reg next : Nat)
  | ret | unreachable
  deriving DecidableEq, Repr

structure Instr where
  assignments : List (Nat × Rhs)
  term : Term
  deriving DecidableEq, Repr

abbrev Code := List Instr

def reg (s : String) : Option Nat := do
  let ["", n] := s.splitOn "_" | none
  number n

def operand (s : String) : Option Operand := do
  let [mode, r] := s.splitOn " " | none
  let access ← match mode with
    | "copy" => some Access.copy
    | "move" => some Access.move
    | _ => none
  return ⟨access, ← reg r⟩

def borrow (s : String) : Option Rhs :=
  (do
    let ["", r] := s.splitOn "&mut " | none
    return .borrow true (← reg r)) <|>
  (do
    let ["", r] := s.splitOn "&" | none
    return .borrow false (← reg r))

def parts (s lead suffix : String) : Option (List String) := do
  let args ← strip s lead suffix
  return if args.isEmpty then [] else args.splitOn ", "

def variantForm (s : String) (mode : Option Access) (v : Variant)
    (name ty : String) : Option Rhs := do
  let lead := match mode with
    | none => "&(("
    | some .move => "move (("
    | some .copy => "copy (("
  let r ← strip s lead (" as " ++ name ++ ").0: " ++ ty ++ ")")
  return .payload mode v (← reg r)

def readPayload (s : String) : Option Rhs :=
  variantForm s (some .move) .ok "Ok" "ast::Expr" <|>
  variantForm s (some .copy) .ok "Ok" "usize" <|>
  variantForm s (some .move) .err "Err" "parser::FrontendError" <|>
  variantForm s none .err "Err" "parser::FrontendError" <|>
  variantForm s (some .copy) .err "Err" "nfa::NfaBuildError" <|>
  variantForm s (some .move) .some "Some" "config::Config" <|>
  variantForm s (some .move) .broken "Break" "std::result::Result<!, analysis::AnalyzeError>"

def readTuple (s : String) : Option Rhs := do
  let [l, r] ← parts s "(" ")" | none
  if l == "const 0_usize" then
    return .sizes none (← operand r)
  if r == "const std::time::Duration::ZERO" then
    return .durations (← operand l) none
  let a ← operand l
  let b ← operand r
  if b.access = .move then return .sizes (some a) b else return .durations a (some b)

def readPromoted (s : String) : Option Rhs := do
  let ["const analysis", name, suffix] := s.splitOn "::" | none
  let route ← match name with
    | "analyze_empty_with_backend" => some Route.empty
    | "analyze_binary_with_backend" => some Route.binary
    | "analyze_match_with_backend" => some Route.fullMatch
    | _ => none
  return .promoted route (← number (← strip suffix "promoted[" "]"))

def useIn (s before after : String) (mk : Operand → Rhs) : Option Rhs :=
  (strip s before after >>= operand).map mk

def localIn (s before after : String) (mk : Nat → Rhs) : Option Rhs :=
  (strip s before after >>= reg).map mk

def readRhs (s : String) : Option Rhs :=
  match s with
  | "Query::Empty" => some (.query .empty)
  | "Query::Match" => some (.query .fullMatch)
  | "const true" => some (.bool true)
  | "const false" => some (.bool false)
  | "NfaBuildError::Timeout" => some .timeout
  | "std::option::Option::<usize>::None" => some .noneSize
  | _ =>
    (operand s).map .operand <|> borrow s <|> readPayload s <|> readTuple s <|>
    readPromoted s <|>
    localIn s "discriminant(" ")" .discriminant <|>
    localIn s "copy ((*" ").1: usize)" .cap <|>
    localIn s "&((*" ").0: parser::FrontendErrorKind)" .kind <|>
    (strip s "const \"" "\"").map .text <|>
    useIn s "std::option::Option::<usize>::Some(" ")" .someSize <|>
    useIn s "Result::<report::Report, AnalyzeError>::Ok(" ")" (.result true) <|>
    useIn s "Result::<report::Report, AnalyzeError>::Err(" ")" (.result false) <|>
    useIn s "AnalyzeError::Internal(" ")" .internal <|>
    useIn s "(" ",)" .formatTuple <|>
    localIn s "no_retag copy (" ".0: &analysis::Query)" .formatRef <|>
    useIn s "[" "]" .formatArray <|>
    (strip s "const b\"" "\"").map .formatText

def assign (s : String) : Option (Nat × Rhs) := do
  let [out, rhs] := s.splitOn " = " | none
  guard (rhs.endsWith ";")
  return (← reg out, ← readRhs (rhs.dropEnd 1).toString)

def services : List (String × Service) :=
  [("Instant::now", .now), ("Instant::elapsed", .elapsed), ("parse", .parse),
   ("<FrontendErrorKind as PartialEq>::eq", .equalKind),
   ("<FrontendError as Into<AnalyzeError>>::into", .intoError),
   ("unsupported_report", .unsupported), ("required_states", .required),
   ("Nfa::from_expr", .build), ("remaining_budget", .remaining),
   ("build_refusal_report", .refusal),
   ("<dyn RelationBackend as RelationBackend>::match_input", .backend .fullMatch),
   ("<dyn RelationBackend as RelationBackend>::analyze_empty_expr", .backend .empty),
   ("<dyn RelationBackend as RelationBackend>::analyze_binary_expr", .backend .binary),
   ("report_from_match_outcome", .report .fullMatch),
   ("report_from_empty_outcome", .report .empty),
   ("report_from_binary_outcome", .report .binary),
   ("validate_match_witness", .validate .fullMatch),
   ("validate_empty_witness", .validate .empty),
   ("validate_binary_witness", .validate .binary),
   ("<Result<(), AnalyzeError> as Try>::branch", .tryBranch),
   ("<Result<report::Report, AnalyzeError> as FromResidual<Result<!, AnalyzeError>>>::from_residual", .residual),
   ("core::fmt::rt::Argument::<'_>::new_debug::<Query>", .debug),
   ("Arguments::<'_>::new::<123, 1>", .arguments),
   ("format", .format),
   ("must_use::<std::string::String>", .mustUse)]

def continuation (s : String) : Option Nat :=
  (strip s "[return: bb" ", unwind unreachable];").bind number

def readCall (s : String) : Option Term := do
  let [call, dest] := s.splitOn " -> " | none
  let [lhs, r] := call.splitOn " = " | none
  let out ← reg lhs
  let next ← continuation dest
  services.findSome? fun (n, op) => do
    let args ← parts r (n ++ "(") ")"
    return .call out op (← args.mapM operand) next

def readArm (s : String) : Option (Nat × Nat) := do
  let [tag, dest] := s.splitOn ": bb" | none
  return (← number tag, ← number dest)

def readSwitch (s : String) : Option Term := do
  let [scrutinee, arms] := s.splitOn " -> [" | none
  let reg ← operand (← strip scrutinee "switchInt(" ")")
  let [armsStr, ""] := arms.splitOn "];" | none
  let fields := armsStr.splitOn ", "
  let other ← fields.getLast?
  let ["", bb] := other.splitOn "otherwise: bb" | none
  return .branch reg (← fields.dropLast.mapM readArm) (← number bb)

def readDrop (s : String) : Option Term := do
  let [left, dest] := s.splitOn " -> " | none
  return .drop (← reg (← strip left "drop(" ")")) (← continuation dest)

def readTerm (s : String) : Option Term :=
  match s with
  | "return;" => some .ret
  | "unreachable;" => some .unreachable
  | _ => readCall s <|> readSwitch s <|> readDrop s <|> (gotoTarget s).map .jump

def decode (b : Block) : Option Instr := do
  return ⟨← b.statements.mapM assign, ← readTerm b.terminator⟩

def read (r : Route) (b : Body) : Option Code := do
  guard (b.signature == r.signature)
  b.blocks.mapM decode

end RegexRel.SourceMatch.Trust.BudgetCode11
