module

public import RegexRel.SourceMatch.Trust.BudgetPrograms11
public import RegexRel.SourceMatch.Trust.BudgetMir10
public import RegexRel.SourceMatch.Refusal

/-! Execute the normal caller instructions, including the first blocking
parse or size failure and the validation result after a backend call.
The caller receives only the input arguments and ordered clock reads.
The compiler and validator are invoked with the actual decoded operands. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.BudgetRun11

open BudgetCode11
open RustAstAdapter (Expr)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError ErrorKind)
open RustParserRecursive (Parsed)

def millis (ns : Nat) : Nat := ns / 1000000

structure Ticks where
  parseStart : Nat
  parseRead : Nat
  buildStart : Nat
  buildRead : Nat

def Ticks.reads (t : Ticks) : List Nat :=
  [t.parseStart, t.parseRead, t.buildStart, t.buildRead]

def Ticks.parsing (t : Ticks) : Nat := t.parseRead - t.parseStart
def Ticks.building (t : Ticks) : Nat := t.buildRead - t.buildStart

structure BackendCall (G : Type) where
  route : Route
  query : Query
  receiver : Nat
  exprs : List Expr
  graphs : List G
  input : Option String
  worker : NativeConfig

structure Metadata where
  query : Query
  config : NativeConfig
  parsing : Nat
  building : Nat
  receiver : Nat

/-- The observable arguments at the three report boundaries. The backend
outcome is named by its originating call, preserving its provenance when
the report writer consumes it. -/
inductive Report (G : Type) where
  | unsupported (metadata : Metadata) (side : String) (error : FrontendError)
  | refusal (metadata : Metadata) (reason : Guarded.Refusal)
  | backend (metadata : Metadata) (graphs : List G) (input : Option String) (outcome : BackendCall G)

inductive Failure where
  | parse (error : FrontendError)
  | validation (error : String)
  | internal (message : String)

structure Validation (G : Type) where
  route : Route
  query : Query
  report : Report G
  graphs : List G
  input : Option String

structure Services (G : Type) where
  compile : Expr → G
  validate : Validation G → Except String (Report G)

inductive Event (G : Type) where
  | now (ticks : Nat)
  | elapsed (start read : Nat)
  | built (expr : Expr)
  | remaining (config : NativeConfig) (nanoseconds : Nat)
  | backend (call : BackendCall G)
  | validate (call : Validation G)

structure Result (G : Type) where
  events : List (Event G)
  result : Except Failure (Report G)

inductive Args where
  | empty (pattern : String)
  | binary (query : Query) (left right : String)
  | fullMatch (pattern input : String)

def Args.route : Args → Route
  | .empty _ => .empty
  | .binary .. => .binary
  | .fullMatch .. => .fullMatch

inductive Value (G : Type) where
  | num (n : Nat)
  | text (s : String)
  | query (q : Query)
  | stamp (ticks : Nat)
  | duration (ns : Nat)
  | config (cfg : NativeConfig)
  | receiver (id : Nat)
  | expr (e : Expr)
  | graph (g : G)
  | frontend (e : FrontendError)
  | kind (k : ErrorKind)
  | reason (r : Guarded.Reason)
  | rightSize (s : Option Nat)
  | sizes (s : Guarded.Sizes)
  | durations (parse build : Nat)
  | tagged (tag : Nat) (payload : Option (Value G))
  | outcome (call : BackendCall G)
  | report (r : Report G)
  | failure (f : Failure)
  | mutable (reg : Nat)

structure State (G : Type) where
  regs : Nat → Option (Value G) := fun _ => none
  reads : List Nat
  reversed : List (Event G) := []

def State.set (s : State G) (reg : Nat) (v : Value G) : State G :=
  {s with regs := fun i => if i == reg then some v else s.regs i}

def State.clear (s : State G) (reg : Nat) : State G :=
  {s with regs := fun i => if i == reg then none else s.regs i}

/-- Copy and move have the same value at the operand read. The admitted code
uses each moved owned value at its move site, and drops follow normal returns.
The mutable report borrow retains its place for the validation write. -/
def State.get (s : State G) (o : Operand) := s.regs o.reg

def Variant.tag : Variant → Nat
  | .ok => 0
  | .err | .some | .broken => 1

def readSize (s : State G) (x : Option Operand) : Option Nat :=
  match x with
  | none => some 0
  | some o => do
    let .num n ← s.get o | none
    return n

def readDuration (s : State G) (x : Option Operand) : Option Nat :=
  match x with
  | none => some 0
  | some o => do
    let .duration ns ← s.get o | none
    return ns

def promoted : Route → Nat → Option ErrorKind
  | .binary, 0 | .binary, 1 | .empty, 0 | .fullMatch, 0 => some .unsupported
  | _, _ => none

def eval (s : State G) : Rhs → Option (Value G)
  | .operand v | .formatTuple v | .formatArray v => s.get v
  | .borrow false r | .formatRef r => s.regs r
  | .borrow true r => some (.mutable r)
  | .payload _ v r => do
    let .tagged tag val ← s.regs r | none
    if tag == Variant.tag v then val else none
  | .discriminant r => do
    match ← s.regs r with
    | .tagged tag _ => return .num tag
    | .query q => return .num q.tag
    | _ => none
  | .cap r => do
    let .config cfg ← s.regs r | none
    return .num cfg.cap.toNat
  | .kind r => do
    let .frontend error ← s.regs r | none
    return .kind error.kind
  | .promoted r n => (promoted r n).map .kind
  | .query q => some (.query q)
  | .text t | .formatText t => some (.text t)
  | .bool b => some (.num (if b then 1 else 0))
  | .timeout => some (.reason .timeout)
  | .noneSize => some (.rightSize none)
  | .someSize x => do
    let .num n ← s.get x | none
    return .rightSize (some n)
  | .sizes l r => do
    let .rightSize right ← s.get r | none
    return .sizes ⟨← readSize s l, right⟩
  | .durations a b => do
    return .durations (← readDuration s (some a)) (← readDuration s b)
  | .result ok v => do
    return .tagged (if ok then 0 else 1) (some (← s.get v))
  | .internal v => do
    let .text msg ← s.get v | none
    return .failure (.internal msg)

def applyAssignments : List (Nat × Rhs) → State G → Option (State G)
  | [], s => some s
  | (reg, rhs)::rest, s => do
    let value ← eval s rhs
    applyAssignments rest (s.set reg value)

def readSide : String → Option Guarded.Label
  | "regex" => some .regex
  | "left" => some .left
  | "right" => some .right
  | _ => none

def searchArgs : Route → List (Value G) → Option (BackendCall G)
  | .empty, [.receiver b, .expr e, .graph n, .config w] =>
    some ⟨.empty, .empty, b, [e], [n], none, w⟩
  | .binary, [.receiver b, .query q, .expr l, .expr r, .graph nl, .graph nr, .config w] =>
    some ⟨.binary, q, b, [l,r], [nl,nr], none, w⟩
  | .fullMatch, [.receiver b, .expr e, .graph n, .text input, .config w] =>
    some ⟨.fullMatch, .fullMatch, b, [e], [n], some input, w⟩
  | _, _ => none

def resultArgs : Route → List (Value G) → Option (Report G)
  | .empty, [.graph n, .outcome o, .config cfg, .duration p, .duration b, .receiver id] =>
    some (.backend ⟨.empty,cfg,p,b,id⟩ [n] none o)
  | .binary, [.query q, .graph nl, .graph nr, .outcome o, .config cfg, .duration p, .duration b,
      .receiver id] =>
    some (.backend ⟨q,cfg,p,b,id⟩ [nl,nr] none o)
  | .fullMatch, [.graph n, .text input, .outcome o, .config cfg, .duration p, .duration b,
      .receiver id] =>
    some (.backend ⟨.fullMatch,cfg,p,b,id⟩ [n] (some input) o)
  | _, _ => none

def validateArgs : Route → List (Value G) →
    Option (Nat × Query × List G × Option String)
  | .empty, [.mutable reg, .graph n] => some (reg,.empty,[n],none)
  | .binary, [.mutable reg, .query q, .graph l, .graph r] => some (reg,q,[l,r],none)
  | .fullMatch, [.mutable reg, .graph n, .text input] => some (reg,.fullMatch,[n],some input)
  | _, _ => none

def State.note (s : State G) (event : Event G) : State G :=
  {s with reversed := event :: s.reversed}

def State.next (s : State G) : Option (Nat × State G) :=
  match s.reads with
  | t::rest => some (t, {s with reads := rest})
  | [] => none

def invalidQueryMessage (q : Query) : String :=
  let name := match q with
    | .empty => "Empty"
    | .overlap => "Overlap"
    | .includes => "Includes"
    | .equivalent => "Equivalent"
    | .fullMatch => "Match"
  "binary analysis called with a non-binary query (" ++ name ++
    "); use analyze_empty_with_backend or analyze_match_with_backend instead"

def invoke (svc : Services G) (s : State G) :
    BudgetCode11.Service → List (Value G) → Option (Value G × State G)
  | .now, [] => do
    let (ticks, next) ← s.next
    return (.stamp ticks, next.note (.now ticks))
  | .elapsed, [.stamp start] => do
    let (ticks, next) ← s.next
    return (.duration (ticks - start), next.note (.elapsed start ticks))
  | .equalKind, [.kind a, .kind b] => some (.num (if a = b then 1 else 0), s)
  | .intoError, [.frontend error] => some (.failure (.parse error), s)
  | .unsupported, [.query q, .text side, .frontend error, .config cfg, .duration p, .receiver b] =>
    some (.report (.unsupported ⟨q,cfg,p,0,b⟩ side error), s)
  | .build, [.expr expr] => some (.graph (svc.compile expr), s.note (.built expr))
  | .refusal, [.query q, .text side, .reason reason, .sizes sizes, .config cfg, .durations p b,
      .receiver id] => do
    let label ← readSide side
    return (.report (.refusal ⟨q,cfg,p,b,id⟩ ⟨label,reason,sizes⟩), s)
  | .backend route, args => do
    let call ← searchArgs route args
    return (.outcome call, s.note (.backend call))
  | .report route, args => do
    let report ← resultArgs route args
    return (.report report, s)
  | .tryBranch, [.tagged 0 none] => some (.tagged 0 none,s)
  | .tryBranch, [.tagged 1 (some e)] => some (.tagged 1 (some (.tagged 1 (some e))),s)
  | .residual, [.tagged 1 (some e)] => some (.tagged 1 (some e),s)
  | .debug, [.query q] => some (.query q,s)
  | .arguments, [.text _, .query q] => some (.query q,s)
  | .format, [.query q] => some (.text (invalidQueryMessage q),s)
  | .mustUse, [.text message] => some (.text message,s)
  | _, _ => none

def finish (s : State G) : Option (Result G) := do
  match ← s.regs 0 with
  | .tagged 0 (some (.report r)) => return ⟨s.reversed.reverse,.ok r⟩
  | .tagged 1 (some (.failure e)) => return ⟨s.reversed.reverse,.error e⟩
  | _ => none

/-- Normal calls whose results control the caller suspend with their
actual arguments. The continuation resumes at the decoded successor
with the actual destination local written. -/
inductive Motion (G : Type) where
  | final (r : Option (Result G))
  | parse (cfg : NativeConfig) (input : String) (next : Except FrontendError Parsed → Motion G)
  | count (expr : Expr) (cap : Nat) (next : Except Size.Refusal Nat → Motion G)
  | remaining (cfg : NativeConfig) (ns : Nat) (next : Option NativeConfig → Motion G)
  | validate (call : Validation G) (next : Except String (Report G) → Motion G)

def perform (svc : Services G) (s : State G) (out : Nat) (resume : State G → Motion G) :
    BudgetCode11.Service → List (Value G) → Motion G
  | .parse, [.text text, .config cfg] => .parse cfg text fun
    | .ok parsed => resume (s.set out (.tagged 0 (some (.expr parsed.expr))))
    | .error error => resume (s.set out (.tagged 1 (some (.frontend error))))
  | .required, [.expr expr, .num cap] => .count expr cap fun
    | .ok n => resume (s.set out (.tagged 0 (some (.num n))))
    | .error reason => resume (s.set out (.tagged 1 (some (.reason (.size reason)))))
  | .remaining, [.config cfg, .duration ns] =>
    let next := s.note (.remaining cfg ns)
    .remaining cfg ns fun
      | none => resume (next.set out (.tagged 0 none))
      | some worker => resume (next.set out (.tagged 1 (some (.config worker))))
  | .validate route, args => Id.run do
    let some (reg, q, graphs, input) := validateArgs route args | return .final none
    let some (.report report) := s.regs reg | return .final none
    let call : Validation G := ⟨route,q,report,graphs,input⟩
    let next := s.note (.validate call)
    return .validate call fun
      | .ok validated => resume ((next.set reg (.report validated)).set out (.tagged 0 none))
      | .error err => resume (next.set out (.tagged 1 (some (.failure (.validation err)))))
  | op, args =>
    match invoke svc s op args with
    | none => .final none
    | some (value, post) => resume (post.set out value)

def run (svc : Services G) (code : Code) : Nat → Nat → State G → Motion G
  | 0, _, _ => .final none
  | fuel+1, pc, s => Id.run do
    let some block := code[pc]? | return .final none
    let some st := applyAssignments block.assignments s | return .final none
    match block.term with
    | .ret => return .final (finish st)
    | .unreachable => return .final none
    | .jump next => return run svc code fuel next st
    | .drop r next => return run svc code fuel next (st.clear r)
    | .branch o arms other =>
      let some (.num val) := st.get o | return .final none
      return run svc code fuel ((arms.lookup val).getD other) st
    | .call reg op oper next =>
      let some args := oper.mapM st.get | return .final none
      return perform svc st reg (run svc code fuel next) op args

def Motion.evaluate (svc : Services G) (budget : BudgetMir10.Graph) : Motion G → Option (Result G)
  | .final r => r
  | .parse cfg input next => Motion.evaluate svc budget (next (Guarded.parse cfg input))
  | .count expr cap next => Motion.evaluate svc budget (next (Size.required expr cap))
  | .remaining cfg ns next =>
    match BudgetMir10.exec budget cfg (millis ns) with
    | none => none
    | some r => Motion.evaluate svc budget (next r)
  | .validate call next => Motion.evaluate svc budget (next (svc.validate call))

def initial (cfg : NativeConfig) (receiver : Nat) (ticks : Ticks) (args : Args) : State G :=
  let s : State G := {reads := ticks.reads}
  match args with
  | .empty text => s.set 1 (.text text) |>.set 2 (.config cfg) |>.set 3 (.receiver receiver)
  | .binary q l r => s.set 1 (.query q) |>.set 2 (.text l) |>.set 3 (.text r)
      |>.set 4 (.config cfg) |>.set 5 (.receiver receiver)
  | .fullMatch pat input => s.set 1 (.text pat) |>.set 2 (.text input)
      |>.set 3 (.config cfg) |>.set 4 (.receiver receiver)

def execute (svc : Services G) (budget : BudgetMir10.Graph) (code : Code)
    (cfg : NativeConfig) (receiver : Nat) (ticks : Ticks) (args : Args) : Option (Result G) :=
  (run svc code code.length 0 (initial cfg receiver ticks args)).evaluate svc budget

end RegexRel.SourceMatch.Trust.BudgetRun11
