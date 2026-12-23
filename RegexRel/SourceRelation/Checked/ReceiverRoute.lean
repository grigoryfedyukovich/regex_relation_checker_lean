module

public import RegexRel.SourceRelation.Checked.AuxRoute
public import RegexRel.SourceRelation.Checked.CliFix04

/-! Track the concrete object referenced by each receiver on the selected
relation paths. The CLI creates an oriented receiver around a promoted
AutomataBackend. Each direct wrapper uses its own AutomataBackend
promotion. Unsize preserves the referent at this level. This model does
not inspect the resulting machine vtable. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.ReceiverRoute

open SourceMatch
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A promotion name gives MIR provenance. Zero-sized Rust objects may
share a machine address. -/
inductive Origin where
  | cliPromotion | emptyPromotion | binaryPromotion
  deriving DecidableEq, Repr

structure Wrapped where
  inner : Origin
  orientation : Orientation
  selection : Option Nat
  deriving DecidableEq

inductive Receiver where
  | automata (origin : Origin)
  | oriented (wrapper : Wrapped)
  deriving DecidableEq

inductive Value where
  | base (origin : Origin)
  | baseRef (origin : Origin)
  | wrapper (obj : Wrapped)
  | wrapperRef (obj : Wrapped)
  | erased (obj : Receiver)
  | direction (dir : Orientation)
  | selection | cell

abbrev Frame := List (Nat × Value)

def Frame.read (f : Frame) (slot : Nat) : Option Value :=
  (f.find? (·.1 == slot)).map Prod.snd

def Frame.move (f : Frame) (slot : Nat) : Frame :=
  f.filter (·.1 != slot)

def borrow : Value → Option Value
  | .base origin => some (.baseRef origin)
  | .wrapper obj => some (.wrapperRef obj)
  | _ => none

def unsize : Value → Option Receiver
  | .baseRef origin => some (.automata origin)
  | .wrapperRef obj => some (.oriented obj)
  | _ => none

structure Promotion where
  valueSlot : Nat
  refSlot : Nat
  sourceSlot : Nat
  deriving DecidableEq, Repr

def Promotion.run (p : Promotion) (origin : Origin) : Option Value := do
  let state : Frame := [(p.valueSlot, .base origin)]
  let ref ← state.read p.sourceSlot >>= borrow
  Frame.read ((p.refSlot, ref) :: state) 0

structure DirectCode where
  promoted : Nat
  erased : Nat
  unsizeFrom : Nat
  argument : Nat
  promotion : Promotion
  deriving DecidableEq, Repr

def DirectCode.run (p : DirectCode) (origin : Origin) : Option Receiver := do
  let value ← p.promotion.run origin
  let state : Frame := [(p.promoted, value)]
  let object ← state.read p.unsizeFrom >>= unsize
  let arguments : Frame := (p.erased, .erased object) :: state
  let .erased actual ← arguments.read p.argument | none
  return actual

structure Constructor where
  noneAt : Nat
  cellAt : Nat
  cellArg : Nat
  result : Nat
  inner : Nat
  dir : Nat
  cell : Nat
  deriving DecidableEq, Repr

def Constructor.run (p : Constructor) (inner : Receiver) (dir : Orientation) : Option Value := do
  let args : Frame := [(p.noneAt, .selection), (1, .erased inner), (2, .direction dir)]
  let .selection ← args.read p.cellArg | none
  let locals : Frame := (p.cellAt, .cell) :: args.move p.cellArg
  let .erased (.automata original) ← locals.read p.inner | none
  let .direction direction ← locals.read p.dir | none
  let .cell ← locals.read p.cell | none
  Frame.read ((p.result, .wrapper ⟨original, direction, none⟩) :: locals.move p.cell) 0

structure CliCode where
  promoted : Nat
  erased : Nat
  unsizeFrom : Nat
  joined : Nat
  joinFrom : Nat
  direction : Nat
  result : Nat
  innerArg : Nat
  dirArg : Nat
  borrowed : Nat
  borrowFrom : Nat
  outer : Nat
  outerFrom : Nat
  promotion : Promotion
  emptyArg : Nat
  overlapArg : Nat
  includesArg : Nat
  equivalentArg : Nat
  deriving DecidableEq, Repr

def CliCode.argument (p : CliCode) : Nat → Option Nat
  | 73 => some p.emptyArg
  | 71 => some p.overlapArg
  | 70 => some p.includesArg
  | 69 => some p.equivalentArg
  | _ => none

def CliCode.construct (p : CliCode) (ctor : Constructor) (dir : Orientation) :
    Option Frame := do
  let value ← p.promotion.run .cliPromotion
  let promoted : Frame := [(p.promoted, value)]
  let first ← promoted.read p.unsizeFrom >>= unsize
  let erased : Frame := (p.erased, .erased first) :: promoted
  let joined ← erased.read p.joinFrom
  let arguments : Frame := (p.direction, .direction dir) :: (p.joined, joined) :: erased
  let .erased inner ← arguments.read p.innerArg | none
  let .direction direction ← arguments.read p.dirArg | none
  let object ← ctor.run inner direction
  let withObject : Frame := (p.result, object) :: arguments.move p.dirArg
  let ref ← withObject.read p.borrowFrom >>= borrow
  let borrowed : Frame := (p.borrowed, ref) :: withObject
  let outer ← borrowed.read p.outerFrom >>= unsize
  return (p.outer, .erased outer) :: borrowed

def CliCode.run (p : CliCode) (ctor : Constructor) (dir : Orientation) (pc : Nat) :
    Option Receiver := do
  let frame ← p.construct ctor dir
  let slot ← p.argument pc
  let .erased actual ← frame.read slot | none
  return actual

def readPromotion (ls : Array String) (line : Nat) : Option Promotion := do
  let [valueSlot, refSlot, sourceSlot] ← CallRoute.lines ls
    [(line, "        _§ = AutomataBackend;"), (line + 1, "        _§ = &_§;")] | none
  return ⟨valueSlot,refSlot,sourceSlot⟩

def readDirect (ls : Array String) (unary : Bool) : Option DirectCode := do
  let (start, load, call, location) := if unary then
    (11165, "        _§ = const analysis::analyze_empty::promoted[0];",
      "        _0 = analyze_empty_with_backend(copy _1, copy _2, move _§) -> [return: bb1, unwind unreachable];", 11180)
    else (10697, "        _§ = const analysis::analyze_binary::promoted[0];",
      "        _0 = analyze_binary_with_backend(copy _1, copy _2, copy _3, copy _4, move _§) -> [return: bb1, unwind unreachable];", 10712)
  let [promoted, erased, source, arg] ← CallRoute.lines ls
    [(start, load),
     (start + 1, "        _§ = copy _§ as &dyn analysis::RelationBackend (PointerCoercion(Unsize, Implicit));"),
     (start + 2, call)] | none
  return ⟨promoted, erased, source, arg, ← readPromotion ls location⟩

def readConstructor (ls : Array String) : Option Constructor := do
  let [noneAt, cellAt, cellArg, result, inner, dir, cell] ← CallRoute.lines ls [
    (7255, "        _§ = std::option::Option::<OrientationSelection>::None;"),
    (7256, "        _§ = RefCell::<std::option::Option<OrientationSelection>>::new(move _§) -> [return: bb1, unwind unreachable];"),
    (7260, "        _§ = OrientedBackend::<'_> { inner: copy _§, orientation: copy _§, selection: move _§ };")] | none
  return ⟨noneAt,cellAt,cellArg,result,inner,dir,cell⟩

def readCli (ls : Array String) : Option CliCode :=
  let read (shift : Nat) : Option CliCode := do
    let [promoted, erased, copyFrom, joined, joinFrom, dir, obj, inner, dirArg,
      borrowed, borrowFrom, outer, outerFrom, emptyArg, overlapArg, includesArg, oppositeArg] ←
      CallRoute.lines ls [
        (17363 + shift, "        _§ = const run::promoted[8];"),
        (17364 + shift, "        _§ = copy _§ as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"),
        (17369 + shift, "        _§ = copy _§;"),
        (17371 + shift, "        _§ = <OrientationArg as Into<Orientation>>::into(move _96) -> [return: bb66, unwind unreachable];"),
        (17375 + shift, "        _§ = OrientedBackend::<'_>::new(copy _§, move _§) -> [return: bb67, unwind unreachable];"),
        (17379 + shift, "        _§ = &_§;"),
        (17380 + shift, "        _§ = copy _§ as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));"),
        (17423 + shift, "        _102 = analyze_empty_with_backend(copy _105, copy _106, copy _§) -> [return: bb83, unwind unreachable];"),
        (17441 + shift, "        _102 = analyze_binary_with_backend(move _114, copy _115, copy _116, copy _117, copy _§) -> [return: bb83, unwind unreachable];"),
        (17450 + shift, "        _102 = analyze_binary_with_backend(move _120, copy _121, copy _122, copy _123, copy _§) -> [return: bb83, unwind unreachable];"),
        (17459 + shift, "        _102 = analyze_binary_with_backend(move _126, copy _127, copy _128, copy _129, copy _§) -> [return: bb83, unwind unreachable];")] | none
    return ⟨promoted, erased, copyFrom, joined, joinFrom, dir, obj, inner, dirArg,
      borrowed, borrowFrom, outer, outerFrom, ← readPromotion ls 17876, emptyArg, overlapArg, includesArg, oppositeArg⟩
  read 0 <|> (do
    guard ((CliFix04.checkedCode ls.toList 26049).isSome)
    read 9418)

def implPrefix : String :=
  "fn analysis::<impl at src/analysis.rs:308:1: 308:41>::"

/-- The printed definitions at the concrete trait impl span determine
whether that type supplies the expression method or uses the default. -/
def ownMethods (lines : List String) : List String :=
  (lines.filter (·.startsWith implPrefix)).filterMap fun row => do
    let ["", tail] := row.splitOn implPrefix | none
    tail.splitOn "(" |>.head?

def expectedMethods : List String :=
  ["name", "version", "analyze_binary", "analyze_binary_reversed_nfa", "reversed_witness_order",
   "analyze_empty", "analyze_empty_reversed_nfa"]

structure Program where
  cli : CliCode
  empty : DirectCode
  binary : DirectCode
  ctor : Constructor
  methods : List String
  calls : CallRoute.Program
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨⟨80,74,80,73,74,95,94,73,95,98,94,97,98,⟨1,0,1⟩,97,97,97,97⟩,
   ⟨4,3,4,3,⟨1,0,1⟩⟩, ⟨6,5,6,5,⟨1,0,1⟩⟩, ⟨4,3,4,0,1,2,3⟩,
   expectedMethods, CallRoute.expected⟩

def candidate (lib cli : String) : Option Program := do
  let ls := Artifact.rows lib
  let m := ls.toArray
  let c := (Artifact.rows cli).toArray
  return ⟨← readCli c, ← readDirect m true, ← readDirect m false, ← readConstructor m,
    ownMethods ls, ← CallRoute.candidate m c⟩

def decode (lib cli : String) : Option Program := do
  let p ← candidate lib cli
  guard (decide (p = canonical))
  return p

theorem decode_iff {lib cli : String} {p : Program} :
    decode lib cli = some p ↔ candidate lib cli = some p ∧ p = canonical := by
  unfold decode
  cases h : candidate lib cli with
  | none => simp
  | some a =>
    by_cases eq : a = canonical
    · simp [guard,eq,eq_comm]
    · simp [guard,eq]
      intro equal
      exact fun same => eq (equal.trans same)

theorem calls_bound {lib cli : String} {p : Program} (ok : decode lib cli = some p) :
    CallRoute.decode lib cli = some p.calls := by
  obtain ⟨read, h⟩ := decode_iff.mp ok
  have tail : CallRoute.candidate (Artifact.rows lib).toArray (Artifact.rows cli).toArray =
      some p.calls := by
    simp only [candidate] at read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨calls, got, same⟩ := Option.bind_eq_some_iff.mp read
    cases same
    exact got
  exact CallRoute.decode_iff.mpr ⟨tail, congrArg Program.calls h⟩

theorem inventory_exact {lib cli : String} {p : Program} (ok : decode lib cli = some p) :
    ownMethods (Artifact.rows lib) = expectedMethods := by
  obtain ⟨read, code⟩ := decode_iff.mp ok
  simp only [candidate] at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp read
  cases same
  exact congrArg Program.methods code

def cliReceiver (p : Program) (backend : Backend) (dir : Orientation)
    (x : Request) : Option Receiver := do
  let landing ← p.calls.switches[2 + SourceBridgeSelector.Backend.tag backend]?
  guard (landing == 64)
  let decoded ← CallRoute.orient p.calls.convert (CallRoute.orientationTag dir)
  let pc ← p.calls.switches[23 + Dispatch.tag x]?
  p.cli.run p.ctor decoded pc

def directOrigin : Request → Origin
  | .empty _ => .emptyPromotion
  | .pair .. => .binaryPromotion

def directReceiver (p : Program) (x : Request) : Option Receiver :=
  match x with
  | .empty _ => p.empty.run .emptyPromotion
  | .pair .. => p.binary.run .binaryPromotion

theorem cli_receiver_exact {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    (backend : Backend) (dir : Orientation) (x : Request) :
    cliReceiver p backend dir x =
      if backend = .automata then some (.oriented ⟨.cliPromotion,dir,none⟩) else none := by
  rw [(decode_iff.mp ok).2]
  cases backend <;> cases dir <;> cases x with
  | empty => rfl
  | pair k => cases k <;> rfl

theorem direct_receiver_exact {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    (x : Request) :
    directReceiver p x = some (.automata (directOrigin x)) := by
  rw [(decode_iff.mp ok).2]
  cases x <;> rfl


inductive Method where
  | emptyExpr | binaryExpr
  deriving DecidableEq, Repr

def method : Request → Method
  | .empty _ => .emptyExpr
  | .pair .. => .binaryExpr

def Method.exprName : Method → String
  | .emptyExpr => "analyze_empty_expr"
  | .binaryExpr => "analyze_binary_expr"

def Method.workerName : Method → String
  | .emptyExpr => "analyze_empty"
  | .binaryExpr => "analyze_binary"

inductive Target where
  | wrapper | traitDefault
  deriving DecidableEq, Repr

abbrev Lookup := Receiver → Method → Option Target

/-- A source-level lookup on these two methods. The wrapper supplies
its two methods. The concrete impl must have no override for the
expression method. Its graph method is selected separately below. -/
def lookup (p : Program) : Lookup
  | .oriented _, _ => some .wrapper
  | .automata _, method =>
    if p.methods.contains method.exprName then none else some .traitDefault

theorem concrete_target {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    (origin : Origin) (m : Method) :
    lookup p (.automata origin) m = some .traitDefault ∧ p.methods.contains m.workerName = true := by
  rw [(decode_iff.mp ok).2]
  cases m <;> exact ⟨rfl,rfl⟩

structure Call where
  receiver : Receiver
  method : Method
  target : Target
  deriving DecidableEq

structure Trace where
  entry : Receiver
  dynamic : List Call
  concrete : Origin
  worker : Method
  arguments : List CallRoute.Ref
  deriving DecidableEq

def Receiver.ref : Receiver → CallRoute.Ref
  | .automata _ => .inner
  | .oriented _ => .oriented

/-- The inner operand is stored in field zero. CallRoute.forward checks
the orientation tests, field index and argument order. Its projected
value is connected to the inner reference stored by the constructor. -/
def forward (p : Program) (x : Request) (wrapper : Wrapped) (args : List CallRoute.Ref) :
    Option (Origin × List CallRoute.Ref) := do
  let passed ← CallRoute.forward p.calls x wrapper.orientation args
  guard (passed.head? == some .inner)
  return (wrapper.inner, passed)

def dynamicCalls (p : Program) (dispatch : Lookup) (x : Request) (entry : Receiver)
    (args : List CallRoute.Ref) : Option (List Call × Origin × List CallRoute.Ref) := do
  let m := method x
  guard (args.head? == some entry.ref)
  match entry with
  | .oriented wrapper =>
    let .wrapper ← dispatch entry m | none
    let (inner, args) ← forward p x wrapper args
    let .traitDefault ← dispatch (.automata inner) m | none
    return ([⟨entry,m,.wrapper⟩, ⟨.automata inner,m,.traitDefault⟩], inner, args)
  | .automata origin =>
    let .traitDefault ← dispatch entry m | none
    return ([⟨entry,m,.traitDefault⟩], origin, args)

/-- Once the trait default is selected, its Self receiver remains the
concrete Automata origin. The graph method is a static selection on that
type. Both calls use the argument projections checked in CallRoute. -/
def staticWorker (p : Program) (x : Request) (args : List CallRoute.Ref) :
    Option (List CallRoute.Ref) := do
  guard (p.methods.contains (method x).workerName)
  match x with
  | .empty _ => CallRoute.invoke (← CallRoute.invoke args p.calls.defaultU) p.calls.workerU
  | .pair .. => CallRoute.invoke (← CallRoute.invoke args p.calls.defaultB) p.calls.workerB

def follow (p : Program) (dispatch : Lookup) (viaCLI : Bool) (route : Route)
    (x : Request) : Option Trace := do
  let entry ← if viaCLI then cliReceiver p route.backend route.orientation x else directReceiver p x
  let args ← CallRoute.outer p.calls viaCLI x
  let (dynamic, inner, passed) ← dynamicCalls p dispatch x entry args
  let slots ← staticWorker p x passed
  return ⟨entry,dynamic,inner,method x,slots⟩

def resolve (p : Program) (viaCLI : Bool) (route : Route) (x : Request) : Option Trace :=
  follow p (lookup p) viaCLI route x

def expectedTrace (viaCLI : Bool) (x : Request) : Trace :=
  let m := method x
  let slots := CallRoute.operands x
  if viaCLI then
    let entry : Receiver := .oriented ⟨.cliPromotion,.forward,none⟩
    ⟨entry,[⟨entry,m,.wrapper⟩,⟨.automata .cliPromotion,m,.traitDefault⟩],
      .cliPromotion,m,slots⟩
  else
    let origin := directOrigin x
    ⟨.automata origin,[⟨.automata origin,m,.traitDefault⟩],origin,m,slots⟩

theorem resolve_exact {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    (viaCLI : Bool) (x : Request) :
    resolve p viaCLI RegexRel.SourceRelation.canonical x = some (expectedTrace viaCLI x) := by
  rw [(decode_iff.mp ok).2]
  cases viaCLI <;> cases x with
  | empty => rfl
  | pair kind => cases kind <;> rfl

theorem worker_arguments {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    {viaCLI : Bool} {x : Request} {trace : Trace}
    (runs : resolve p viaCLI RegexRel.SourceRelation.canonical x = some trace) :
    CallRoute.workerSlots p.calls viaCLI x = some trace.arguments := by
  rw [resolve_exact ok] at runs
  cases runs
  rw [CallRoute.workerSlots_exact (calls_bound ok)]
  cases viaCLI <;> rfl

/-- For a native interpretation, agreement is needed only at the reached
dynamic calls. The MIR capture contains the coercions and trait calls
but does not supply the machine-level vtable or its layout. -/
def DispatchContract (dispatch : Lookup) (trace : Trace) : Prop :=
  ∀ call ∈ trace.dynamic, dispatch call.receiver call.method = some call.target

/-- Require the supplied slot resolver to implement exactly the dynamic
edge sequence produced by the checked receiver and argument interpreter. -/
def resolveWith (p : Program) (dispatch : Lookup) (viaCLI : Bool) (route : Route)
    (x : Request) : Option Trace := do
  let trace ← resolve p viaCLI route x
  guard (trace.dynamic.all fun call => dispatch call.receiver call.method == some call.target)
  return trace

theorem resolve_with_dispatch {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    (dispatch : Lookup) (viaCLI : Bool) (x : Request) :
    resolveWith p dispatch viaCLI RegexRel.SourceRelation.canonical x = some (expectedTrace viaCLI x) ↔
      DispatchContract dispatch (expectedTrace viaCLI x) := by
  unfold resolveWith
  rw [resolve_exact ok]
  simp [DispatchContract, guard, List.all_eq_true, beq_iff_eq]
  split <;> simp_all

theorem bridge_agrees {lib cli : String} {p : Program} (ok : decode lib cli = some p)
    (viaCLI : Bool) (x : Request) :
    DispatchContract (lookup p) (expectedTrace viaCLI x) := by
  rw [(decode_iff.mp ok).2]
  cases viaCLI <;> cases x <;> simp [DispatchContract, expectedTrace, lookup, method, directOrigin,
    canonical, expectedMethods, Method.exprName]

def observe (p : Program) (helpers : AuxRoute.Program) (ctx : Canonical.Context)
    (pg : CommandTrace.Program ctx.pin) (viaCLI : Bool) (x : Request) :
    Option (Trace × RustNfaBackend.BackendReport × AuxRoute.ReportFields) := do
  let trace ← resolve p viaCLI ctx.route x
  let (out, fields) ← AuxRoute.observe helpers ctx pg p.calls viaCLI x
  return (trace, out, fields)

theorem observe_qualified {p : Program} {helpers : AuxRoute.Program} {ctx : Canonical.Context}
    {pg : CommandTrace.Program ctx.pin} {x : Request} {q : RegexScalarCodec.QueryInput}
    {b : Prepared} {out : RustNfaBackend.BackendReport} {meaning : Prop}
    (ok : decode ctx.pin.mir pg.cli = some p)
    (metadata : AuxRoute.decode ctx.pin.mir = some helpers)
    (qualified : CallRoute.Qualified ctx pg p.calls x q b out meaning)
    (fits : AuxRoute.baseTotal ctx.options.phases < 2^128) (viaCLI : Bool) :
    observe p helpers ctx pg viaCLI x =
      some (expectedTrace viaCLI x, out, AuxRoute.model x ctx.cfg.settings b out ctx.options.phases) := by
  unfold observe
  have identified : resolve p viaCLI ctx.route x = some (expectedTrace viaCLI x) :=
    ctx.accepted.1.symm ▸ resolve_exact ok viaCLI x
  rw [identified]
  rw [AuxRoute.observe_qualified metadata qualified fits viaCLI]; rfl

def observeWith (p : Program) (dispatch : Lookup) (helpers : AuxRoute.Program)
    (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin) (viaCLI : Bool)
    (x : Request) : Option (Trace × RustNfaBackend.BackendReport × AuxRoute.ReportFields) := do
  let trace ← resolveWith p dispatch viaCLI ctx.route x
  let (out, fields) ← AuxRoute.observe helpers ctx pg p.calls viaCLI x
  return (trace, out, fields)

/-- The result remains tied to the original operands when the supplied
resolver agrees at the dynamically dispatched expression calls. -/
theorem observe_with_dispatch {p : Program} {helpers : AuxRoute.Program} {ctx : Canonical.Context}
    {pg : CommandTrace.Program ctx.pin} {x : Request} {q : RegexScalarCodec.QueryInput}
    {b : Prepared} {out : RustNfaBackend.BackendReport} {meaning : Prop}
    (ok : decode ctx.pin.mir pg.cli = some p)
    (metadata : AuxRoute.decode ctx.pin.mir = some helpers)
    (qualified : CallRoute.Qualified ctx pg p.calls x q b out meaning)
    (fits : AuxRoute.baseTotal ctx.options.phases < 2^128) (viaCLI : Bool) (dispatch : Lookup)
    (slots : DispatchContract dispatch (expectedTrace viaCLI x)) :
    observeWith p dispatch helpers ctx pg viaCLI x =
      some (expectedTrace viaCLI x, out, AuxRoute.model x ctx.cfg.settings b out ctx.options.phases) := by
  unfold observeWith
  have resolved := (resolve_with_dispatch ok dispatch viaCLI x).mpr slots
  rw [ctx.accepted.1, resolved, AuxRoute.observe_qualified metadata qualified fits viaCLI]; rfl

theorem observe_clock_qualified {p : Program} {helpers : AuxRoute.Program} {ctx : Canonical.Context}
    {pg : CommandTrace.Program ctx.pin} {trace : Clock.Trace} {x : Request}
    {q : RegexScalarCodec.QueryInput} {b : Prepared} {out : RustNfaBackend.BackendReport}
    {meaning : Prop} (ok : decode ctx.pin.mir pg.cli = some p)
    (metadata : AuxRoute.decode ctx.pin.mir = some helpers) (valid : trace.valid = true)
    (qualified : CallRoute.Qualified (Observed.configure ctx trace) pg p.calls x q b out meaning)
    (viaCLI : Bool) :
    observe p helpers (Observed.configure ctx trace) pg viaCLI x =
      some (expectedTrace viaCLI x, out, AuxRoute.model x ctx.cfg.settings b out trace.phases) :=
  observe_qualified (ctx := Observed.configure ctx trace) ok metadata qualified
    (AuxRoute.base_fits (Clock.valid_clock trace valid).2) viaCLI

end RegexRel.SourceRelation.Checked.ReceiverRoute
