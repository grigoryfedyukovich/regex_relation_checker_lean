module

public import RegexRel.SourceRelation.Checked.ReceiverRoute
public import RegexRel.SourceRelation.Checked.OriginalValidation

/-! Source-level selection by trait method name. The receiver and call
projection records which concrete object supplied the method. The
captured definitions supply the targets and the results of the reached
report metadata methods on the canonical route. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.DispatchRoute

open SourceMatch
open ReceiverRoute (Receiver Origin Method Wrapped)
open RelationModel (Request)
open RegexAbsenceCertificate (Prepared)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaBackend (BackendReport)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive MetadataMethod where
  | name | version | orientation | selection | witnessOrder
  deriving DecidableEq, Repr

def MetadataMethod.symbol : MetadataMethod → String
  | .name => "name"
  | .version => "version"
  | .orientation => "orientation"
  | .selection => "orientation_selection"
  | .witnessOrder => "witness_order"

inductive Body where
  | automata | oriented | defaultBody
  deriving DecidableEq, Repr

structure Tables where
  automata : List String
  oriented : List String
  defaults : List String
  deriving DecidableEq, Repr

def methodNames (start : String) (rows : List String) : List String :=
  (rows.filter (·.startsWith start)).filterMap fun row => do
    let ["", tail] := row.splitOn start | none
    let name ← tail.splitOn "(" |>.head?
    if name.contains ':' then none else some name

def readTables (rows : List String) : Tables :=
  ⟨ReceiverRoute.ownMethods rows,
    methodNames "fn analysis::<impl at src/analysis.rs:661:1: 661:45>::" rows,
    methodNames "fn RelationBackend::" rows⟩

def expectedTables : Tables :=
  ⟨ReceiverRoute.expectedMethods,
    ["name","version","orientation","orientation_selection","witness_order",
      "analyze_binary","analyze_binary_expr","match_input","analyze_empty","analyze_empty_expr"],
    ["orientation","orientation_selection","witness_order","reversed_witness_order",
      "analyze_binary_reversed_nfa","analyze_binary_expr","analyze_empty_expr","match_input",
      "analyze_empty_reversed_nfa"]⟩

def Tables.select (tables : Tables) (receiver : Receiver) (symbol : String) : Option Body :=
  let (supplied, body) := match receiver with
    | .automata _ => (tables.automata, Body.automata)
    | .oriented _ => (tables.oriented, Body.oriented)
  if supplied.contains symbol then some body
  else if tables.defaults.contains symbol then some .defaultBody else none

def Tables.expression (tables : Tables) : ReceiverRoute.Lookup := fun receiver method =>
  match tables.select receiver method.exprName with
  | some .oriented => some .wrapper
  | some .defaultBody => some .traitDefault
  | _ => none

structure Projection where
  dest : Nat
  field : Nat
  arg : Nat
  deriving DecidableEq, Repr

def Projection.apply (code : Projection) (wrapper : Wrapped) : Option Receiver := do
  let locals : ReceiverRoute.Frame := [(1,.wrapperRef wrapper)]
  let .wrapperRef actual ← locals.read 1 | none
  guard (code.field == 0)
  let .erased inner ← ReceiverRoute.Frame.read ((code.dest, .erased (.automata actual.inner)) :: locals) code.arg
    | none
  return inner

structure ForwardBranch where
  field : Nat
  forwardPC : Nat
  deriving DecidableEq, Repr

def ForwardBranch.reaches (code : ForwardBranch) (wrapper : Wrapped) : Bool :=
  code.field == 1 && wrapper.orientation == .forward && code.forwardPC == 4

structure MetadataCode where
  leaves : AuxRoute.BackendCode
  name : Projection
  version : Projection
  orientationArm : ForwardBranch
  orientation : Projection
  cellField : Nat
  orderArm : ForwardBranch
  order : Projection
  deriving DecidableEq, Repr

def expectedMetadata : MetadataCode :=
  ⟨AuxRoute.expectedBackend, ⟨2,0,2⟩, ⟨2,0,2⟩, ⟨1,4⟩, ⟨3,0,3⟩, 2, ⟨1,4⟩, ⟨10,0,10⟩⟩

def readMetadata (rows : Array String) : Option MetadataCode := do
  let _ ← CallRoute.lines rows [
    (6485, r###"fn RelationBackend::orientation(_1: &Self) -> &str {"###),
    (6489, r###"    bb0: {"###),
    (6491, r###"        return;"###),
    (6492, r###"    }"###),
    (6499, r###"fn RelationBackend::orientation_selection(_1: &Self) -> std::option::Option<OrientationSelection> {"###),
    (6503, r###"    bb0: {"###),
    (6504, r###"        _0 = std::option::Option::<OrientationSelection>::None;"###),
    (6505, r###"        return;"###),
    (6506, r###"    }"###),
    (6509, r###"fn RelationBackend::witness_order(_1: &Self) -> &str {"###),
    (6513, r###"    bb0: {"###),
    (6515, r###"        return;"###),
    (6516, r###"    }"###),
    (7015, r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::name(_1: &AutomataBackend) -> &str {"###),
    (7019, r###"    bb0: {"###),
    (7021, r###"        return;"###),
    (7022, r###"    }"###),
    (7030, r###"fn analysis::<impl at src/analysis.rs:308:1: 308:41>::version(_1: &AutomataBackend) -> &str {"###),
    (7034, r###"    bb0: {"###),
    (7036, r###"        return;"###),
    (7037, r###"    }"###)]
  let _ ← CallRoute.lines rows [
    (8599, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::name(_1: &OrientedBackend<'_>) -> &str {"###),
    (8604, r###"    bb0: {"###),
    (8609, r###"    bb1: {"###),
    (8610, r###"        return;"###),
    (8611, r###"    }"###),
    (8614, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::version(_1: &OrientedBackend<'_>) -> &str {"###),
    (8619, r###"    bb0: {"###),
    (8624, r###"    bb1: {"###),
    (8625, r###"        return;"###),
    (8626, r###"    }"###),
    (8629, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation(_1: &OrientedBackend<'_>) -> &str {"###),
    (8635, r###"    bb0: {"###),
    (8654, r###"    bb4: {"###),
    (8659, r###"    bb5: {"###),
    (8660, r###"        return;"###),
    (8661, r###"    }"###),
    (8703, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::witness_order(_1: &OrientedBackend<'_>) -> &str {"###),
    (8718, r###"    bb0: {"###),
    (8737, r###"    bb4: {"###),
    (8767, r###"    bb10: {"###),
    (8768, r###"        return;"###),
    (8769, r###"    }"###)]
  let [nDst, nField, nArg, vDst, vField, vArg, oTag, oBranch, oDst, oField, oArg, wTag, wBranch, wDst, wField, wArg] ← CallRoute.lines rows [
    (8605, r###"        _§ = no_retag copy ((*_1).§: &dyn analysis::RelationBackend);"###),
    (8606, r###"        _0 = <dyn RelationBackend as RelationBackend>::name(copy _§) -> [return: bb1, unwind unreachable];"###),
    (8620, r###"        _§ = no_retag copy ((*_1).§: &dyn analysis::RelationBackend);"###),
    (8621, r###"        _0 = <dyn RelationBackend as RelationBackend>::version(copy _§) -> [return: bb1, unwind unreachable];"###),
    (8636, r###"        _2 = discriminant(((*_1).§: analysis::Orientation));"###),
    (8637, r###"        switchInt(move _2) -> [0: bb§, 1: bb3, 2: bb2, otherwise: bb1];"###),
    (8655, r###"        _§ = no_retag copy ((*_1).§: &dyn analysis::RelationBackend);"###),
    (8656, r###"        _0 = <dyn RelationBackend as RelationBackend>::orientation(copy _§) -> [return: bb5, unwind unreachable];"###),
    (8719, r###"        _2 = discriminant(((*_1).§: analysis::Orientation));"###),
    (8720, r###"        switchInt(move _2) -> [0: bb§, 1: bb3, 2: bb2, otherwise: bb1];"###),
    (8738, r###"        _§ = no_retag copy ((*_1).§: &dyn analysis::RelationBackend);"###),
    (8739, r###"        _0 = <dyn RelationBackend as RelationBackend>::witness_order(copy _§) -> [return: bb10, unwind unreachable];"###)] | none
  let [cellField] ← CallRoute.lines rows [
    (8672, r###"fn analysis::<impl at src/analysis.rs:661:1: 661:45>::orientation_selection(_1: &OrientedBackend<'_>) -> std::option::Option<OrientationSelection> {"###),
    (8680, r###"    bb0: {"###),
    (8681, r###"        _5 = &((*_1).§: std::cell::RefCell<std::option::Option<report::OrientationSelection>>);"###),
    (8682, r###"        _4 = RefCell::<std::option::Option<OrientationSelection>>::borrow(move _5) -> [return: bb1, unwind unreachable];"###),
    (8683, r###"    }"###),
    (8684, r###""###),
    (8685, r###"    bb1: {"###),
    (8686, r###"        _3 = &_4;"###),
    (8687, r###"        _2 = <Ref<'_, std::option::Option<OrientationSelection>> as Deref>::deref(move _3) -> [return: bb2, unwind unreachable];"###),
    (8688, r###"    }"###),
    (8689, r###""###),
    (8690, r###"    bb2: {"###),
    (8691, r###"        _0 = <std::option::Option<OrientationSelection> as Clone>::clone(copy _2) -> [return: bb3, unwind unreachable];"###),
    (8692, r###"    }"###),
    (8693, r###""###),
    (8694, r###"    bb3: {"###),
    (8695, r###"        drop(_4) -> [return: bb4, unwind unreachable];"###),
    (8696, r###"    }"###),
    (8697, r###""###),
    (8698, r###"    bb4: {"###),
    (8699, r###"        return;"###),
    (8700, r###"    }"###)] | none
  let _ ← CallRoute.lines rows [
    (15591, r###"        _0 = base_report(copy _1, copy _9, copy _12, copy _10, copy _11, move _49, move _51, copy _4, copy _5, copy _6, copy _7, copy _8) -> [return: bb27, unwind unreachable];"###),
    (15814, r###"        _0 = base_report(move _27, copy _7, copy _10, copy _8, copy _9, move _28, move _30, copy _2, copy _3, copy _4, copy _5, copy _6) -> [return: bb12, unwind unreachable];"###),
    (15872, r###"fn base_report(_1: Query, _2: Verdict, _3: std::option::Option<Witness>, _4: &str, _5: &str, _6: usize, _7: std::option::Option<usize>, _8: BackendResult, _9: &Config, _10: Duration, _11: Duration, _12: &dyn RelationBackend) -> report::Report {"###),
    (15944, r###"    bb4: {"###),
    (15945, r###"        _25 = <dyn RelationBackend as RelationBackend>::name(copy _12) -> [return: bb5, unwind unreachable];"###),
    (15946, r###"    }"###),
    (15947, r###""###),
    (15948, r###"    bb5: {"###),
    (15949, r###"        _24 = <str as ToOwned>::to_owned(copy _25) -> [return: bb6, unwind unreachable];"###),
    (15950, r###"    }"###),
    (15951, r###""###),
    (15952, r###"    bb6: {"###),
    (15953, r###"        _27 = <dyn RelationBackend as RelationBackend>::version(copy _12) -> [return: bb7, unwind unreachable];"###),
    (15954, r###"    }"###),
    (15955, r###""###),
    (15956, r###"    bb7: {"###),
    (15957, r###"        _26 = <str as ToOwned>::to_owned(copy _27) -> [return: bb8, unwind unreachable];"###),
    (15958, r###"    }"###),
    (15959, r###""###),
    (15960, r###"    bb8: {"###),
    (15961, r###"        _29 = <dyn RelationBackend as RelationBackend>::orientation(copy _12) -> [return: bb9, unwind unreachable];"###),
    (15962, r###"    }"###),
    (15963, r###""###),
    (15964, r###"    bb9: {"###),
    (15965, r###"        _28 = <str as ToOwned>::to_owned(copy _29) -> [return: bb10, unwind unreachable];"###),
    (15966, r###"    }"###),
    (15967, r###""###),
    (15968, r###"    bb10: {"###),
    (15969, r###"        _30 = <dyn RelationBackend as RelationBackend>::orientation_selection(copy _12) -> [return: bb11, unwind unreachable];"###),
    (15970, r###"    }"###),
    (15971, r###""###),
    (15972, r###"    bb11: {"###),
    (15973, r###"        _23 = BackendInfo { name: move _24, version: move _26, orientation: move _28, orientation_selection: move _30 };"###),
    (15974, r###"        _32 = <str as ToOwned>::to_owned(copy _4) -> [return: bb12, unwind unreachable];"###),
    (15996, r###"        _44 = semantics(copy _9, copy _12) -> [return: bb15, unwind unreachable];"###),
    (15589, r###"    bb26: {"###),
    (15594, r###"    bb27: {"###),
    (15595, r###"        return;"###),
    (15812, r###"    bb11: {"###),
    (15817, r###"    bb12: {"###),
    (15818, r###"        return;"###),
    (15999, r###"    bb15: {"###),
    (16000, r###"        _0 = report::Report { schema_version: const "1", tool_version: const "0.1.2", backend: move _23, query: copy _1, verdict: copy _2, witness: copy _3, diagnostic: move _31, statistics: move _37, semantics: move _44 };"###),
    (16448, r###"fn semantics(_1: &Config, _2: &dyn RelationBackend) -> Semantics {"###),
    (16455, r###"    bb0: {"###),
    (16456, r###"        _3 = <dyn RelationBackend as RelationBackend>::witness_order(copy _2) -> [return: bb1, unwind unreachable];"###),
    (16459, r###"    bb1: {"###),
    (16460, r###"        _4 = copy ((*_1).4: bool);"###),
    (16461, r###"        _0 = Semantics { match_mode: const "full_string", witness_order: move _3, shorthand_classes: const "ascii_defined", dot_matches_newline: move _4, bounded: const false };"###),
    (16462, r###"        return;"###)]
  let name ← AuxRoute.leaf rows 7020
  let version ← AuxRoute.leaf rows 7035
  let orientation ← AuxRoute.leaf rows 6490
  let witnessOrder ← AuxRoute.leaf rows 6514
  return ⟨⟨name,version,orientation,witnessOrder⟩, ⟨nDst,nField,nArg⟩, ⟨vDst,vField,vArg⟩,
    ⟨oTag,oBranch⟩, ⟨oDst,oField,oArg⟩, cellField, ⟨wTag,wBranch⟩, ⟨wDst,wField,wArg⟩⟩

structure Image (mir cli : String) where
  receiver : ReceiverRoute.Program
  receiverBound : ReceiverRoute.decode mir cli = some receiver
  tables : Tables
  tablesBound : readTables (Artifact.rows mir) = tables
  tablesExact : tables = expectedTables
  metadata : MetadataCode
  metadataBound : readMetadata (Artifact.rows mir).toArray = some metadata
  metadataExact : metadata = expectedMetadata

def decode (mir cli : String) : Option (Image mir cli) :=
  match recv : ReceiverRoute.decode mir cli with
  | none => none
  | some p =>
    let tables := readTables (Artifact.rows mir)
    if h : tables = expectedTables then
      match code : readMetadata (Artifact.rows mir).toArray with
      | none => none
      | some md =>
        if same : md = expectedMetadata then some ⟨p,recv,tables,rfl,h,md,code,same⟩ else none
    else none

variable {mir cli : String}

theorem expression_lookup (p : Image mir cli) :
    p.tables.expression = ReceiverRoute.lookup p.receiver := by
  rw [p.tablesExact, (ReceiverRoute.decode_iff.mp p.receiverBound).2]
  funext receiver method
  cases receiver <;> cases method <;> rfl

def express (p : Image mir cli) (viaCLI : Bool) (route : Route) (x : Request) :
    Option ReceiverRoute.Trace := do
  guard (decide (route = canonical))
  let trace ← ReceiverRoute.follow p.receiver p.tables.expression viaCLI route x
  let .automata ← p.tables.select (.automata trace.concrete) trace.worker.workerName | none
  return trace

theorem express_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    express p viaCLI canonical x = some (ReceiverRoute.expectedTrace viaCLI x) := by
  have reached := ReceiverRoute.resolve_exact p.receiverBound viaCLI x
  change ReceiverRoute.follow p.receiver (ReceiverRoute.lookup p.receiver) viaCLI canonical x =
    _ at reached
  unfold express
  rw [expression_lookup, reached, p.tablesExact]
  cases viaCLI <;> cases x <;> rfl

/-- Trait's fallback is chosen only if the concrete inventory has no
override and the trait body is actually present. -/
theorem used_slots (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    ReceiverRoute.DispatchContract p.tables.expression (ReceiverRoute.expectedTrace viaCLI x) := by
  rw [expression_lookup]
  exact ReceiverRoute.bridge_agrees p.receiverBound viaCLI x

inductive MetadataValue where
  | text (value : String)
  | selection (value : Option Nat)
  deriving DecidableEq, Repr

structure MetadataCall where
  receiver : Receiver
  method : MetadataMethod
  body : Body
  deriving DecidableEq

def MetadataCode.base (code : MetadataCode) (body : Body) (method : MetadataMethod) :
    Option MetadataValue :=
  match body, method with
  | .automata, .name => some (.text code.leaves.name)
  | .automata, .version => some (.text code.leaves.version)
  | .defaultBody, .orientation => some (.text code.leaves.orientation)
  | .defaultBody, .witnessOrder => some (.text code.leaves.witnessOrder)
  | .defaultBody, .selection => some (.selection none)
  | _, _ => none

def MetadataCode.receiver (code : MetadataCode) (wrapper : Wrapped) :
    MetadataMethod → Option Receiver
  | .name => code.name.apply wrapper
  | .version => code.version.apply wrapper
  | .orientation => do
    guard (code.orientationArm.reaches wrapper)
    code.orientation.apply wrapper
  | .witnessOrder => do
    guard (code.orderArm.reaches wrapper)
    code.order.apply wrapper
  | .selection => none

def MetadataCode.call (code : MetadataCode) (tables : Tables) (receiver : Receiver)
    (method : MetadataMethod) : Option (MetadataValue × List MetadataCall) := do
  let body ← tables.select receiver method.symbol
  let entry : MetadataCall := ⟨receiver, method, body⟩
  match receiver, body, method with
  | .oriented wrapper, .oriented, .selection =>
    if code.cellField == 2 then return (.selection wrapper.selection, [entry]) else none
  | .oriented wrapper, .oriented, _ =>
    let inner ← code.receiver wrapper method
    let target ← tables.select inner method.symbol
    let value ← code.base target method
    return (value, [entry,⟨inner,method,target⟩])
  | _, _, _ =>
    let value ← code.base body method
    return (value,[entry])

structure MetadataTrace where
  fields : AuxRoute.BackendCode
  selection : Option Nat
  calls : List MetadataCall
  deriving DecidableEq

def MetadataCode.report (code : MetadataCode) (tables : Tables) (receiver : Receiver) :
    Option MetadataTrace := do
  let call := code.call tables receiver
  let (.text name, n) ← call .name | none
  let (.text version, v) ← call .version | none
  let (.text orientation, o) ← call .orientation | none
  let (.selection selection, s) ← call .selection | none
  let (.text order, w) ← call .witnessOrder | none
  return ⟨⟨name,version,orientation,order⟩,selection,n ++ v ++ o ++ s ++ w⟩

def expectedMetadataCalls (viaCLI : Bool) (x : Request) : List MetadataCall :=
  let receiver := (ReceiverRoute.expectedTrace viaCLI x).entry
  let origin := (ReceiverRoute.expectedTrace viaCLI x).concrete
  let call (method : MetadataMethod) (body : Body) : List MetadataCall :=
    if viaCLI then
      if method = MetadataMethod.selection then [⟨receiver,method,.oriented⟩]
      else [⟨receiver,method,.oriented⟩,⟨.automata origin,method,body⟩]
    else [⟨receiver,method,body⟩]
  call .name .automata ++ call .version .automata ++ call .orientation .defaultBody ++
    call .selection .defaultBody ++ call .witnessOrder .defaultBody

theorem report_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    p.metadata.report p.tables (ReceiverRoute.expectedTrace viaCLI x).entry =
      some ⟨AuxRoute.expectedBackend, none, expectedMetadataCalls viaCLI x⟩ := by
  rw [p.metadataExact,p.tablesExact]
  cases viaCLI <;> cases x <;> rfl

def resolve (p : Image mir cli) (viaCLI : Bool) (route : Route) (x : Request) :
    Option (ReceiverRoute.Trace × MetadataTrace) := do
  let trace ← express p viaCLI route x
  let fields ← p.metadata.report p.tables trace.entry
  return (trace,fields)

theorem resolve_exact (p : Image mir cli) (viaCLI : Bool) (x : Request) :
    resolve p viaCLI canonical x =
      some (ReceiverRoute.expectedTrace viaCLI x,
        ⟨AuxRoute.expectedBackend,none,expectedMetadataCalls viaCLI x⟩) := by
  simp [resolve,express_exact,report_exact]

section Execute

variable {ctx : Canonical.Context} {pg : CommandTrace.Program ctx.pin}

def finish (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Image ctx.pin.mir pg.cli) (image : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) (built : Prepared) : Option AnalysisReturn := do
  let trace ← express p viaCLI ctx.route x
  guard (decide (trace.arguments = CallRoute.operands x))
  let code := p.receiver.calls
  let found ← Pipeline.workers pg.pipeline built.query built.profile ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.clock
  if CallRoute.reportSlots code x ≠ some (CallRoute.reportArgs x) then none else
  let draft ← CallRoute.draft code (WitnessReplay.allowance ctx.cfg.cap.toNat) found
  let _ ← p.metadata.report p.tables trace.entry
  if CallRoute.validatorSlots code x ≠ some (CallRoute.validatorArgs x) then none else
  let result ← OriginalValidation.validate image built draft
  CallRoute.unwind code x result

theorem finish_exact (p : Image ctx.pin.mir pg.cli) (image : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) (built : Prepared) :
    finish ctx pg p image viaCLI x built =
      OriginalValidation.finish ctx pg p.receiver.calls image viaCLI x built := by
  have route : ctx.route = canonical := ctx.accepted.1
  have h := ReceiverRoute.calls_bound p.receiverBound
  have args : (ReceiverRoute.expectedTrace viaCLI x).arguments = CallRoute.operands x := by
    cases viaCLI <;> rfl
  simp only [finish, route, express_exact, args, decide_true, guard, pure,
    Bind.bind, Option.bind_some, OriginalValidation.finish, CallRoute.workerSlots_exact h,
    CallRoute.reportSlots_exact h, CallRoute.validatorSlots_exact h, report_exact, ne_eq,
    not_true_eq_false, ↓reduceIte]

def body (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Image ctx.pin.mir pg.cli) (image : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) : Option AnalysisReturn := do
  let code := p.receiver.calls
  let request ← CallRoute.entry code x
  match ← CallRoute.read code pg.pipeline.parser ctx.cfg request with
  | .error error => return .frontend error
  | .ok input =>
    let built ← CallRoute.build code pg.pipeline.base.frontend ctx.first input
    if Resource.prepareCheck ctx.cfg.cap.toNat built then finish ctx pg p image viaCLI request built
    else none

theorem body_exact (p : Image ctx.pin.mir pg.cli) (image : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) :
    body ctx pg p image viaCLI x =
      OriginalValidation.runBody ctx pg p.receiver.calls image viaCLI x := by
  simp only [body, OriginalValidation.runBody, finish_exact]
  rfl

/-- Enter either decoded caller. The direct wrapper has the same
restricted domain as the CLI projection. -/
def run (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Image ctx.pin.mir pg.cli) (image : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) : Option AnalysisReturn := do
  let code := p.receiver.calls
  guard (CallRoute.accepts code ctx.route ctx.cfg)
  if viaCLI then
    let input ← CallRoute.dispatch code x
    let result ← body ctx pg p image true input
    CallRoute.resume code result
  else
    let input ← CallRoute.convenience code x
    body ctx pg p image false input

theorem run_exact (p : Image ctx.pin.mir pg.cli) (image : OriginalValidation.Image ctx.pin.mir)
    (viaCLI : Bool) (x : Request) :
    run ctx pg p image viaCLI x = if viaCLI then
      OriginalValidation.analyze ctx pg p.receiver.calls image x
    else OriginalValidation.direct ctx pg p.receiver.calls image x := by
  have accepted := (CallRoute.accepts_iff (ReceiverRoute.calls_bound p.receiverBound) _ _).mpr ctx.accepted
  cases viaCLI <;>
    simp only [run, accepted, guard, pure, Bind.bind, Option.bind_some, body_exact,
      Bool.false_eq_true, ↓reduceIte, OriginalValidation.analyze, OriginalValidation.direct]

theorem bound_bytes (_p : Image ctx.pin.mir pg.cli) :
    ctx.pin.files.builtin.publicFiles.nfa.mir = ctx.pin.mir.toUTF8 ∧
    ctx.pin.files.builtin.publicFiles.cli = pg.cli.toUTF8 :=
  ⟨ctx.pin.same, pg.identical⟩

def observe (ctx : Canonical.Context) (pg : CommandTrace.Program ctx.pin)
    (p : Image ctx.pin.mir pg.cli) (validator : OriginalValidation.Image ctx.pin.mir)
    (helpers : AuxRoute.Program) (viaCLI : Bool) (x : Request) :
    Option (ReceiverRoute.Trace × MetadataTrace × BackendReport × AuxRoute.ReportFields) := do
  let (_, built) ← Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x
  let .success out ← run ctx pg p validator viaCLI x | none
  let (dispatch, metadata) ← resolve p viaCLI ctx.route x
  guard (metadata.selection.isNone)
  let fields ← AuxRoute.report {helpers with backend := metadata.fields}
    x ctx.cfg.settings built out ctx.options.phases
  return (dispatch,metadata,out,fields)

theorem observe_qualified (p : Image ctx.pin.mir pg.cli)
    (validator : OriginalValidation.Image ctx.pin.mir)
    {helpers : AuxRoute.Program} (decoded : AuxRoute.decode ctx.pin.mir = some helpers)
    (viaCLI : Bool) {x : Request} {input : RegexScalarCodec.QueryInput} {built : Prepared}
    {out : BackendReport}
    (qualified : OriginalValidation.Qualified ctx pg p.receiver.calls validator x input built out)
    (fits : AuxRoute.baseTotal ctx.options.phases < 2^128) :
    observe ctx pg p validator helpers viaCLI x =
      some (ReceiverRoute.expectedTrace viaCLI x,
        ⟨AuxRoute.expectedBackend,none,expectedMetadataCalls viaCLI x⟩,
        out, AuxRoute.model x ctx.cfg.settings built out ctx.options.phases) := by
  have route : ctx.route = canonical := ctx.accepted.1
  have backend : {helpers with backend := AuxRoute.expectedBackend} = helpers := by
    obtain ⟨_,eq,_⟩ := AuxRoute.decode_iff.mp decoded
    rw [eq]
    rfl
  have report := AuxRoute.report_exact decoded x ctx.cfg.settings built out ctx.options.phases
  rw [ite_eq_left fits] at report
  cases viaCLI <;> simp [observe,qualified.route.source,run_exact,qualified.cli,qualified.library,
    route,resolve_exact,backend,report]

theorem all_commands (p : Image ctx.pin.mir pg.cli)
    (validator : OriginalValidation.Image ctx.pin.mir)
    {x : Request} {input : RegexScalarCodec.QueryInput} {built : Prepared}
    (width : Observed.InRange x) (same : ctx.second = ctx.first)
    (source : Trust.Frontend.checked pg.pipeline.base.frontend ctx.cfg ctx.first x =
      some (input,built)) :
    ∃ out, OriginalValidation.Qualified ctx pg p.receiver.calls validator x input built out ∧
      (∀ viaCLI, run ctx pg p validator viaCLI x = some (.success out) ∧
        resolve p viaCLI ctx.route x =
          some (ReceiverRoute.expectedTrace viaCLI x,
            ⟨AuxRoute.expectedBackend,none,expectedMetadataCalls viaCLI x⟩)) := by
  obtain ⟨out,q⟩ := OriginalValidation.qualified validator (ReceiverRoute.calls_bound p.receiverBound)
    width same source
  refine ⟨out,q,fun viaCLI => ⟨?_,?_⟩⟩
  · rw [run_exact]
    cases viaCLI
    · exact q.library
    · exact q.cli
  · rw [ctx.accepted.1,resolve_exact]

end Execute

end RegexRel.SourceRelation.Checked.DispatchRoute
