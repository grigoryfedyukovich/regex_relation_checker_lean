module

public import RegexRel.SourceRelation.Checked.AnalysisCallerEntry
public import RegexRel.SourceRelation.Checked.ReceiverSelection

/-! Bind the direct and CLI receiver, request and return edge to the same
images. The route guard is evaluated before parsing the operands. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TextEntry

open SourceMatch
open RelationModel (Request)
open MatchRelG3RawNfa (NativeConfig)

structure ReturnCode where
  binary : Nat
  unary : Nat
  deriving DecidableEq, Repr

def ReturnCode.read (mir : String) : Option ReturnCode := do
  let rows := (Artifact.rows mir).toArray
  let [binary, unary] ← CallRoute.lines rows [
    (10687, "fn analyze_binary(_1: Query, _2: &str, _3: &str, _4: &Config) -> Result<report::Report, AnalyzeError> {"),
    (10702, "    bb§: {"),
    (10703, "        return;"),
    (10704, "    }"),
    (10705, "}"),
    (11157, "fn analyze_empty(_1: &str, _2: &Config) -> Result<report::Report, AnalyzeError> {"),
    (11170, "    bb§: {"),
    (11171, "        return;"),
    (11172, "    }"),
    (11173, "}")] | none
  return ⟨binary, unary⟩

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

structure Image (pg : CommandTrace.Program pin) where
  access : ReceiverSelection.Image pin.mir pg.cli
  entryGuard : AnalysisCallerEntry.Image pin.mir
  direct : ReturnCode
  returned : ReturnCode.read pin.mir = some direct
  returnExact : direct = ⟨1, 1⟩

def Image.dispatch (p : Image pg) : DispatchRoute.Image pin.mir pg.cli := p.access.dispatch

def Image.calls (p : Image pg) : CallRoute.Program := p.dispatch.receiver.calls

theorem calls_bound (p : Image pg) : CallRoute.decode pin.mir pg.cli = some p.calls :=
  ReceiverRoute.calls_bound p.dispatch.receiverBound

def load (pg : CommandTrace.Program pin) : Option (Image pg) := do
  let access ← ReceiverSelection.decode pin.mir pg.cli
  let entryGuard ← AnalysisCallerEntry.decode pin.mir
  match h : ReturnCode.read pin.mir with
  | none => none
  | some code =>
    if exactCode : code = ⟨1, 1⟩ then some ⟨access, entryGuard, code, h, exactCode⟩ else none

structure Selected where
  request : Request
  receiver : ReceiverRoute.Trace
  parseBlock : Nat

def expected (viaCLI : Bool) (x : Request) : Selected :=
  ⟨x, ReceiverRoute.expectedTrace viaCLI x, AnalysisCallerEntry.parseLabel x⟩

/-- Follow the request slots at the outer caller and the callee, with a
trait method and worker projection bound to the same request. -/
def select (p : Image pg) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (x : Request) : Option Selected := do
  guard (CallRoute.accepts p.calls route cfg)
  let forwarded ← if viaCLI then CallRoute.dispatch p.calls x else CallRoute.convenience p.calls x
  let .parse pc ← p.entryGuard.code.enter forwarded | none
  let input ← CallRoute.entry p.calls forwarded
  let trace ← DispatchRoute.express p.dispatch viaCLI route input
  guard (decide (trace.arguments = CallRoute.operands input))
  return ⟨input, trace, pc⟩

local instance (route : Route) (cfg : NativeConfig) : Decidable (route.admitted cfg) := by
  unfold Route.admitted
  infer_instance

theorem select_if (p : Image pg) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (x : Request) :
    select p route cfg viaCLI x =
      if route.admitted cfg then some (expected viaCLI x) else none := by
  have guards := CallRoute.accepts_iff (calls_bound p) route cfg
  by_cases good : route.admitted cfg
  · have accepted := guards.mpr good
    have chosen := good.1
    subst route
    simp only [select, good, ↓reduceIte, accepted, guard, pure, Bind.bind, Option.bind_some,
      CallRoute.dispatch_exact (calls_bound p), CallRoute.convenience_exact (calls_bound p),
      ite_self, AnalysisCallerEntry.selected, CallRoute.entry_exact (calls_bound p),
      DispatchRoute.express_exact]
    cases viaCLI <;> cases x <;> rfl
  · have rejected := Bool.eq_false_iff.mpr (fun h => good (guards.mp h))
    simp [select, rejected, good, guard]

theorem select_exact (p : Image pg) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (x : Request) (h : route.admitted cfg) :
    select p route cfg viaCLI x = some (expected viaCLI x) := by
  rw [select_if, ite_eq_left h]

theorem rejects_inner (p : Image pg) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (x : Request) (different : route.inner ≠ .automata) :
    select p route cfg viaCLI x = none := by
  rw [select_if]
  apply ite_eq_right
  intro h
  exact different (congrArg Route.inner h.1)

theorem rejects_orientation (p : Image pg) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (x : Request) (different : route.orientation ≠ .forward) :
    select p route cfg viaCLI x = none := by
  rw [select_if]
  apply ite_eq_right
  intro h
  exact different (congrArg Route.orientation h.1)

theorem rejects_zero (p : Image pg) (route : Route) (cfg : NativeConfig)
    (viaCLI : Bool) (x : Request) (zero : cfg.cap.toNat = 0) :
    select p route cfg viaCLI x = none := by
  rw [select_if]
  apply ite_eq_right
  intro h
  exact (Nat.ne_of_gt h.2.2) zero

def resume (p : Image pg) (viaCLI : Bool) (s : Selected) (out : AnalysisReturn) :
    Option AnalysisReturn :=
  if viaCLI then CallRoute.resume p.calls out else
    let pc := match s.request with
      | .empty _ => p.direct.unary
      | .pair .. => p.direct.binary
    if pc = 1 then some out else none

theorem resume_exact (p : Image pg) (viaCLI : Bool) (s : Selected) (out : AnalysisReturn) :
    resume p viaCLI s out = some out := by
  cases viaCLI with
  | true => exact CallRoute.resume_exact (calls_bound p) out
  | false =>
    unfold resume
    rw [p.returnExact]
    cases s.request <;> rfl

/-- Read the report accessor from the selected receiver. Both uses of the
selection field refer to the same fresh wrapper. -/
def report (p : Image pg) (s : Selected) :
    Option (DispatchRoute.MetadataTrace × ReceiverSelection.Result) := do
  let receiver := s.receiver.entry
  let fields ← p.dispatch.metadata.report p.dispatch.tables receiver
  let view ← ReceiverSelection.run p.access receiver 1 (.shared 0)
  guard (view.value == fields.selection)
  return (fields, view)

theorem report_exact (p : Image pg) (viaCLI : Bool) (x : Request) :
    report p (expected viaCLI x) =
      some (⟨AuxRoute.expectedBackend, none, DispatchRoute.expectedMetadataCalls viaCLI x⟩,
        ⟨none, ⟨none, .shared 0⟩,
          if viaCLI then [.acquire 4, .clone 2, .release 4] else []⟩) := by
  have h := DispatchRoute.report_exact p.dispatch viaCLI x
  have view :
      ReceiverSelection.run p.access (ReceiverRoute.expectedTrace viaCLI x).entry 1 (.shared 0) =
        some ⟨none, ⟨none, .shared 0⟩,
          if viaCLI then [.acquire 4, .clone 2, .release 4] else []⟩ := by
    cases viaCLI with
    | false => exact ReceiverSelection.default_no_cell p.access _ _ _
    | true => exact ReceiverSelection.clone_releases_shared_owner p.access _ 1 0 (by decide)
  unfold report expected
  simp only [h, view, Bind.bind, Option.bind_some]
  rfl

theorem captures (_p : Image pg) :
    pin.files.builtin.publicFiles.nfa.mir = pin.mir.toUTF8 ∧
    pin.files.builtin.publicFiles.cli = pg.cli.toUTF8 :=
  ⟨pin.same, pg.identical⟩

theorem rejects_mismatched_cli (pin : Canonical.Capture) (cli : String)
    (h : pin.files.builtin.publicFiles.cli ≠ cli.toUTF8) :
    CommandTrace.load pin cli = none := by
  unfold CommandTrace.load
  split
  · contradiction
  · rfl

end RegexRel.SourceRelation.Checked.TextEntry
