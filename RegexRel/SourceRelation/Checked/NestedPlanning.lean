module

public import RegexRel.SourceRelation.Checked.NestedOperands
public import RegexRel.SourceRelation.Checked.FrameCommand

/-! Resource preparation and early diagnostics consume the very same
ordered parse. No second parse is used to rediscover a rejection. The
reservation is determined by the two source trees before construction. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.NestedPlanning

open SourceMatch SourceMatch.Trust
open BuilderDispatch (Memory)
open RegexAbsenceCertificate (Prepared)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open RelationModel (Request)
open JoinedCommand (base)
open QualifiedProcess (need allowed)
open ClockSites (Reading)

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
variable {pin : Canonical.Capture}

abbrev Parsed := Except FrontendFailure QueryInput

def automatic (im : FrameCommand.Image pin) (m : Memory) (p : JoinedCommand.Program pin)
    (io : Emit.Service) (l : SourceDelivery.Launch) (parsed : Parsed) :
    Option (QueryInput × Prepared × Nat) := do
  let .ok input := parsed | none
  let x := l.val.fields.request
  let rs := FrontendStorage.reserve input
  if FrontendStorage.static rs x input then
    let graph ← BlockCommand.build im.blocks m p.preparation rs input
    let cap := (base pin io l).cfg.cap.toNat
    let n := need NativeStorage.policy rs x input graph cap
    if allowed NativeStorage.policy rs x input graph cap n then some (input,graph,n) else none
  else none

theorem automatic_exact (im : FrameCommand.Image pin) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (io : Emit.Service) (l : SourceDelivery.Launch) :
    (NestedOperands.read im.frames p.preparation (base pin io l).cfg l.val.fields.request).bind
      (automatic im m p io l) =
      QualifiedProcess.automatic (base pin io l) p.process.command.pipeline NativeStorage.policy
        l.val.fields.request := by
  by_cases width : Observed.InRange l.val.fields.request
  · rw [NestedOperands.planning im.frames p.preparation p.process.command.pipeline.parser _ _ width]
    unfold QualifiedProcess.automatic
    have build : BlockCommand.build im.blocks m p.preparation =
        Frontend.build p.process.command.pipeline.base.frontend := by
      funext rs input
      rw [BlockCommand.build_exact im.blocks valid,TextPreparation.build_exact,Frontend.build_exact]
    unfold automatic
    rw [build]
    rfl
  · have no : ∀ rs q, FrontendStorage.static rs l.val.fields.request q = false :=
      fun _ _ => Bool.eq_false_iff.mpr (fun ok => width (FrontendStorage.inRange ok))
    unfold QualifiedProcess.automatic
    rcases NestedOperands.read im.frames p.preparation (base pin io l).cfg l.val.fields.request
      with _ | (_|q) <;>
      simp [automatic,Bind.bind,no,Option.bind] <;>
      split
    all_goals first | rfl | (rename_i a _; cases a <;> rfl)

def choose (im : FrameCommand.Image pin) (m : Memory) (p : JoinedCommand.Program pin)
    (io : Emit.Service) (l : SourceDelivery.Launch) (parsed : Parsed) :
    Option (QueryInput × Prepared) := do
  let (input,graph,_) ← automatic im m p io l parsed
  let ctx := base pin io l
  let cost := BudgetedOutput.work ctx NativeStorage.policy graph
  if BudgetedOutput.reserve ctx NativeStorage.policy l.val.fields.request input graph cost < 2^64 then
    some (input,graph)
  else none

def operands (im : FrameCommand.Image pin) (p : JoinedCommand.Program pin) (l : SourceDelivery.Launch) :=
  NestedOperands.read im.frames p.preparation l.val.cfg l.val.fields.request

def plan (im : FrameCommand.Image pin) (m : Memory) (p : JoinedCommand.Program pin)
    (io : Emit.Service) (l : SourceDelivery.Launch) : Option (QueryInput × Prepared) :=
  (operands im p l).bind (choose im m p io l)

theorem plan_exact (im : FrameCommand.Image pin) {m : Memory} (valid : m.Valid)
    (p : JoinedCommand.Program pin) (io : Emit.Service) (l : SourceDelivery.Launch) :
    plan im m p io l = JoinedCommand.plan p io l := by
  unfold plan JoinedCommand.plan BudgetedOutput.plan BudgetedOutput.choose
  rw [← automatic_exact im valid p io l]
  change (operands im p l).bind _ = ((operands im p l).bind _).bind _
  cases operands im p l <;> rfl

def failure (p : CanonicalFailures.Program pin) (l : SourceDelivery.Launch)
    (raw : List Reading) (parsed : Parsed) : Option FailureTrace.Plan := do
  guard (FailureTrace.wide l.val.fields.request)
  let .error reason := parsed | none
  let elapsed ← FailureTrace.read p.failure l.val.fields.options.json reason raw
  return ⟨l.val,reason,elapsed⟩

theorem failed_query (p : FailureTrace.Program pin) (cfg : NativeConfig) (x : Request)
    (width : Observed.InRange x) :
    FailureTrace.parse p cfg x = (match TextPreparation.readSource cfg x with | .error e => some e | .ok _ => none) := by
  cases x with
  | empty t =>
    rw [FailureTrace.parse,TextPreparation.readSource,ClassEscape.parse_exact _ _ _ width]
    cases Parse.run cfg t with
    | error e => exact FailureTrace.split_exact p .regex e
    | ok => rfl
  | pair k a b =>
    rw [FailureTrace.parse,TextPreparation.readSource,parsePair,
      ClassEscape.parse_exact _ _ _ width.1,ClassEscape.parse_exact _ _ _ width.2]
    cases Parse.run cfg a with
    | error e => exact FailureTrace.split_exact p .left e
    | ok =>
      cases Parse.run cfg b with
      | error e => exact FailureTrace.split_exact p .right e
      | ok => rfl

theorem operands_exact (im : FrameCommand.Image pin) (p : JoinedCommand.Program pin)
    (l : SourceDelivery.Launch) (width : Observed.InRange l.val.fields.request) :
    operands im p l = some (TextPreparation.readSource l.val.cfg l.val.fields.request) := by
  rw [operands,NestedOperands.read_exact _ _ _ _,TextPreparation.read_exact _ _ _ width]

theorem failure_exact (im : FrameCommand.Image pin) (p : JoinedCommand.Program pin)
    (l : SourceDelivery.Launch) (raw : List Reading) :
    (operands im p l).bind (failure p.process.failure l raw) =
      CanonicalFailures.frontend p.process.failure l raw := by
  by_cases width : Observed.InRange l.val.fields.request
  · rw [operands_exact im p l width,Option.bind_some,CanonicalFailures.frontend,
      failed_query _ _ _ width]
    unfold failure
    cases TextPreparation.readSource l.val.cfg l.val.fields.request <;>
      simp only [(FailureTrace.wide_iff _).mpr width,guard,ite_true,pure,Bind.bind,Option.bind]
  · have no : FailureTrace.wide l.val.fields.request = false :=
      Bool.eq_false_iff.mpr (fun ok => width ((FailureTrace.wide_iff _).mp ok))
    cases operands im p l <;>
      simp [CanonicalFailures.frontend,failure,no,guard,Bind.bind]

end RegexRel.SourceRelation.Checked.NestedPlanning
