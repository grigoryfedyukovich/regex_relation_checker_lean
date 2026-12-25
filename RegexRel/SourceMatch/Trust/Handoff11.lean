module

public import RegexRel.SourceMatch.Trust.BudgetGate11
public import RegexRel.SourceMatch.Trust.GuardProgram

/-! Observe the control transfer before interpreting a backend. Compare
it with the order used by Match42.Decision and Relation42.prepare. A
validator can neither remove a prior call nor create an earlier failure. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Handoff11

open BudgetRun11 BudgetCode11
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RegexScalarCodec (QueryInput Operand)
open RustSearchMachine (ProductQuery)
open RelationModel (Request)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- Resume the caller with the values returned by its decoded guards.
An unexecutable parse or budget operation does not become a refusal. -/
def evaluate {rows : List String} (guards : GuardProgram rows)
    (svc : Services G) (budget : BudgetMir10.Graph) : Motion G → Option (Result G)
  | .final r => r
  | .parse cfg text next =>
    match guards.scan.parseData cfg text with
    | none => none
    | some parsed => evaluate guards svc budget (next parsed)
  | .count expr cap next => evaluate guards svc budget (next (guards.size.run expr cap))
  | .remaining cfg ns next =>
    match BudgetMir10.exec budget cfg (millis ns) with
    | none => none
    | some worker => evaluate guards svc budget (next worker)
  | .validate call next => evaluate guards svc budget (next (svc.validate call))

theorem evaluate_eq {rows : List String} (guards : GuardProgram rows)
    (svc : Services G) (budget : BudgetMir10.Graph) (step : Motion G) :
    evaluate guards svc budget step = step.evaluate svc budget := by
  induction step with
  | final r => rfl
  | parse cfg text next ih =>
    rw [evaluate, guards.scan.parseData_eq, Motion.evaluate]
    exact ih _
  | count expr cap next ih =>
    rw [evaluate, guards.size.run_eq, Motion.evaluate]
    exact ih _
  | remaining cfg ns next ih =>
    rw [evaluate, Motion.evaluate]
    cases BudgetMir10.exec budget cfg (millis ns) with
    | none => rfl
    | some worker => exact ih _
  | validate call next ih =>
    rw [evaluate, Motion.evaluate]
    exact ih _

def execute {rows capture : List String} (guards : GuardProgram rows)
    (i : BudgetGate11.Image capture) (svc : Services G) (cfg : NativeConfig)
    (receiver : Nat) (ticks : Ticks) (args : Args) : Option (Result G) :=
  let code := (i.caller args.route).graph
  evaluate guards svc i.clocks.graph
    (BudgetRun11.run svc code code.length 0 (initial cfg receiver ticks args))

theorem execute_exact {rows capture : List String} (guards : GuardProgram rows)
    (i : BudgetGate11.Image capture) (svc : Services G) (cfg : NativeConfig)
    (receiver : Nat) (ticks : Ticks) (args : Args) :
    execute guards i svc cfg receiver ticks args = some (model svc cfg receiver ticks args) := by
  simp only [execute, evaluate_eq]
  exact i.correct svc cfg receiver ticks args

inductive View (G : Type) where
  | syntax (error : FrontendError)
  | unsupported (side : String) (error : FrontendError)
  | refusal (r : Guarded.Refusal)
  | search (args : BackendCall G)
  | invalid

def firstCall : List (BudgetRun11.Event G) → Option (BackendCall G)
  | [] => none
  | .backend args :: _ => some args
  | _ :: es => firstCall es

def observe (result : Result G) : View G :=
  match firstCall result.events with
  | some args => .search args
  | none =>
    match result.result with
    | .error (.parse e) => .syntax e
    | .ok (.unsupported _ side e) => .unsupported side e
    | .ok (.refusal _ r) => .refusal r
    | _ => .invalid

def sideName : Guarded.Label → String
  | .left => "left"
  | .right => "right"
  | .regex => "regex"

def failure : Guarded.Issue → View G
  | .parse label e => if e.kind = .unsupported then .unsupported (sideName label) e else .syntax e
  | .build r => .refusal r

def query : ProductQuery → Query
  | .overlap => .overlap
  | .inclusion => .includes
  | .equivalence => .equivalent

def arguments (req : Request) (subject : Option String) : Args :=
  match req, subject with
  | .empty text, none => .empty text
  | .empty text, some s => .fullMatch text s
  | .pair k l r, _ => .binary (query k) l r

def backend (svc : Services G) (receiver : Nat) (subject : Option String)
    (ready : Guarded.Ready) : BackendCall G :=
  let exprs := ready.query.operands.map Operand.ast
  let graphs := exprs.map svc.compile
  match ready.query, subject with
  | .single _, none => ⟨.empty,.empty,receiver,exprs,graphs,none,ready.worker⟩
  | .single _, some s => ⟨.fullMatch,.fullMatch,receiver,exprs,graphs,some s,ready.worker⟩
  | .paired k _ _, _ => ⟨.binary,query k,receiver,exprs,graphs,none,ready.worker⟩

def target (svc : Services G) (receiver : Nat) (subject : Option String) :
    Except Guarded.Issue Guarded.Ready → View G
  | .error issue => failure issue
  | .ok ready => .search (backend svc receiver subject ready)

theorem early (t : Ticks) (q : Query) (side : Guarded.Label) (cfg : NativeConfig)
    (receiver : Nat) (e : FrontendError) :
    observe (parsedFailure t q (sideName side) cfg receiver e : Result G) =
      failure (.parse side e) := by
  unfold parsedFailure failure
  by_cases h : e.kind = .unsupported <;> simp only [h, ite_true, ite_false] <;> rfl

private theorem single (svc : Services G) (cfg : NativeConfig) (id : Nat) (t : Ticks)
    (pat : String) (subj : Option String) :
    observe (model svc cfg id t (arguments (.empty pat) subj)) =
      target svc id subj (Guarded.prepare cfg (.empty pat) (millis t.building)) := by
  cases p : Guarded.parse cfg pat with
  | error e =>
    cases subj <;>
      simp only [arguments, model, one, Guarded.prepare, Guarded.read, p, target] <;>
      exact early t _ .regex cfg id e
  | ok a =>
    cases n : Size.required a.expr cfg.cap.toNat with
    | error reason =>
      cases subj <;> simp only [arguments, model, one, Guarded.prepare, Guarded.read, p,
        Guarded.sizes, Operand.ast, n] <;> rfl
    | ok count =>
      cases subj <;> cases b : Guarded.remaining cfg (millis t.building) <;>
        simp only [arguments, model, one, Guarded.prepare, Guarded.read, p,
          Guarded.sizes, Operand.ast, n, afterBuild, b] <;> rfl

private theorem binary (svc : Services G) (cfg : NativeConfig) (id : Nat) (t : Ticks)
    (k : ProductQuery) (l r : String) (subj : Option String) :
    observe (model svc cfg id t (arguments (.pair k l r) subj)) =
      target svc id subj (Guarded.prepare cfg (.pair k l r) (millis t.building)) := by
  cases p : Guarded.parse cfg l with
  | error e =>
    cases k <;> simp only [arguments, query, model, pair, Guarded.prepare, Guarded.read, p, target] <;>
      exact early t _ .left cfg id e
  | ok a =>
    cases q : Guarded.parse cfg r with
    | error e =>
      cases k <;> simp only [arguments, query, model, pair, Guarded.prepare, Guarded.read, p, q, target] <;>
        exact early t _ .right cfg id e
    | ok b =>
      cases n : Size.required a.expr cfg.cap.toNat with
      | error reason =>
        cases k <;> simp only [arguments, query, model, pair, Guarded.prepare, Guarded.read, p, q,
          Guarded.sizes, Operand.ast, n] <;> rfl
      | ok left =>
        cases m : Size.required b.expr cfg.cap.toNat with
        | error reason =>
          cases k <;> simp only [arguments, query, model, pair, Guarded.prepare, Guarded.read, p, q,
            Guarded.sizes, Operand.ast, n, m] <;> rfl
        | ok right =>
          cases k <;> cases budget : Guarded.remaining cfg (millis t.building) <;>
            simp only [arguments, query, model, pair, Guarded.prepare, Guarded.read, p, q,
              Guarded.sizes, Operand.ast, n, m, afterBuild, budget] <;> rfl

/-- Match uses the unary preparation with a subject. The relation commands
supply no subject. Neither parsed operands nor an elapsed duration are inputs. -/
theorem model_target (svc : Services G) (cfg : NativeConfig) (receiver : Nat)
    (t : Ticks) (req : Request) (subject : Option String) :
    observe (model svc cfg receiver t (arguments req subject)) =
      target svc receiver subject (Guarded.prepare cfg req (millis t.building)) := by
  cases req with
  | empty pat => exact single svc cfg receiver t pat subject
  | pair k l r => exact binary svc cfg receiver t k l r subject

end RegexRel.SourceMatch.Trust.Handoff11
