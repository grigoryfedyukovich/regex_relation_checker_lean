module

public import RegexRel.SourceMatch.Budget
public import RegexRel.SourceMatch.Nesting
public import RegexRel.SourceMatch.Size
public import RegexRel.RelationModel.Release

/-! Fix 04 parses *both* operands before counting the first graph.
The executable path short-circuits. Its specification puts all independently
computable failures in priority order, including a possible later timeout. -/
@[expose] public section
namespace RegexRel.SourceMatch.Guarded
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open RegexScalarCodec (QueryInput)
open RelationModel (Request)

inductive Label where
  | regex | left | right
  deriving DecidableEq, Repr

structure Sizes where
  left : Nat
  right : Option Nat
  deriving DecidableEq, Repr

inductive Reason where
  | size (reason : Size.Refusal)
  | timeout
  deriving DecidableEq, Repr

structure Refusal where
  label : Label
  reason : Reason
  sizes : Sizes
  deriving DecidableEq, Repr

inductive Issue where
  | parse (label : Label) (error : FrontendError)
  | build (refusal : Refusal)

structure BuildReport where
  label : Label
  sizes : Sizes
  code : String
  reply : RustNfaBackend.BackendReport

def reportOf (r : Refusal) : BuildReport :=
  let (code, status) := match r.reason with
    | .size .stateLimit => ("RR_BUILD_STATE_LIMIT", RustNfaBackend.Status.stateLimit)
    | .size .depthLimit => ("RR_BUILD_DEPTH_LIMIT", .stateLimit)
    | .timeout => ("RR_BUILD_TIMEOUT", .timeout)
  ⟨r.label, r.sizes, code, ⟨status, none, none, none, 0, 0⟩⟩

theorem refusal_report (r : Refusal) :
    (reportOf r).label = r.label ∧ (reportOf r).sizes = r.sizes ∧
    (reportOf r).reply.verdict = none ∧ (reportOf r).reply.witness = none ∧
    (reportOf r).reply.relation = none ∧ (reportOf r).reply.nodes = 0 ∧
    (reportOf r).reply.transitions = 0 ∧
    (reportOf r).reply.status = (if r.reason = .timeout then .timeout else .stateLimit) := by
  rcases r with ⟨l, (a|_), s⟩
  · cases a <;> simp [reportOf]
  · simp [reportOf]

def read (cfg : NativeConfig) : Request → Except Issue QueryInput
  | .empty t => match parse cfg t with
    | .error e => .error (.parse .regex e)
    | .ok a => .ok (.single (.source t a.expr))
  | .pair k l r => match parse cfg l with
    | .error e => .error (.parse .left e)
    | .ok a => match parse cfg r with
      | .error e => .error (.parse .right e)
      | .ok b => .ok (.paired k (.source l a.expr) (.source r b.expr))

def sizes (cfg : NativeConfig) : QueryInput → Except Refusal Sizes
  | .single a => match Size.required a.ast cfg.cap.toNat with
    | .error e => .error ⟨.regex, .size e, ⟨0, none⟩⟩
    | .ok n => .ok ⟨n, none⟩
  | .paired _ a b => match Size.required a.ast cfg.cap.toNat with
    | .error e => .error ⟨.left, .size e, ⟨0, none⟩⟩
    | .ok n => match Size.required b.ast cfg.cap.toNat with
      | .error e => .error ⟨.right, .size e, ⟨n, none⟩⟩
      | .ok m => .ok ⟨n, some m⟩

structure Ready where
  query : QueryInput
  counts : Sizes
  worker : NativeConfig

def prepare (cfg : NativeConfig) (x : Request) (ms : Nat) : Except Issue Ready :=
  match read cfg x with
  | .error e => .error e
  | .ok q => match sizes cfg q with
    | .error e => .error (.build e)
    | .ok s => match remaining cfg ms with
      | none => .error (.build ⟨if s.right.isSome then .right else .regex, .timeout, s⟩)
      | some worker => .ok ⟨q, s, worker⟩

theorem prepare_ok {cfg : NativeConfig} {x : Request} {ms : Nat} {p : Ready}
    (h : prepare cfg x ms = .ok p) :
    read cfg x = .ok p.query ∧ sizes cfg p.query = .ok p.counts ∧
    remaining cfg ms = some p.worker := by
  unfold prepare at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · cases h
        exact ⟨by assumption, by assumption, by assumption⟩

def parseIssue (l : Label) : Except FrontendError Parsed → Option Issue
  | .error e => some (.parse l e)
  | .ok _ => none

def count (cfg : NativeConfig) : Except FrontendError Parsed → Except Size.Refusal Nat
  | .ok a => Size.required a.expr cfg.cap.toNat
  | .error _ => .ok 0

def sizeIssue (l : Label) (n : Nat) : Except Size.Refusal Nat → Option Issue
  | .error e => some (.build ⟨l, .size e, ⟨n, none⟩⟩)
  | .ok _ => none

def amount : Except Size.Refusal Nat → Nat
  | .error _ => 0
  | .ok n => n

def order (cfg : NativeConfig) (x : Request) (ms : Nat) : List (Option Issue) :=
  let last := fun l s => if cfg.deadline.toNat ≤ ms then some (Issue.build ⟨l,.timeout,s⟩) else none
  match x with
  | .empty t =>
    let a := parse cfg t
    let n := count cfg a
    [parseIssue .regex a, sizeIssue .regex 0 n, last .regex ⟨amount n, none⟩]
  | .pair _ l r =>
    let a := parse cfg l
    let b := parse cfg r
    let n := count cfg a
    let m := count cfg b
    [parseIssue .left a, parseIssue .right b, sizeIssue .left 0 n, sizeIssue .right (amount n) m,
      last .right ⟨amount n, some (amount m)⟩]

def FirstOf (xs : List (Option Issue)) (r : Issue) : Prop := xs.findSome? id = some r

theorem refusal_first (cfg : NativeConfig) (x : Request) (ms : Nat) (r : Issue) :
    prepare cfg x ms = .error r ↔ FirstOf (order cfg x ms) r := by
  cases x with
  | empty t =>
    cases a : parse cfg t with
    | error e => simp [prepare,read,order,FirstOf,a,parseIssue]
    | ok p =>
      cases n : Size.required p.expr cfg.cap.toNat <;>
        by_cases late : cfg.deadline.toNat ≤ ms <;>
        simp [prepare,read,order,FirstOf,a,parseIssue,count,amount,sizes,RegexScalarCodec.Operand.ast,
          n,sizeIssue,remaining_exact,late]
  | pair k l t =>
    cases a : parse cfg l with
    | error e => simp [prepare,read,order,FirstOf,a,parseIssue]
    | ok p =>
      cases b : parse cfg t with
      | error e => simp [prepare,read,order,FirstOf,a,b,parseIssue]
      | ok q =>
        cases n : Size.required p.expr cfg.cap.toNat with
        | error e =>
          simp [prepare,read,order,FirstOf,a,b,parseIssue,count,sizes,RegexScalarCodec.Operand.ast,
            n,sizeIssue]
        | ok i =>
          cases m : Size.required q.expr cfg.cap.toNat <;>
            by_cases late : cfg.deadline.toNat ≤ ms <;>
            simp [prepare,read,order,FirstOf,a,b,parseIssue,count,amount,sizes,
              RegexScalarCodec.Operand.ast,n,m,sizeIssue,remaining_exact,late]

end RegexRel.SourceMatch.Guarded
