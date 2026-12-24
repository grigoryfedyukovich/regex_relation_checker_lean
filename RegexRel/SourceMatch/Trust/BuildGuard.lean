module

public import RegexRel.SourceMatch.Refusal
public import RegexRel.SourceMatch.Trust.GuardMir
public import RegexRel.SourceMatch.Trust.BudgetMir10
public import RegexRel.SourceMatch.Trust.GuardAdmission10

/-! Admission of the three actual analyzer paths and their shared report
helpers. In the binary analyzer the two parse branches precede both size
guards, and the second size success precedes construction and the remaining
budget branch. The worker takes the reduced config and reports take the
original config. Backend name, version and orientation remain metadata
services even on a refusal that makes no search call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.BuildGuard

open MatchRelG3RawNfa (NativeConfig)

def starts : List Nat :=
  [15872, 16017, 73830, 74374, 75947, 76436, 76501, 78099]

def readCodes (rows : List String) : Option (String × String × String) := do
  let report ← Fix04.PublicPin.pinBodies.find? (·.first == 76501)
  let code := fun (lead tail : String) => do
    let [line] := (Artifact.rows (report.codeAt rows)).filter
      (fun line => line.startsWith lead && line.endsWith tail) | none
    let ["", rest] := line.splitOn lead | none
    let [id, ""] := rest.splitOn tail | none
    return id
  return (← code "        _10 = (const \"" "\", move _12);",
          ← code "        _10 = (const \"" "\", move _14);",
          ← code "        _10 = (const \"" "\", move _13);")

structure Program (rows : List String) : Type where
  semantic : GuardAdmission10.admit Fix04.PublicPin.pinBodies = true
  budget : BudgetMir10.Image rows
  bounds : RepeatGuard10.Program rows
  ids : String × String × String
  image : GuardMir.check rows starts = true
  codes : readCodes rows = some ids
  codes_eq : ids = ("RR_BUILD_STATE_LIMIT", "RR_BUILD_DEPTH_LIMIT", "RR_BUILD_TIMEOUT")

def decode (rows : List String) : Option (Program rows) :=
  GuardAdmission10.enter Fix04.PublicPin.pinBodies fun semantic =>
  if image : GuardMir.check rows starts = true then
    match read : readCodes rows with
    | none => none
    | some ids =>
      if eq : ids = ("RR_BUILD_STATE_LIMIT", "RR_BUILD_DEPTH_LIMIT", "RR_BUILD_TIMEOUT")
      then do
        let budget ← BudgetMir10.load rows
        let bounds ← RepeatGuard10.decode rows
        return ⟨semantic,budget,bounds,ids,image,read,eq⟩
      else none
  else none

theorem decode_rejected (rows : List String)
    (bad : GuardAdmission10.admit Fix04.PublicPin.pinBodies = false) : decode rows = none := by
  unfold decode
  exact GuardAdmission10.reject _ _ bad

/-- The as_millis return is supplied as a whole-millisecond count. Model
the complete normal return through the try_from/unwrap_or, compare, clone
and checked subtraction instructions. -/
def Program.remaining {rows : List String} (p : Program rows) (cfg : NativeConfig) (ms : Nat) :
    Option NativeConfig :=
  (BudgetMir10.exec p.budget.graph cfg ms).join

theorem Program.remaining_eq {rows : List String} (p : Program rows) (cfg : NativeConfig) (ms : Nat) :
    p.remaining cfg ms = Guarded.remaining cfg ms := by
  rw [Program.remaining, p.budget.correct]
  rfl

theorem Program.remaining_exact {rows : List String} (p : Program rows) (cfg : NativeConfig) (ms : Nat) :
    p.remaining cfg ms = if cfg.deadline.toNat ≤ ms then none
      else some {cfg with deadline := cfg.deadline - UInt64.ofNat ms} :=
  (p.remaining_eq cfg ms).trans (Guarded.remaining_exact cfg ms)

/-- Report fields written by the checked analyzer and refusal bodies.
The emitted label and sizes are supplied by the selected refusal edge. -/
def Program.report {rows : List String} (p : Program rows) (r : Guarded.Refusal) :
    Guarded.BuildReport :=
  let (state, depth, timeout) := p.ids
  let (code, status) := match r.reason with
    | .size .stateLimit => (state, RustNfaBackend.Status.stateLimit)
    | .size .depthLimit => (depth, .stateLimit)
    | .timeout => (timeout, .timeout)
  ⟨r.label, r.sizes, code, ⟨status, none, none, none, 0, 0⟩⟩

theorem Program.report_eq {rows : List String} (p : Program rows) (r : Guarded.Refusal) :
    p.report r = Guarded.reportOf r := by
  rw [Program.report, p.codes_eq]
  rcases r with ⟨label, reason, sizes⟩
  rcases reason with cause | _
  · cases cause <;> rfl
  · rfl

end RegexRel.SourceMatch.Trust.BuildGuard
