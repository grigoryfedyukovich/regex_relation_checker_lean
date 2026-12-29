import RegexRel.OneReader.ValueRawProgram
import RegexRel.OneReader.LinkedBodies

/-! Read the pinned declaration/header layout independently from the
executable block reader. The typed audit must compile to the exact same
checked code before it can return anything. Missing or duplicate local
declarations are rejected; types in MIR field projections are kept. -/
namespace RegexRel.OneReader.ValueMemory
open LinkedBodies (Capture)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

abbrev LocalLayout := List (Nat × String)

def localDecl (text : String) : Option (Nat × String) := do
  let text ← drop? "_" text
  let (num,rest) := digits text.toList
  let n ← nat? num
  let ':' :: ' ' :: ty := rest | none
  let ty := String.ofList ty
  guard (!ty.isEmpty)
  return (n,ty)

def localHeaderDecl (line : String) : Option (Option (Nat × String)) :=
  let line := line.trimAscii.toString
  if line.startsWith "let " then do
    let body ← drop? "let " line
    let body := (drop? "mut " body).getD body
    let body ← cut? ";" body
    return some (← localDecl body)
  else some none

/-- The compiler signatures on these routes identify the first input as
`_1`. Use the balanced MIR reader, not a comma split inside generics. -/
def signatureDecls (signature : String) : Option LocalLayout := do
  match signature.splitOn "(_1: " with
  | [_,suffix] =>
    let (inside,_) ← close 0 [] ("_1: " ++ suffix).toList
    (pieces 0 [] inside).mapM localDecl
  | [_] => if signature.startsWith "const " || (signature.splitOn "() -> ").length = 2 then some [] else none
  | _ => none

def captureLocalLayout (cap : Capture) (img : Array String) : Option LocalLayout := do
  guard (cap.check img)
  let args ← signatureDecls cap.signature
  let declarations ← (img.extract cap.first (cap.entry-1)).toList.mapM localHeaderDecl
  let all := args ++ declarations.filterMap id
  guard (all.map Prod.fst).Nodup
  return all

def LocalLayout.lookup (layout : LocalLayout) (slot : Nat) : Option String :=
  (layout.find? fun p => p.1 == slot).map Prod.snd

def typedAuditGate (cap : Capture) (img : Array String) (code : List Code) : Bool :=
  match captureLocalLayout cap img with
  | none => false
  | some layout => decide (compileTyped (LocalLayout.lookup layout) cap.text = some code)

def typedAudit (cap : Capture) (img : Array String) (code : List Code) (w : World)
    (fuel pc : Nat) (s : Store) : Option (Store × List BlockAccess) := do
  let layout ← captureLocalLayout cap img
  guard (compileTyped (LocalLayout.lookup layout) cap.text = some code)
  auditText (LocalLayout.lookup layout) w cap.text fuel pc s

theorem typedAudit_erased {cap img code} (gate : typedAuditGate cap img code = true)
    (w : World) (fuel pc : Nat) (s : Store) :
    (typedAudit cap img code w fuel pc s).map Prod.fst = run w code fuel pc s := by
  cases found : captureLocalLayout cap img with
  | none => simp [typedAuditGate,found] at gate
  | some layout =>
    have same : compileTyped (LocalLayout.lookup layout) cap.text = some code := by
      simpa [typedAuditGate,found] using gate
    simp only [typedAudit,found,Bind.bind,Option.bind_some,guard,same,↓reduceIte,Pure.pure]
    rw [auditText_erased,same]
    rfl

theorem typedAudit_bad {cap img code} (bad : typedAuditGate cap img code = false)
    (w : World) (fuel pc : Nat) (s : Store) : typedAudit cap img code w fuel pc s = none := by
  cases found : captureLocalLayout cap img with
  | none => simp [typedAudit,found,Bind.bind]
  | some layout =>
    have wrong : compileTyped (LocalLayout.lookup layout) cap.text ≠ some code := by
      simpa [typedAuditGate,found] using bad
    simp [typedAudit,found,Bind.bind,guard,wrong]

theorem typedAudit_exists {cap img code w fuel pc s out}
    (gate : typedAuditGate cap img code = true) (returned : run w code fuel pc s = some out) :
    ∃ accesses, typedAudit cap img code w fuel pc s = some (out,accesses) := by
  have proj := (typedAudit_erased gate w fuel pc s).trans returned
  cases audited : typedAudit cap img code w fuel pc s with
  | none => simp [audited] at proj
  | some result =>
    rcases result with ⟨v,accesses⟩
    have eq : v = out := by simpa [audited] using proj
    subst v
    exact ⟨accesses,rfl⟩

end RegexRel.OneReader.ValueMemory
