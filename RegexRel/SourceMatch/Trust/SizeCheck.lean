module

public import RegexRel.SourceMatch.Trust.SizeMir10
public import RegexRel.SourceMatch.Trust.SizeRun10

/-! Admission covers the constructor preflight and its length check, the
entry depth, AST discriminants, concatenation/alternation seeds, zero-copy
skip, checked repeat arithmetic, checked loop accumulation and the final
cap comparison. The constant evaluator checks the defining CTFE body, where
the AST bound is calculated from the parser's group bound. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SizeCheck

open RustAstAdapter (Expr)
open MatchRelG3CliEndpoint (wordMax)

def astConstant (rows : List String) : Option Nat :=
  SizeMir10.depthBound rows

def initialDepth (rows : List String) : Option Nat := do
  let body ← Fix04.PublicPin.pinBodies.find? (·.first == 78330)
  let leader := "        _0 = count_states(copy _1, copy _2, const "
  let [line] := (Artifact.rows (body.codeAt rows)).filter (·.startsWith leader) | none
  let ["", rest] := line.splitOn leader | none
  let [depth, ""] := rest.splitOn "_usize) -> [return: bb1, unwind unreachable];" | none
  depth.toNat?

def starts : List Nat := [78205, 78221, 78330, 78344, 78758, 78776, 78789]

structure Program (rows : List String) where
  image : GuardMir.check rows starts = true
  maxDepth : Nat
  boundRead : astConstant rows = some maxDepth
  bound_eq : maxDepth = Size.maxAstDepth
  entryDepth : Nat
  entry : initialDepth rows = some entryDepth
  entry_one : entryDepth = 1
  mir : SizeMir10.Program
  mirCode : SizeMir10.decode Fix04.PublicPin.pinBodies = some mir
  mirAdmitted : mir.admits = true

theorem Program.bound {rows : List String} (p : Program rows) :
    astConstant rows = some Size.maxAstDepth :=
  p.bound_eq ▸ p.boundRead

theorem Program.admitted {rows : List String} (p : Program rows) :
    SizeMir10.admitImage rows Fix04.PublicPin.pinBodies = true := by
  change ((astConstant rows == some Size.maxAstDepth) &&
    (SizeMir10.decode Fix04.PublicPin.pinBodies).any SizeMir10.Program.admits) = true
  simp [p.bound, p.mirCode, p.mirAdmitted]

def decode (rows : List String) : Option (Program rows) :=
  if image : GuardMir.check rows starts = true then
    match readBound : astConstant rows, read : initialDepth rows,
        mirCode : SizeMir10.decode Fix04.PublicPin.pinBodies with
    | some maxDepth, some depth, some mir =>
      if bound : maxDepth = Size.maxAstDepth then
        if eq : depth = 1 then
          if valid : mir.admits = true then
            some ⟨image, maxDepth, readBound, bound, depth, read, eq, mir, mirCode, valid⟩
          else none
        else none
      else none
    | _, _, _ => none
  else none

theorem Program.mir_bound {rows : List String} (p : Program rows) :
    ∃ b, SizeMir10.select Fix04.PublicPin.pinBodies = some b ∧
      SizeMir10.decodeBodies b = some p.mir ∧
      PublicPin.Bound b.constructorEntry rows ∧ PublicPin.Bound b.constructor rows ∧
        PublicPin.Bound b.entry rows ∧ PublicPin.Bound b.count rows ∧
        PublicPin.Bound b.joints rows ∧ PublicPin.Bound b.terminal rows ∧
        PublicPin.Bound b.sum rows := by
  have bodyCode := p.mirCode
  cases h : SizeMir10.select Fix04.PublicPin.pinBodies with
  | none => simp [SizeMir10.decode, h] at bodyCode
  | some b =>
    have executed : SizeMir10.decodeBodies b = some p.mir := by
      simpa [SizeMir10.decode, h] using bodyCode
    refine ⟨b, rfl, executed, SizeMir10.pinned_bound p.image h ?_⟩
    exact fun _ mem => mem

theorem Program.flow_eq {rows : List String} (p : Program rows) :
    p.mir.flow = SizeRun10.canonical := by
  have valid := p.mirAdmitted
  simp only [SizeMir10.Program.admits, Bool.and_eq_true] at valid
  exact p.mir.flow.admits_canonical valid.2.2

theorem Program.mir_entry {rows : List String} (p : Program rows) :
    p.mir.initialDepth = p.entryDepth := by
  have valid := p.mirAdmitted
  simp only [SizeMir10.Program.admits, Bool.and_eq_true, beq_iff_eq] at valid
  exact valid.2.1.trans p.entry_one.symm

/-- Both overflow assertions for the child depth are successful on the
admitted continuation of the entry comparison. -/
theorem Program.depth_increments_fit {rows : List String} (p : Program rows) {depth : Nat}
    (within : p.mir.flow.depth.eval depth p.maxDepth = false) :
    p.mir.flow.repeatDepth.eval depth p.mir.flow.repeatOffset ≤ wordMax ∧
      p.mir.flow.sumDepth.eval depth p.mir.flow.sumOffset ≤ wordMax := by
  rw [p.flow_eq, p.bound_eq] at within
  have above : ¬ Size.maxAstDepth < depth := by
    simpa [SizeRun10.canonical, SizeRun10.Compare.eval] using within
  have fit := SizeRun10.depth_increment_fits (Nat.le_of_not_gt above)
  simpa [p.flow_eq, SizeRun10.canonical, SizeRun10.Binary.eval] using fit

def Program.run {rows : List String} (p : Program rows) (e : Expr) (cap : Nat) :
    Except Size.Refusal Nat :=
  SizeRun10.count p.mir.flow p.maxDepth (min cap wordMax) p.mir.initialDepth e

theorem Program.run_eq {rows : List String} (p : Program rows) (e : Expr) (cap : Nat) :
    p.run e cap = Size.required e cap := by
  rw [Program.run, p.flow_eq, p.bound_eq, p.mir_entry, p.entry_one, Size.required]
  exact SizeRun10.count_canonical (Nat.min_le_right ..) 1 e

/-- The constructor does not call the builder on a size refusal. On success
it tests the built vector length; a failing assertion has no normal return. -/
def Program.construct {rows : List String} (p : Program rows) {α : Type}
    (e : Expr) (cap : Nat) (build : Expr → α) (stateLength : α → Nat) :
    Option (Except Size.Refusal α) :=
  match p.run e cap with
  | .error reason => some (.error reason)
  | .ok expected =>
    let result := build e
    if p.mir.lengthCheck.eval (stateLength result) expected then some (.ok result) else none

theorem Program.construct_eq {rows : List String} (p : Program rows) {α : Type}
    (e : Expr) (cap : Nat) (build : Expr → α) (stateLength : α → Nat) :
    p.construct e cap build stateLength =
      match Size.required e cap with
      | .error reason => some (.error reason)
      | .ok expected => if stateLength (build e) = expected then some (.ok (build e)) else none := by
  have valid := p.mirAdmitted
  simp only [SizeMir10.Program.admits, Bool.and_eq_true, SizeRun10.Compare.observes_iff] at valid
  simp [Program.construct, p.run_eq, valid.1, SizeRun10.Compare.eval]

theorem Program.repeat_run_eq {rows : List String} (p : Program rows)
    (cap body copies joints : Nat) :
    SizeRun10.executeRepeat p.mir.flow cap body copies joints =
      Size.finish (min cap wordMax) (body * copies + joints + 2) := by
  rw [p.flow_eq]
  exact SizeRun10.repeat_canonical cap body copies joints

theorem Program.accepts_iff {rows : List String} (p : Program rows)
    (e : Expr) {cap n : Nat} (shallow : Size.astDepth e ≤ 388) (word : cap ≤ wordMax) :
    p.run e cap = .ok n ↔ n = RustNfaCompile.stateCost wordMax e ∧ n ≤ cap := by
  rw [p.run_eq]
  exact Size.required_exact shallow word

/-- The two closure bodies add joints and then the fixed terminal pair.
On a normal Rust word their three checked operations enforce the same
limit as the fused repeat branch in the recursive model. -/
theorem Program.repeat_arithmetic {rows : List String} (p : Program rows)
    (cap body copies joints : Nat) :
    (do
      let built ← Size.finish wordMax (body * copies)
      let joined ← Size.finish wordMax (built + joints)
      let total ← Size.finish wordMax (joined + 2)
      Size.finish cap total) =
    Size.finish (min cap wordMax) (body * copies + joints + 2) := by
  rw [← SizeRun10.repeat_steps, ← p.flow_eq]
  exact p.repeat_run_eq cap body copies joints

end RegexRel.SourceMatch.Trust.SizeCheck
