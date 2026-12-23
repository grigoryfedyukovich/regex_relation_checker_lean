module

public import RegexRel.SourceMatch.SizeCount
public import RegexRel.SourceMatch.Trust.GuardMir

/-! Admission covers the constructor preflight and its length check, the
entry depth, AST discriminants, concatenation/alternation seeds, zero-copy
skip, checked repeat arithmetic, checked loop accumulation and the final
cap comparison. The constant evaluator checks the defining CTFE body, where
the AST bound is calculated from the parser's group bound. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SizeCheck

open RustAstAdapter (Expr)
open MatchRelG3CliEndpoint (wordMax)

def astConstantBody : String := r###"const MAX_AST_DEPTH: usize = {
    let mut _0: usize;
    let mut _1: usize;
    let mut _2: usize;
    let mut _3: (usize, bool);
    let mut _4: (usize, bool);
    let mut _5: (usize, bool);
    bb0: {
        StorageLive(_1);
        StorageLive(_2);
        _3 = AddWithOverflow(const parser::MAX_GROUP_DEPTH, const 1_usize);
        assert(!move (_3.1: bool), "attempt to compute `{} + {}`, which would overflow", const parser::MAX_GROUP_DEPTH, const 1_usize) -> [success: bb1, unwind: bb4];
    }
    bb1: {
        _2 = move (_3.0: usize);
        _4 = MulWithOverflow(const 3_usize, copy _2);
        assert(!move (_4.1: bool), "attempt to compute `{} * {}`, which would overflow", const 3_usize, move _2) -> [success: bb2, unwind: bb4];
    }
    bb2: {
        _1 = move (_4.0: usize);
        StorageDead(_2);
        _5 = AddWithOverflow(copy _1, const 1_usize);
        assert(!move (_5.1: bool), "attempt to compute `{} + {}`, which would overflow", move _1, const 1_usize) -> [success: bb3, unwind: bb4];
    }
    bb3: {
        _0 = move (_5.0: usize);
        StorageDead(_1);
        return;
    }
    bb4 (cleanup): {
        resume;
    }
}
"###

def astConstant (rows : List String) : Option Nat := do
  let header := "const MAX_AST_DEPTH: usize = {"
  let [entry] := rows.filter (·.startsWith "const MAX_AST_DEPTH:") | none
  let (body, _) ← Artifact.readBody header (rows.dropWhile (· != entry))
  guard (body == astConstantBody)
  let groups ← GuardMir.depthConstant rows
  return 3 * (groups + 1) + 1

def initialDepth (rows : List String) : Option Nat := do
  let body ← Fix04.PublicPin.pinBodies.find? (·.first == 78330)
  let leader := "        _0 = count_states(copy _1, copy _2, const "
  let [line] := (Artifact.rows (body.codeAt rows)).filter (·.startsWith leader) | none
  let ["", rest] := line.splitOn leader | none
  let [depth, ""] := rest.splitOn "_usize) -> [return: bb1, unwind unreachable];" | none
  depth.toNat?

structure Program (rows : List String) where
  image : GuardMir.check rows [78205, 78221, 78330, 78344, 78758, 78776, 78789] = true
  bound : astConstant rows = some Size.maxAstDepth
  entryDepth : Nat
  entry : initialDepth rows = some entryDepth
  entry_one : entryDepth = 1

def decode (rows : List String) : Option (Program rows) :=
  if image : GuardMir.check rows [78205, 78221, 78330, 78344, 78758, 78776, 78789] = true then
    if bound : astConstant rows = some Size.maxAstDepth then
      match read : initialDepth rows with
      | none => none
      | some depth =>
        if eq : depth = 1 then some ⟨image, bound, depth, read, eq⟩ else none
    else none
  else none

def Program.run {rows : List String} (p : Program rows) (e : Expr) (cap : Nat) :
    Except Size.Refusal Nat :=
  Size.countStates (min cap wordMax) p.entryDepth e

theorem Program.run_eq {rows : List String} (p : Program rows) (e : Expr) (cap : Nat) :
    p.run e cap = Size.required e cap := by
  simp [Program.run, Size.required, p.entry_one]

theorem Program.accepts_iff {rows : List String} (p : Program rows)
    (e : Expr) {cap n : Nat} (shallow : Size.astDepth e ≤ 388) (word : cap ≤ wordMax) :
    p.run e cap = .ok n ↔ n = RustNfaCompile.stateCost wordMax e ∧ n ≤ cap := by
  rw [p.run_eq]
  exact Size.required_exact shallow word

/-- The two closure bodies add joints and then the fixed terminal pair.
On a normal Rust word their three checked operations enforce the same
limit as the fused repeat branch in the recursive model. -/
theorem Program.repeat_arithmetic {rows : List String} (_ : Program rows)
    (cap body copies joints : Nat) :
    (do
      let built ← Size.finish wordMax (body * copies)
      let joined ← Size.finish wordMax (built + joints)
      let total ← Size.finish wordMax (joined + 2)
      Size.finish cap total) =
    Size.finish (min cap wordMax) (body * copies + joints + 2) :=
  Size.repeat_checked cap body copies joints

end RegexRel.SourceMatch.Trust.SizeCheck
