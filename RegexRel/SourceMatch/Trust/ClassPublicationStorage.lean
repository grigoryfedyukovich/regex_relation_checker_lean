module

public import RegexRel.SourceMatch.Trust.ClassUnionStorage

/-!
The final clip and complement create an empty result vector and append
accepted intervals. The AST receives that backing block. Thompson
compilation borrows the AST set and clones its initialized rows into a
separate transition payload. The clone charge follows the initialized
length, while the AST retains its amortized push capacity.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ClassPublicationStorage

open ClassUnionStorage (Buffer ready pushCapacity)
open PublicPin (pin29194 pin29550 pin30293 pin30460 pin30663 pin30701 pin52317)
open RustAstAdapter (CheckedSet Span Expr)
open RustNfaArena (Resources Nfa NfaWF interpret)
open MatchRelA3Charset (normalized_interval_count)

def bodies : List PublicPin.Body :=
  [pin29194,pin29550,pin30293,pin30460,pin30663,pin30701,pin52317]

def selected (rows : List String) : Option (List String) := do
  let read := fun (body : PublicPin.Body) (label : Nat) =>
    (ShorthandRoute.block (Artifact.rows (body.codeAt rows)) label).bind List.getLast?
  return [← read pin29194 0, ← read pin29550 3, ← read pin30293 0, ← read pin30293 12,
    ← read pin30460 0, ← read pin30460 16, ← read pin30460 22, ← read pin30663 3,
    ← read pin30701 3, ← read pin52317 13, ← read pin52317 14]

def operations : List String :=
  ["_2 = <Vec<Interval> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];",
   "_5 = Vec::<Interval>::with_capacity(move _6) -> [return: bb4, unwind unreachable];",
   "_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];",
   "_29 = Vec::<Interval>::push(move _30, move _31) -> [return: bb13, unwind unreachable];",
   "_3 = Vec::<Interval>::new() -> [return: bb1, unwind unreachable];",
   "_28 = Vec::<Interval>::push(move _29, move _30) -> [return: bb17, unwind unreachable];",
   "_45 = Vec::<Interval>::push(move _46, move _47) -> [return: bb3, unwind unreachable];",
   "_0 = CharSet::subtract(move _6, copy _1) -> [return: bb4, unwind unreachable];",
   "_0 = CharSet::intersect(copy _1, copy _3) -> [return: bb4, unwind unreachable];",
   "_15 = <CharSet as Clone>::clone(copy _11) -> [return: bb14, unwind unreachable];",
   "_14 = nfa::Builder::transition(copy _1, copy _12, copy _13, move _15) -> [return: bb15, unwind unreachable];"]

def decode (mir : String) : Bool :=
  let rows := Artifact.rows mir
  (selected rows == some operations) && bodies.all (·.check rows)

theorem decoded_operations {mir : String} (checked : decode mir = true) :
    selected (Artifact.rows mir) = some operations ∧
      ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir) := by
  simp only [decode,Bool.and_eq_true] at checked
  exact ⟨eq_of_beq checked.1, fun b member =>
    PublicPin.Body.check_iff.mp (List.all_eq_true.mp checked.2 b member)⟩

def published (rows : List Interval) : Buffer := ⟨rows,pushCapacity rows.length⟩

def transitionCopy (ast : Buffer) : Buffer := ⟨ast.rows,ast.rows.length⟩

def compilerBytes (rows : List Interval) : Nat :=
  (published rows).bytes + (transitionCopy (published rows)).bytes

theorem compiler_capacity (rows : List Interval) (shape : ready rows) :
    (published rows).valid ∧
      (transitionCopy (published rows)).valid ∧
      (transitionCopy (published rows)).rows = rows ∧
      compilerBytes rows ≤ 8 * (max 4 (2 * rows.length) + rows.length) ∧
      compilerBytes rows < 2^63 := by
  have capacity := ClassUnionStorage.push_capacity_bound rows.length
  have count := normalized_interval_count rows shape.1 shape.2
  refine ⟨ClassUnionStorage.push_capacity_covers _,Nat.le_refl _,rfl,?_,?_⟩
  · change 8 * pushCapacity rows.length + 8 * rows.length ≤ 8 * (max 4 (2 * rows.length) + rows.length)
    omega
  · change 8 * pushCapacity rows.length + 8 * rows.length < 2^63
    omega

theorem empty_transition_bytes :
    compilerBytes [] = 0 := rfl

theorem single_transition_bytes (row : Interval) :
    compilerBytes [row] = 40 := rfl

/-- The decoded compiler consumes the same interval rows as the parser
published. The interval payload accounting overlaps the borrowed AST
and the clone that becomes a transition. -/
theorem compiler_class {program : Compiler.Program} (decoded : Compiler.decode mir = some program)
    (rs : Resources) (label : CheckedSet) (span : Span)
    (shape : ready label.val)
    (admitted : RustNfaCompile.SourceAdmissible rs.wordMax (.charSet label span))
    (envelope : RustNfaCompile.BuildEnvelope rs [] (.charSet label span)) :
    ∃ output, Compiler.fromExpr program rs (.charSet label span) = some output ∧
      ∃ wf : NfaWF rs output,
        compilerBytes label.val < 2^63 ∧
        ∀ word, (interpret output wf).Accepts word ↔ word ∈ (Expr.charSet label span).denote := by
  obtain ⟨out, built, wf, _, _, exactLanguage⟩ :=
    Compiler.from_expr_contract decoded rs (.charSet label span) admitted envelope
  exact ⟨out,built,wf,(compiler_capacity _ shape).2.2.2.2,exactLanguage⟩

end RegexRel.SourceMatch.Trust.ClassPublicationStorage
