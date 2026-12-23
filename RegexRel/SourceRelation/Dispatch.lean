module
public import RegexRel.SourceMatch.Fix04.Route

public import RegexRel.RelationModel.Endpoint
public import RegexRel.SourceMatch.Emit

@[expose] public section

/-!
The command tokens here are positional arguments *after* Clap and ordinary
file/option processing. The MIR certificate checks the discriminant, both
field projections, dereference order, backend and call continuation in run.
It makes no ABI claim about the implementation of Deref.
-/
namespace RegexRel.SourceRelation.Dispatch

open RelationModel (Request)
open SourceMatch
open SourceMatch.PublicPin (Block Body Bound)
open SourceMatch.Fix04 (runner)

def tokens : Request → List String
  | .empty t => ["empty",t]
  | .pair .overlap l r => ["overlap",l,r]
  | .pair .inclusion l r => ["includes",l,r]
  | .pair .equivalence l r => ["equivalent",l,r]

def read : List String → Option Request
  | [cmd,t] => if cmd == "empty" then some (.empty t) else none
  | [cmd,l,r] =>
    if cmd == "overlap" then some (.pair .overlap l r)
    else if cmd == "includes" then some (.pair .inclusion l r)
    else if cmd == "equivalent" then some (.pair .equivalence l r)
    else none
  | _ => none

theorem read_tokens (x : Request) : read (tokens x) = some x := by
  cases x with
  | empty => rfl
  | pair k => cases k <;> rfl

theorem read_exact (args : List String) (x : Request) :
    read args = some x ↔ args = tokens x := by
  refine ⟨?_, fun h => h.symm ▸ read_tokens x⟩
  intro h
  unfold read at h
  split at h
  · split at h
    next yes => simp only [beq_iff_eq] at yes; cases h; simp [tokens, yes]
    · contradiction
  · split at h
    next yes => simp only [beq_iff_eq] at yes; cases h; simp [tokens, yes]
    · split at h
      next yes => simp only [beq_iff_eq] at yes; cases h; simp [tokens, yes]
      · split at h
        next yes => simp only [beq_iff_eq] at yes; cases h; simp [tokens, yes]
        · contradiction
  · contradiction

theorem preserves_sides (k : RustSearchMachine.ProductQuery) {l r : String} (neq : l ≠ r) :
    read (tokens (.pair k l r)) ≠ some (.pair k r l) := by
  rw [read_tokens]
  intro h
  exact neq (Request.pair.inj (Option.some.inj h)).2.1

def tag : Request → Nat
  | .empty _ => 0
  | .pair .overlap .. => 2
  | .pair .inclusion .. => 3
  | .pair .equivalence .. => 4

abbrev Row := Nat × List String × String

/-- Each row includes the complete sequence of executable statements and
the terminating instruction. Field numbers distinguish left and right. -/
def expected (x : Request) : List Row :=
  (67, ["_98 = &_94;", "_97 = copy _98 as &dyn regexrel::RelationBackend (PointerCoercion(Unsize, Implicit));", "_103 = discriminant((*_47));"],
    "switchInt(move _103) -> [0: bb73, 1: bb72, 2: bb71, 3: bb70, 4: bb69, 5: bb68, 6: bb68, otherwise: bb5];") ::
  match x with
  | .empty _ => [
    (73, ["_104 = &(((*_47) as Empty).0: std::string::String);"],
    "_105 = <std::string::String as Deref>::deref(copy _104) -> [return: bb74, unwind unreachable];"),
    (74, ["_106 = &_2;"],
    "_102 = analyze_empty_with_backend(copy _105, copy _106, copy _97) -> [return: bb83, unwind unreachable];")]
  | .pair .overlap .. => [
    (71, ["_112 = &(((*_47) as Overlap).0: std::string::String);", "_113 = &(((*_47) as Overlap).1: std::string::String);", "_114 = Overlap;"],
    "_115 = <std::string::String as Deref>::deref(copy _112) -> [return: bb77, unwind unreachable];"),
    (77, [],
    "_116 = <std::string::String as Deref>::deref(copy _113) -> [return: bb78, unwind unreachable];"),
    (78, ["_117 = &_2;"],
    "_102 = analyze_binary_with_backend(move _114, copy _115, copy _116, copy _117, copy _97) -> [return: bb83, unwind unreachable];")]
  | .pair .inclusion .. => [
    (70, ["_118 = &(((*_47) as Includes).0: std::string::String);", "_119 = &(((*_47) as Includes).1: std::string::String);", "_120 = Includes;"],
    "_121 = <std::string::String as Deref>::deref(copy _118) -> [return: bb79, unwind unreachable];"),
    (79, [],
    "_122 = <std::string::String as Deref>::deref(copy _119) -> [return: bb80, unwind unreachable];"),
    (80, ["_123 = &_2;"],
    "_102 = analyze_binary_with_backend(move _120, copy _121, copy _122, copy _123, copy _97) -> [return: bb83, unwind unreachable];")]
  | .pair .equivalence .. => [
    (69, ["_124 = &(((*_47) as Equivalent).0: std::string::String);", "_125 = &(((*_47) as Equivalent).1: std::string::String);", "_126 = Equivalent;"],
    "_127 = <std::string::String as Deref>::deref(copy _124) -> [return: bb81, unwind unreachable];"),
    (81, [],
    "_128 = <std::string::String as Deref>::deref(copy _125) -> [return: bb82, unwind unreachable];"),
    (82, ["_129 = &_2;"],
    "_102 = analyze_binary_with_backend(move _126, copy _127, copy _128, copy _129, copy _97) -> [return: bb83, unwind unreachable];")]

def certify (b : Body) (x : Request) : Bool :=
  (expected x).all fun row =>
    match b.blocks[row.1]? with
    | none => false
    | some block => block.statements == row.2.1 && block.terminator == row.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checked (x : Request) : certify runner x = true := by
  cases x with
  | empty => change certify runner (.empty "") = true; decide +kernel
  | pair k =>
    cases k with
    | overlap => change certify runner (.pair .overlap "" "") = true; decide +kernel
    | inclusion => change certify runner (.pair .inclusion "" "") = true; decide +kernel
    | equivalence => change certify runner (.pair .equivalence "" "") = true; decide +kernel

theorem row_exact {b : Body} {x : Request} (ok : certify b x = true) {pc : Nat}
    {ops : List String} {term : String} (mem : (pc,ops,term) ∈ expected x) :
    b.blocks[pc]? = some ⟨ops,term⟩ := by
  have h := List.all_eq_true.mp ok _ mem
  change (match b.blocks[pc]? with
    | none => false
    | some block => block.statements == ops && block.terminator == term) = true at h
  cases slot : b.blocks[pc]? with
  | none => simp [slot] at h
  | some block =>
    cases block
    simp [slot] at h
    simp [h.1, h.2]

theorem pinned_dispatch {f : ProcessPin.Files} {p} (pin : Fix04.ProcessPin.load f = some p)
    {args : List String} {x : Request} (decoded : read args = some x) :
    args = tokens x ∧
    (∃ text : String, f.builtin.publicFiles.cli = text.toUTF8 ∧ Bound runner (Artifact.rows text)) ∧
    ∀ pc ops term, (pc,ops,term) ∈ expected x → runner.blocks[pc]? = some ⟨ops,term⟩ :=
  ⟨(read_exact _ _).mp decoded, Fix04.ProcessPin.run_bound pin,
    fun _ _ _ mem => row_exact (checked x) mem⟩

theorem rejects_edit {b : Body} {x : Request} {pc : Nat} {ops : List String} {term : String}
    (mem : (pc,ops,term) ∈ expected x) (changed : b.blocks[pc]? ≠ some ⟨ops,term⟩) :
    certify b x = false := by
  cases h : certify b x
  · rfl
  · exact False.elim (changed (row_exact h mem))

end RegexRel.SourceRelation.Dispatch
