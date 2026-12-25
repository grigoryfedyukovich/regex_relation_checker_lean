module

public import RegexRel.SourceMatch.Trust.RepeatGuard10

/-!
Shared decoding for the interval loops. The projection keeps every block
outside the decoded sites, including the iterator and vector calls. At a
decoded site, the fixed loads identify the operands and the switch selects
an actual successor. The executable loop summaries use those successors.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.CharsetGraph12

open PublicPin (Block Body)
open RepeatGuard10 (Comparison comparison enclosed readSwitch)

structure Test where
  op : Comparison
  swapped : Bool
  zero : Nat
  nonzero : Nat
  deriving DecidableEq, Repr

def Test.target (t : Test) (x y : Nat) : Nat :=
  let b := if t.swapped then t.op.eval y x else t.op.eval x y
  if b then t.nonzero else t.zero

/-- Offsets are not executable. Check the method identity, number of blocks,
and the fixed plumbing of the entire subgraph independently of offsets. -/
def scaffold (expected actual : Body) (decoded : List Nat) : Bool :=
  actual.signature == expected.signature &&
  actual.occurrences == 1 &&
  actual.blocks.length == expected.blocks.length &&
  (expected.blocks.zipIdx.all fun (b, label) =>
    decoded.contains label || (actual.blocks[label]?.map (fun q => (q.statements, q.terminator)) ==
      some (b.statements, b.terminator)))

/-- Read a binary comparison in the last assignment of a block. The loads
before it bind the two operands to the values supplied by the caller.
The switch must read exactly the destination of that assignment. -/
def readTest (base actual : Body) (label dest : Nat) (left right : String) : Option Test := do
  let reference ← base.blocks[label]?
  let block ← actual.blocks[label]?
  guard (reference.statements.length == block.statements.length &&
    reference.statements.dropLast == block.statements.dropLast)
  let line ← block.statements.getLast?
  let expr ← enclosed line ("_" ++ toString dest ++ " = ") ";"
  let [name, rest] := expr.splitOn "(" | none
  let [args, ""] := rest.splitOn ")" | none
  let swapped ← if args == left ++ ", " ++ right then some false
    else if args == right ++ ", " ++ left then some true else none
  let branch ← readSwitch block.terminator dest
  let [(0, onZero)] := branch.cases | none
  return ⟨← comparison name, swapped, onZero, branch.default⟩

def bodyFor (expected : Body) (bodies : List Body) : Option Body := do
  let [body] := bodies.filter (·.signature == expected.signature) | none
  return body

theorem bodyFor_mem {expected body : Body} {bodies : List Body}
    (selected : bodyFor expected bodies = some body) : body ∈ bodies := by
  unfold bodyFor at selected
  generalize read : bodies.filter (·.signature == expected.signature) = found at selected
  cases found with
  | nil => simp at selected
  | cons head tail =>
    cases tail with
    | nil =>
      have same : head = body := Option.some.inj selected
      have member : head ∈ bodies.filter (·.signature == expected.signature) := by
        rw [read]
        simp
      exact same ▸ (List.mem_filter.mp member).1
    | cons next more => simp at selected

/-- Accept only the semantic graph whose loop simulation is proved. The
unchecked graph remains executable for directed counterexamples. -/
def certify {α : Type} [DecidableEq α] (reference : α) (decoded : Option α) :
    Option {p : α // p = reference} := do
  let p ← decoded
  if h : p = reference then some ⟨p, h⟩ else none

theorem certify_read {α : Type} [DecidableEq α] {reference : α} {decoded : Option α}
    {program : {p : α // p = reference}} (accepted : certify reference decoded = some program) :
    decoded = some program.val := by
  unfold certify at accepted
  cases decoded with
  | none => contradiction
  | some found =>
    simp only [Bind.bind, Option.bind_some] at accepted
    split at accepted
    · exact congrArg (Option.map Subtype.val) accepted
    · contradiction

end RegexRel.SourceMatch.Trust.CharsetGraph12
