module

public import RegexRel.MatchRelC2CompileRootRefine

@[expose] public section

namespace RegexRel.MatchRelC2Compile

open RustNfaArena (Arena Nfa Resources)
open RustAstAdapter (Expr CheckedSet)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustNfaBuilderAtoms (Kind)
open RustNfaBuilderLists (Builder)
open RustNfaBuilderBoundedRepeat (RepeatOutput)

abbrev BuilderFragment := RustNfaBuilderBoundedRepeat.Fragment

inductive Argument where
  | first | second
  deriving DecidableEq, Repr

def Argument.select (which : Argument) (first second : Nat) : Nat :=
  match which with
  | .first => first
  | .second => second

structure PrimitiveProgram where
  epsilonSource : Argument
  epsilonTarget : Argument
  labelSource : Argument
  labelTarget : Argument
  deriving DecidableEq, Repr

def PrimitiveProgram.epsilon (p : PrimitiveProgram) (rs : Resources) (arena : Arena)
    (a b : Nat) : Option Arena :=
  appendEpsilon rs arena (p.epsilonSource.select a b) (p.epsilonTarget.select a b)

def PrimitiveProgram.label (p : PrimitiveProgram) (rs : Resources) (arena : Arena)
    (a b : Nat) (label : CheckedSet) : Option Arena :=
  appendTransition rs arena (p.labelSource.select a b) (p.labelTarget.select a b) label

structure AtomProgram where
  start : Argument
  finish : Argument
  edgeFrom : Argument
  edgeTo : Argument
  deriving DecidableEq, Repr

def AtomProgram.run (p : AtomProgram) (primitives : PrimitiveProgram) (rs : Resources)
    (arena : Arena) (kind : Kind) : Option Nfa := do
  let (a, first) ← allocate rs arena
  let (b, pair) ← allocate rs first
  let source := p.edgeFrom.select a b
  let target := p.edgeTo.select a b
  let stored ← match kind with
    | .disconnected => some pair
    | .epsilon => primitives.epsilon rs pair source target
    | .label label => primitives.label rs pair source target label
  return ⟨stored, p.start.select a b, p.finish.select a b⟩

theorem normal_atom_exact (rs : Resources) (arena : Arena) (kind : Kind) :
    AtomProgram.run ⟨.first, .second, .first, .second⟩ ⟨.first, .second, .first, .second⟩ rs arena kind =
      RustNfaBuilderAtoms.build rs arena kind := rfl

/-- Live endpoints available to an edge or fragment field read. -/
inductive Port where
  | parentStart | parentEnd | childStart | childEnd | fresh
  deriving DecidableEq, Repr

structure Ports where
  parentStart : Nat
  parentEnd : Nat
  childStart : Nat
  childEnd : Nat
  fresh : Nat

def Ports.select (slots : Ports) : Port → Nat
  | .parentStart => slots.parentStart
  | .parentEnd => slots.parentEnd
  | .childStart => slots.childStart
  | .childEnd => slots.childEnd
  | .fresh => slots.fresh

def Ports.of (prior : Nfa) (child : BuilderFragment) (fresh : Nat := 0) : Ports :=
  ⟨prior.start, prior.accept, child.entry, child.exit, fresh⟩

def asFragment (nfa : Nfa) : BuilderFragment := ⟨nfa.start, nfa.accept⟩

structure Edge where
  source : Port
  target : Port
  deriving DecidableEq, Repr

def Edge.run (edge : Edge) (primitives : PrimitiveProgram) (rs : Resources)
    (ports : Ports) (arena : Arena) : Option Arena :=
  primitives.epsilon rs arena (ports.select edge.source) (ports.select edge.target)

structure ConcatProgram where
  link : Edge
  endAfter : Port
  deriving DecidableEq, Repr

def ConcatProgram.tail (p : ConcatProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) : Nfa → List Expr → Option Nfa
  | prior, [] => some prior
  | prior, child :: rest => do
    let fragment ← build rs prior.states child
    let ports := Ports.of prior (asFragment fragment)
    let linked ← p.link.run primitives rs ports fragment.states
    p.tail primitives build rs ⟨linked, prior.start, ports.select p.endAfter⟩ rest

def ConcatProgram.run (p : ConcatProgram) (epsilon : AtomProgram)
    (primitives : PrimitiveProgram) (build : Builder) (rs : Resources) (arena : Arena) :
    List Expr → Option Nfa
  | [] => epsilon.run primitives rs arena .epsilon
  | first :: rest => do
    let leading ← build rs arena first
    p.tail primitives build rs leading rest

structure AltProgram where
  enter : Edge
  leave : Edge
  start : Argument
  finish : Argument
  deriving DecidableEq, Repr

def AltProgram.tail (p : AltProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) : Nfa → List Expr → Option Nfa
  | shared, [] => some shared
  | shared, child :: rest => do
    let fragment ← build rs shared.states child
    let ports := Ports.of shared (asFragment fragment)
    let entered ← p.enter.run primitives rs ports fragment.states
    let linked ← p.leave.run primitives rs ports entered
    p.tail primitives build rs ⟨linked, shared.start, shared.accept⟩ rest

def AltProgram.run (p : AltProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) (arena : Arena) (children : List Expr) : Option Nfa := do
  let (a, first) ← allocate rs arena
  let (b, pair) ← allocate rs first
  let result ← p.tail primitives build rs ⟨pair, a, b⟩ children
  return ⟨result.states, p.start.select a b, p.finish.select a b⟩

structure RepeatProgram where
  mandatory : Edge
  mandatoryEnd : Port
  optionalSkip : Edge
  optionalEnter : Edge
  optionalLeave : Edge
  optionalEnd : Port
  plusExit : Edge
  plusBack : Edge
  starSkip : Edge
  starEnter : Edge
  starExit : Edge
  starBack : Edge
  finalEnd : Port
  deriving DecidableEq, Repr

def RepeatProgram.required (p : RepeatProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) :
    Nat → Nfa → Option BuilderFragment → Option RepeatOutput
  | 0, prior, last => some ⟨prior, last⟩
  | n + 1, prior, _ => do
    let child ← build rs prior.states body
    let current := asFragment child
    let ports := Ports.of prior current
    let wire ← p.mandatory.run primitives rs ports child.states
    p.required primitives build rs body n ⟨wire, prior.start, ports.select p.mandatoryEnd⟩ (some current)

def RepeatProgram.optionalStep (p : RepeatProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) (prior : Nfa) : Option Nfa := do
  let (endpoint, appended) ← allocate rs prior.states
  let child ← build rs appended body
  let ports := Ports.of prior (asFragment child) endpoint
  let skipped ← p.optionalSkip.run primitives rs ports child.states
  let entered ← p.optionalEnter.run primitives rs ports skipped
  let left ← p.optionalLeave.run primitives rs ports entered
  return ⟨left, prior.start, ports.select p.optionalEnd⟩

def RepeatProgram.optional (p : RepeatProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) : Nat → Nfa → Option Nfa
  | 0, prior => some prior
  | n + 1, prior => do
    let next ← p.optionalStep primitives build rs body prior
    p.optional primitives build rs body n next

def RepeatProgram.unbounded (p : RepeatProgram) (primitives : PrimitiveProgram) (build : Builder)
    (rs : Resources) (body : Expr) (prior : RepeatOutput) : Option Nfa := do
  let previous := prior.output
  let (endpoint, appended) ← allocate rs previous.states
  match prior.lastRequired with
  | some last =>
    let ports := Ports.of previous last endpoint
    let ended ← p.plusExit.run primitives rs ports appended
    let backed ← p.plusBack.run primitives rs ports ended
    return ⟨backed, previous.start, ports.select p.finalEnd⟩
  | none =>
    let bodyCopy ← build rs appended body
    let ports := Ports.of previous (asFragment bodyCopy) endpoint
    let skipped ← p.starSkip.run primitives rs ports bodyCopy.states
    let entered ← p.starEnter.run primitives rs ports skipped
    let ended ← p.starExit.run primitives rs ports entered
    let backed ← p.starBack.run primitives rs ports ended
    return ⟨backed, previous.start, ports.select p.finalEnd⟩

/-- Both ranges have unit stride. An inverted optional range is empty,
as it is for Range<usize>; model preflight supplies the admitted ordering. -/
def RepeatProgram.run (p : RepeatProgram) (epsilon : AtomProgram)
    (primitives : PrimitiveProgram) (build : Builder) (rs : Resources) (arena : Arena)
    (body : Expr) (minimum : Nat) (maximum : Option Nat) : Option Nfa := do
  let initial ← epsilon.run primitives rs arena .epsilon
  let mandatory ← p.required primitives build rs body minimum initial none
  match maximum with
  | some upper => p.optional primitives build rs body (upper - minimum) mandatory.output
  | none => p.unbounded primitives build rs body mandatory

structure BuilderProgram where
  primitives : PrimitiveProgram
  epsilon : AtomProgram
  literal : AtomProgram
  charset : AtomProgram
  concat : ConcatProgram
  alt : AltProgram
  repetition : RepeatProgram
  deriving DecidableEq, Repr

def BuilderProgram.node (p : BuilderProgram) (recur : Builder)
    (rs : Resources) (arena : Arena) : Expr → Option Nfa
  | .empty _ | .anchorStart _ | .anchorEnd _ => p.epsilon.run p.primitives rs arena .epsilon
  | .literal ch _ =>
    p.literal.run p.primitives rs arena (.label (RustNfaBuilderAtoms.literalLabel ch))
  | .charSet label _ => p.charset.run p.primitives rs arena (.label label)
  | .concat parts _ => p.concat.run p.epsilon p.primitives recur rs arena parts
  | .alt branches _ => p.alt.run p.primitives recur rs arena branches
  | .repeat body minimum maximum _ => p.repetition.run p.epsilon p.primitives recur rs arena body minimum maximum

/-- The checks and decreasing syntax budget are the admitted model's
resource envelope. The executable operator plans supply the actual route. -/
def BuilderProgram.build (p : BuilderProgram) : Nat → Builder
  | 0, _, _, _ => none
  | fuel + 1, rs, arena, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
        (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
        RustNfaArena.checkArena rs arena = true ∧ RustNfaCompile.BuildEnvelope rs arena expr then
      p.node (p.build fuel) rs arena expr
    else none

def BuilderProgram.buildFrom (p : BuilderProgram) : Builder :=
  fun rs arena expr => p.build (RustNfaCompile.plan rs.wordMax expr).depth rs arena expr

end RegexRel.MatchRelC2Compile
