module

public import RegexRel.MatchRelC1NfaResourcePrefixes

@[expose] public section

namespace RegexRel.MatchRelC2Compile.Trace

open RustNfaArena (Arena Nfa Resources)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustNfaBuilderAtoms (Kind)
open RustAstAdapter (Expr CheckedSet)

/-- Each constructor records the arguments and resulting arena of one
successful primitive call in the chronological prefix. -/
inductive History (rs : Resources) : Arena → Type where
  | start : History rs []
  | state {before after : Arena} (prior : History rs before) (id : Nat)
      (ran : allocate rs before = some (id, after)) : History rs after
  | epsilon {before after : Arena} (prior : History rs before) (source target : Nat)
      (ran : appendEpsilon rs before source target = some after) : History rs after
  | transition {before after : Arena} (prior : History rs before) (source target : Nat)
      (label : CheckedSet) (ran : appendTransition rs before source target label = some after) :
      History rs after

def History.snapshots {rs : Resources} {arena : Arena} (h : History rs arena) : List Arena :=
  match h with
  | .start => [[]]
  | .state prior _ _ | .epsilon prior _ _ _ | .transition prior _ _ _ _ =>
    arena :: prior.snapshots

theorem History.certified {rs : Resources} {arena : Arena} (h : History rs arena) :
    MatchRelC1NfaResource.BuilderPrefix rs arena := by
  induction h with
  | start => exact .start
  | state _ _ ran ih => exact .state ih ran
  | epsilon _ _ _ ran ih => exact .epsilon ih ran
  | transition _ _ _ _ ran ih => exact .transition ih ran

theorem History.certifies_snapshots {rs : Resources} {arena : Arena} (h : History rs arena) :
    ∀ snapshot ∈ h.snapshots, MatchRelC1NfaResource.BuilderPrefix rs snapshot := by
  induction h with
  | start =>
    intro snapshot present
    simp [History.snapshots] at present
    subst snapshot
    exact .start
  | state prior id ran ih =>
    intro snapshot present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact .state prior.certified ran
    · exact ih _ earlier
  | epsilon prior source target ran ih =>
    intro snapshot present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact .epsilon prior.certified ran
    · exact ih _ earlier
  | transition prior source target label ran ih =>
    intro snapshot present
    rcases List.mem_cons.mp present with rfl | earlier
    · exact .transition prior.certified ran
    · exact ih _ earlier

structure Storage (rs : Resources) where
  arena : Arena
  history : History rs arena

def Storage.initial (rs : Resources) : Storage rs := ⟨[], .start⟩

structure Fragment (rs : Resources) where
  storage : Storage rs
  start : Nat
  accept : Nat

def Fragment.graph {rs : Resources} (fragment : Fragment rs) : Nfa :=
  ⟨fragment.storage.arena, fragment.start, fragment.accept⟩

structure Repeated (rs : Resources) where
  output : Fragment rs
  lastRequired : Option BuilderFragment

def Repeated.erase {rs : Resources} (r : Repeated rs) : RustNfaBuilderBoundedRepeat.RepeatOutput :=
  ⟨r.output.graph, r.lastRequired⟩

abbrev TracedBuilder := (rs : Resources) → Storage rs → Expr → Option (Fragment rs)

def state {rs : Resources} (s : Storage rs) : Option (Nat × Storage rs) :=
  match ran : allocate rs s.arena with
  | none => none
  | some (id, next) => some (id, ⟨next, s.history.state id ran⟩)

def epsilon {rs : Resources} (p : PrimitiveProgram) (s : Storage rs) (a b : Nat) :
    Option (Storage rs) :=
  match ran : p.epsilon rs s.arena a b with
  | none => none
  | some next => some ⟨next, s.history.epsilon (p.epsilonSource.select a b)
      (p.epsilonTarget.select a b) ran⟩

def transition {rs : Resources} (p : PrimitiveProgram) (s : Storage rs)
    (a b : Nat) (label : CheckedSet) : Option (Storage rs) :=
  match ran : p.label rs s.arena a b label with
  | none => none
  | some next => some ⟨next, s.history.transition (p.labelSource.select a b)
      (p.labelTarget.select a b) label ran⟩

def edge {rs : Resources} (e : Edge) (p : PrimitiveProgram) (slots : Ports) (s : Storage rs) :=
  epsilon p s (slots.select e.source) (slots.select e.target)

def atom {rs : Resources} (p : AtomProgram) (prim : PrimitiveProgram)
    (s : Storage rs) (kind : Kind) : Option (Fragment rs) := do
  let (a, first) ← state s
  let (b, pair) ← state first
  let source := p.edgeFrom.select a b
  let target := p.edgeTo.select a b
  let stored ← match kind with
    | .disconnected => some pair
    | .epsilon => epsilon prim pair source target
    | .label label => transition prim pair source target label
  return ⟨stored, p.start.select a b, p.finish.select a b⟩

def concatTail (p : ConcatProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) : Fragment rs → List Expr → Option (Fragment rs)
  | prior, [] => some prior
  | prior, child :: rest => do
    let fragment ← build rs prior.storage child
    let slots := Ports.of prior.graph (asFragment fragment.graph)
    let linked ← edge p.link prim slots fragment.storage
    concatTail p prim build rs ⟨linked, prior.start, slots.select p.endAfter⟩ rest

def concat (p : ConcatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    (build : TracedBuilder) (rs : Resources) (storage : Storage rs) : List Expr → Option (Fragment rs)
  | [] => atom empty prim storage .epsilon
  | first :: rest => do
    let leading ← build rs storage first
    concatTail p prim build rs leading rest

def altTail (p : AltProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) : Fragment rs → List Expr → Option (Fragment rs)
  | shared, [] => some shared
  | shared, child :: rest => do
    let fragment ← build rs shared.storage child
    let slots := Ports.of shared.graph (asFragment fragment.graph)
    let entered ← edge p.enter prim slots fragment.storage
    let linked ← edge p.leave prim slots entered
    altTail p prim build rs ⟨linked, shared.start, shared.accept⟩ rest

def alt (p : AltProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) (storage : Storage rs) (children : List Expr) : Option (Fragment rs) := do
  let (a, first) ← state storage
  let (b, pair) ← state first
  let result ← altTail p prim build rs ⟨pair, a, b⟩ children
  return ⟨result.storage, p.start.select a b, p.finish.select a b⟩

def required (p : RepeatProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) (body : Expr) :
    Nat → Fragment rs → Option BuilderFragment → Option (Repeated rs)
  | 0, prior, last => some ⟨prior, last⟩
  | n + 1, prior, _ => do
    let child ← build rs prior.storage body
    let current := asFragment child.graph
    let slots := Ports.of prior.graph current
    let wire ← edge p.mandatory prim slots child.storage
    required p prim build rs body n ⟨wire, prior.start, slots.select p.mandatoryEnd⟩ (some current)

def optionalStep (p : RepeatProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) (body : Expr) (prior : Fragment rs) : Option (Fragment rs) := do
  let (endpoint, appended) ← state prior.storage
  let child ← build rs appended body
  let slots := Ports.of prior.graph (asFragment child.graph) endpoint
  let skipped ← edge p.optionalSkip prim slots child.storage
  let entered ← edge p.optionalEnter prim slots skipped
  let left ← edge p.optionalLeave prim slots entered
  return ⟨left, prior.start, slots.select p.optionalEnd⟩

def optional (p : RepeatProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) (body : Expr) : Nat → Fragment rs → Option (Fragment rs)
  | 0, prior => some prior
  | n + 1, prior => do
    let next ← optionalStep p prim build rs body prior
    optional p prim build rs body n next

def unbounded (p : RepeatProgram) (prim : PrimitiveProgram) (build : TracedBuilder)
    (rs : Resources) (body : Expr) (prior : Repeated rs) : Option (Fragment rs) := do
  let previous := prior.output
  let (endpoint, appended) ← state previous.storage
  match prior.lastRequired with
  | some last =>
    let slots := Ports.of previous.graph last endpoint
    let ended ← edge p.plusExit prim slots appended
    let backed ← edge p.plusBack prim slots ended
    return ⟨backed, previous.start, slots.select p.finalEnd⟩
  | none =>
    let bodyCopy ← build rs appended body
    let slots := Ports.of previous.graph (asFragment bodyCopy.graph) endpoint
    let skipped ← edge p.starSkip prim slots bodyCopy.storage
    let entered ← edge p.starEnter prim slots skipped
    let ended ← edge p.starExit prim slots entered
    let backed ← edge p.starBack prim slots ended
    return ⟨backed, previous.start, slots.select p.finalEnd⟩

def runRepeat (p : RepeatProgram) (empty : AtomProgram) (prim : PrimitiveProgram)
    (build : TracedBuilder) (rs : Resources) (storage : Storage rs)
    (body : Expr) (minimum : Nat) (maximum : Option Nat) : Option (Fragment rs) := do
  let initial ← atom empty prim storage .epsilon
  let mandatory ← required p prim build rs body minimum initial none
  match maximum with
  | some upper => optional p prim build rs body (upper - minimum) mandatory.output
  | none => unbounded p prim build rs body mandatory

def node (p : BuilderProgram) (recur : TracedBuilder) (rs : Resources) (storage : Storage rs) :
    Expr → Option (Fragment rs)
  | .empty _ | .anchorStart _ | .anchorEnd _ => atom p.epsilon p.primitives storage .epsilon
  | .literal ch _ => atom p.literal p.primitives storage (.label (RustNfaBuilderAtoms.literalLabel ch))
  | .charSet label _ => atom p.charset p.primitives storage (.label label)
  | .concat parts _ => concat p.concat p.epsilon p.primitives recur rs storage parts
  | .alt branches _ => alt p.alt p.primitives recur rs storage branches
  | .repeat body minimum maximum _ =>
    runRepeat p.repetition p.epsilon p.primitives recur rs storage body minimum maximum

def build (p : BuilderProgram) : Nat → TracedBuilder
  | 0, _, _, _ => none
  | fuel + 1, rs, storage, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
        (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
        RustNfaArena.checkArena rs storage.arena = true ∧
        RustNfaCompile.BuildEnvelope rs storage.arena expr then
      node p (build p fuel) rs storage expr
    else none

def buildFrom (p : BuilderProgram) : TracedBuilder :=
  fun rs storage expr => build p (RustNfaCompile.plan rs.wordMax expr).depth rs storage expr

end RegexRel.MatchRelC2Compile.Trace
