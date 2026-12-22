module

public import RegexRel.SourceMatch.Trust.ParserCleanup

/-! The generated State initializer and the Thompson builder's state and
publication frames. An empty vector is live even when its payload is empty.
The published NFA owns the same rows that came out of the recursive builder.
List initialization and append are the logical Vec services used at these cuts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ArenaOwnership

open RustAstAdapter (Expr CheckedSet)
open RustNfaArena (Nfa Arena State Transition Resources checkArena)
open RustNfaBuilderLists (Builder)
open RustNfaBuilderPrimitives (allocate)
open MatchRelG3RawNfa (NativeConfig)
open RustParserAnchors (eraseAnchors)
open MatchRelG3Lift (Wire)
open Artifact (rows)

inductive Transfer where
  | move
  | copy
  deriving DecidableEq, Repr

def readTransfer (text expected : String) : Option Transfer :=
  if text == "move " ++ expected then some .move
  else if text == "copy " ++ expected then some .copy
  else none

structure Program where
  epsilon : Transfer
  transitions : Transfer
  push : Transfer
  builder : Transfer
  field : Transfer
  publish : Transfer
  entry : Compiler.Endpoint
  exit : Compiler.Endpoint
  deriving DecidableEq

def canonical : Program := ⟨.move,.move,.move,.move,.move,.move,.entry,.exit⟩

def readStateFields (body : List String) : Option (Transfer × Transfer) := do
  let block ← Compiler.dropOpening "        _0 = State { epsilon: " (← Compiler.blockAt body 2)
  let [eps,rest] := block.splitOn ", transitions: " | none
  let [edges,""] := rest.splitOn " };\n        return;\n" | none
  return (← readTransfer eps "_1", ← readTransfer edges "_2")

def candidate (mir : String) : Option Program := do
  let image := rows mir
  let defaultBody ← (ConstructorRoute.exceptBlocks Compiler.defaultStateSites [2]).capture image
  let stateBody ← (ConstructorRoute.exceptBlocks Compiler.stateSites [2]).capture image
  let fromBody ← (ConstructorRoute.exceptBlocks Compiler.fromExprSites [1]).capture image
  let (eps,edges) ← readStateFields defaultBody
  let push ← Compiler.dropOpening "        _3 = Vec::<State>::push(move _4, "
    (← Compiler.blockAt stateBody 2)
  let [push,""] := push.splitOn ") -> [return: bb3, unwind unreachable];\n" | none
  let new ← Compiler.dropOpening "        _2 = nfa::Builder { states: " (← Compiler.blockAt fromBody 1)
  let [intoBuilder,""] := new.splitOn
    " };\n        _5 = &mut _2;\n        _4 = nfa::Builder::build(move _5, copy _1) -> [return: bb2, unwind unreachable];\n" | none
  let ret ← Compiler.dropOpening "        _6 = " (← Compiler.blockAt fromBody 2)
  let [field,rest] := ret.splitOn " (_2.0: std::vec::Vec<nfa::State>);\n        _7 = copy (_4." | none
  let [entry,rest] := rest.splitOn ": usize);\n        _8 = copy (_4." | none
  let [exit,rest] := rest.splitOn ": usize);\n        _0 = Nfa { states: " | none
  let [publish,""] := rest.splitOn ", start: move _7, accept: move _8 };\n        return;\n" | none
  return ⟨eps,edges,← readTransfer push "_5",← readTransfer intoBuilder "_3",
    ← readTransfer (field ++ " _2") "_2",← readTransfer publish "_6",
    ← Compiler.endpointField entry,← Compiler.endpointField exit⟩

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if p = canonical then some p else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  obtain ⟨q,_,result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i equal
    exact (Option.some.inj result).symm.trans equal
  · contradiction

/-- A Vec field can leave its local only by move. The remaining local is
explicit so that subsequent access to the moved payload fails. -/
def takeOwned (transfer : Transfer) (localValue : Option T) : Option (T × Option T) := do
  let .move := transfer | none
  let value ← localValue
  return (value,none)

theorem taken_unavailable (value : T) :
    (do let (_,after) ← takeOwned .move (some value)
        takeOwned .move after) = none := rfl

def defaultState (p : Program) : Option State := do
  let (epsilon,left) ← takeOwned p.epsilon (some ([] : List Nat))
  let (transitions,right) ← takeOwned p.transitions (some ([] : List Transition))
  guard (left.isNone && right.isNone)
  return ⟨epsilon,transitions⟩

def state (p : Program) (rs : Resources) (arena : Arena) : Option (Nat × Arena) := do
  let id := arena.length
  if id < rs.stateSlots ∧ id < rs.wordMax then
    let fresh ← defaultState p
    let (moved,localValue) ← takeOwned p.push (some fresh)
    guard localValue.isNone
    return (id,arena ++ [moved])
  else none

theorem state_exact (rs : Resources) (arena : Arena) :
    state canonical rs arena = allocate rs arena := by
  by_cases room : arena.length < rs.stateSlots ∧ arena.length < rs.wordMax
  · simp only [state,allocate,room]
    rfl
  · simp [state,allocate,room]

def atom (p : Program) (transfer : CompileRoute.Program) (rs : Resources) (arena : Arena)
    (make : Unit → Option CheckedSet) : Option Nfa := do
  let (entry,a) ← state p rs arena
  let (exit,b) ← state p rs a
  let label ← make ()
  let stored ← CompileRoute.transition transfer rs b entry exit label
  return ⟨stored.arena,entry,exit⟩

theorem atom_exact (transfer : CompileRoute.Program) (rs : Resources) (arena : Arena)
    (make : Unit → Option CheckedSet) :
    atom canonical transfer rs arena make = ConstructorRoute.atom transfer rs arena make := by
  simp only [atom,ConstructorRoute.atom,state_exact]

def node (p : Program) (cp : ConstructorRoute.Program) (transfer : CompileRoute.Program)
    (compiler : Compiler.Program) (box : SourceMatch.Build.Box) (recur : Builder) : Builder :=
  fun rs arena expr =>
    match compiler.dispatch.select (Compiler.exprTag expr), expr with
    | 6, .literal ch _ => atom p transfer rs arena (fun _ => ConstructorRoute.literal cp (some box.address) ch)
    | 5, .charSet input _ => atom p transfer rs arena (fun _ => ConstructorRoute.clone cp input)
    | _, _ => Compiler.buildNode compiler recur rs arena expr

theorem node_exact (cp : ConstructorRoute.Program) (transfer : CompileRoute.Program)
    (compiler : Compiler.Program) (box : SourceMatch.Build.Box) (recur : Builder) :
    node canonical cp transfer compiler box recur = ConstructorRoute.node cp transfer compiler box recur := by
  funext rs arena expr
  simp only [node,ConstructorRoute.node,atom_exact]
  rfl

def build (p : Program) (cp : ConstructorRoute.Program) (transfer : CompileRoute.Program)
    (compiler : Compiler.Program) (box : SourceMatch.Build.Box) : Nat → Builder
  | 0, _, _, _ => none
  | fuel+1, rs, arena, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
      (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
      checkArena rs arena = true ∧ RustNfaCompile.BuildEnvelope rs arena expr
    then node p cp transfer compiler box (build p cp transfer compiler box fuel) rs arena expr
    else none

theorem build_exact (cp : ConstructorRoute.Program) (transfer : CompileRoute.Program)
    (compiler : Compiler.Program) (box : SourceMatch.Build.Box) (fuel : Nat) :
    build canonical cp transfer compiler box fuel = ConstructorRoute.build cp transfer compiler box fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext rs arena expr
    simp only [build,ConstructorRoute.build,ih,node_exact]

/-- bb2 moves the builder's field into a temporary, copies both scalar
endpoints, and moves the temporary into the returned NFA. -/
def publish (p : Program) (fragment : Nfa) : Option (Nfa × Option Arena × Option Arena) := do
  let (saved,builderField) ← takeOwned p.field (some fragment.states)
  let start := p.entry.pick fragment.start fragment.accept
  let finish := p.exit.pick fragment.start fragment.accept
  let (arena,temporary) ← takeOwned p.publish (some saved)
  return (⟨arena,start,finish⟩,builderField,temporary)

theorem publish_owned (fragment : Nfa) :
    publish canonical fragment = some (fragment,none,none) := by cases fragment; rfl

def fromExpr (p : Program) (cp : ConstructorRoute.Program) (transfer : CompileRoute.Program)
    (compiler : Compiler.Program) (box : SourceMatch.Build.Box) (rs : Resources) (expr : Expr) :
    Option Nfa := do
  let (arena,localValue) ← takeOwned p.builder (some ([] : Arena))
  guard localValue.isNone
  let f ← build p cp transfer compiler box (RustNfaCompile.plan rs.wordMax expr).depth rs arena expr
  let (g,builderField,temporary) ← publish p f
  guard (builderField.isNone && temporary.isNone)
  return g

theorem from_expr_exact {mir : String} {p : Program} {compiler : Compiler.Program}
    (ok : decode mir = some p) (body : Compiler.decode mir = some compiler)
    (cp : ConstructorRoute.Program) (transfer : CompileRoute.Program)
    (box : SourceMatch.Build.Box) (rs : Resources) (expr : Expr) :
    fromExpr p cp transfer compiler box rs expr = ConstructorRoute.fromExpr cp transfer compiler box rs expr := by
  rw [admitted ok,Compiler.decoded_canonical body]
  unfold fromExpr ConstructorRoute.fromExpr
  rw [build_exact]
  change ((ConstructorRoute.build cp transfer Compiler.canonical box _ rs [] expr).bind
    (fun f => (publish canonical f).bind _)) = _
  cases made : ConstructorRoute.build cp transfer Compiler.canonical box _ rs [] expr with
  | none => rfl
  | some f =>
    simp only [Option.bind_some,publish_owned]
    cases f
    rfl

structure Certificate (files : PublicPin.Files) where
  base : ParserCleanup.Certificate files
  program : Program
  checked : decode base.base.base.prior.base.shared.outer.core.exec.base.report.text = some program

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ParserCleanup.certify files
  match checked : decode base.base.base.prior.base.shared.outer.core.exec.base.report.text with
  | none => none
  | some p => return ⟨base,p,checked⟩

def prepare {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) : Option MatchPipeline.Prepared := do
  let root ← ParserCleanup.parse c.base.cleanup (DecodedMatch.parser c.base.base) cfg pattern
  match root.output with
  | .error e => return .error e
  | .ok tree =>
    let compiled := c.base.base.base
    let g ← fromExpr c.program compiled.nodes compiled.prior.base.shared.compiler
      compiled.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return .ok (tree,g)

theorem prepare_exact {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) :
    prepare c rs cfg pattern = ParserCleanup.prepare c.base rs cfg pattern := by
  have body := c.base.base.base.prior.base.shared.outer.core.exec.base.compilerDecoded
  simp only [prepare, ParserCleanup.prepare, from_expr_exact c.checked body]
  rfl

def execute {files : PublicPin.Files} (c : Certificate files) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Wire :=
  (SharedRoute.consume (prepare c rs cfg pattern) fun g =>
    DecodedMatch.analyzePrepared c.base.base rs time cfg g input).bind (MatchRoute.finish time cfg pattern input)

theorem execute_exact {files : PublicPin.Files} (c : Certificate files) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) :
    execute c rs time cfg pattern input = ParserCleanup.execute c.base rs time cfg pattern input := by
  simp only [execute,ParserCleanup.execute,prepare_exact]

theorem public_eq {files : PublicPin.Files} (c : Certificate files)
    (domain : Public.Domain rs time cfg pattern input) :
    execute c rs time cfg pattern input = Public.analyze files rs time cfg pattern input :=
  (execute_exact c rs time cfg pattern input).trans (ParserCleanup.public_eq c.base domain)

end RegexRel.SourceMatch.Trust.ArenaOwnership
