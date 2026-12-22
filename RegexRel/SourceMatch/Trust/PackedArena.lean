module

public import RegexRel.SourceMatch.Trust.ArenaOwnership
public import RegexRel.SourceMatch.Trust.PackedTraversal

/-! An array interpretation of the captured state, epsilon and transition
calls. Replay takes the concrete write order of the recursive compiler. The
published graph retains those same arrays for traversal. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.PackedArena

open RustNfaArena (Nfa Arena State Resources Transition)
open RustAstAdapter (CheckedSet Expr)
open Build (Row Write pack packRow unpackRow)
open MatchRelC2Compile (pinnedBuilder)

structure EpsilonProgram where
  index : CompileRoute.IndexArg
  indexExit : Nat
  target : CompileRoute.IndexArg
  pushExit : Nat
  deriving DecidableEq

def epsilonCanonical : EpsilonProgram := ⟨.source,1,.target,2⟩

def epsilonCandidate (mir : String) : Option EpsilonProgram := do
  let body ← ({Compiler.epsilonSites with fixed := []}).capture (Artifact.rows mir)
  let index ← Compiler.dropOpening
    ("        _7 = &mut ((*_1).0: std::vec::Vec<nfa::State>);\n" ++
      "        _6 = <Vec<State> as IndexMut<usize>>::index_mut(move _7, copy _")
    (← Compiler.blockAt body 0)
  let [source, indexExit] := index.splitOn ") -> [return: bb" | none
  let push ← Compiler.dropOpening
    ("        _5 = &mut ((*_6).0: std::vec::Vec<usize>);\n" ++
      "        _4 = Vec::<usize>::push(move _5, copy _")
    (← Compiler.blockAt body 1)
  let [target, pushExit] := push.splitOn ") -> [return: bb" | none
  guard ((← Compiler.blockAt body 2) == "        return;\n")
  return ⟨← CompileRoute.indexArg source, ← CompileRoute.callReturn indexExit,
    ← CompileRoute.indexArg target, ← CompileRoute.callReturn pushExit⟩

def decodeEpsilon (mir : String) : Option EpsilonProgram := do
  let p ← epsilonCandidate mir
  if p = epsilonCanonical then some p else none

theorem epsilon_admitted {mir : String} {p : EpsilonProgram} (ok : decodeEpsilon mir = some p) :
    p = epsilonCanonical := by
  obtain ⟨q, _, result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i eq
    exact (Option.some.inj result).symm.trans eq
  · contradiction

structure Program where
  owners : ArenaOwnership.Program
  epsilon : EpsilonProgram
  transition : CompileRoute.Program

def canonical : Program := ⟨ArenaOwnership.canonical, epsilonCanonical, CompileRoute.canonical⟩

def state (p : ArenaOwnership.Program) (rows : Array Row) (id : Nat) : Option (Array Row) := do
  guard (rows.size == id)
  let fresh ← ArenaOwnership.defaultState p
  let (row, localValue) ← ArenaOwnership.takeOwned p.push (some fresh)
  guard localValue.isNone
  return rows.push (packRow row)

def epsilon (p : EpsilonProgram) (rows : Array Row) (source target : Nat) : Option (Array Row) := do
  guard (p.indexExit == 1 && p.pushExit == 2)
  Build.insertEpsilon rows (p.index.get source target) (p.target.get source target)

structure TransitionResult where
  rows : Array Row
  release : CompileRoute.Release

/-- Empty labels reach the cleanup branch without opening a row. Nonempty
labels move into the appended record and clear the drop flag. -/
def transition (p : CompileRoute.Program) (rows : Array Row) (source target : Nat)
    (label : CheckedSet) : Option TransitionResult := do
  guard (p.emptyReturn == 1 && p.testReturn == 1)
  let intervals := label.val.toArray
  match p.emptiness.boolean intervals.isEmpty with
  | 2 =>
    guard (p.indexReturn == 3 && p.pushReturn == 4)
    let i := p.rowArg.get source target
    let j := p.targetArg.get source target
    let row ← rows[i]?
    guard (p.cleanup.boolean p.moveFlag == 5)
    let written := rows.setIfInBounds i {row with transitions := row.transitions.push ⟨label,j⟩}
    return ⟨written,.stored i j⟩
  | 4 =>
    guard (p.cleanup.boolean p.entryFlags.2 == 6 && p.dropReturn == 5)
    return ⟨rows,.dropped⟩
  | _ => none

theorem state_canonical (rows : Array Row) (id : Nat) :
    state ArenaOwnership.canonical rows id = Build.applyWrite rows (.state id) := by
  simp [state, Build.applyWrite, Build.newState, BEq.beq, guard, ArenaOwnership.defaultState,
    ArenaOwnership.takeOwned, ArenaOwnership.canonical, packRow]
  split <;> simp_all

theorem epsilon_canonical (rows : Array Row) (source target : Nat) :
    epsilon epsilonCanonical rows source target = Build.insertEpsilon rows source target := rfl

theorem transition_canonical (rows : Array Row) (source target : Nat) (label : CheckedSet) :
    (transition CompileRoute.canonical rows source target label).map TransitionResult.rows =
      Build.insertTransition rows source target label := by
  cases empty : label.val.toArray.isEmpty <;> cases read : rows[source]? <;>
    simp [transition, Build.insertTransition, guard, empty, read,
      CompileRoute.canonical, CompileRoute.IndexArg.get, Compiler.Branch.boolean, Compiler.Branch.select]

theorem transition_empty (rows : Array Row) (source target : Nat) (label : CheckedSet)
    (empty : label.val.toArray.isEmpty = true) :
    transition CompileRoute.canonical rows source target label = some ⟨rows,.dropped⟩ := by
  simp [transition, guard, empty, CompileRoute.canonical, Compiler.Branch.boolean, Compiler.Branch.select]

def applyWrite (p : Program) (rows : Array Row) : Write → Option (Array Row)
  | .state id => state p.owners rows id
  | .epsilon source target => epsilon p.epsilon rows source target
  | .transition source target label =>
    (transition p.transition rows source target label).map TransitionResult.rows

def replay (p : Program) : List Write → Option (Array Row)
  | [] => do
    let (rows,localValue) ← ArenaOwnership.takeOwned p.owners.builder (some #[])
    guard localValue.isNone
    return rows
  | write :: prior => (replay p prior).bind (fun rows => applyWrite p rows write)

theorem replay_canonical (writes : List Write) : replay canonical writes = Build.replay writes := by
  induction writes with
  | nil => rfl
  | cons write prior ih =>
    rw [replay, Build.replay, ih]
    congr 1
    funext rows
    cases write <;> simp [applyWrite, canonical, state_canonical, epsilon_canonical,
      transition_canonical, Build.applyWrite]

/-- The builder's field and its move temporary are consumed. The returned
graph carries the endpoints picked by the captured publication body. -/
def publish (p : ArenaOwnership.Program) (rows : Array Row) (entry exit : Nat) : Option Graph := do
  let (saved,field) ← ArenaOwnership.takeOwned p.field (some rows)
  let (moved,temporary) ← ArenaOwnership.takeOwned p.publish (some saved)
  guard (field.isNone && temporary.isNone)
  return ⟨moved,p.entry.pick entry exit,p.exit.pick entry exit⟩

def materialize (p : Program) {rs : Resources} (finished : MatchRelC2Compile.Trace.Fragment rs) : Option Graph := do
  let rows ← replay p (Build.writes finished.storage.history)
  publish p.owners rows finished.start finished.accept

theorem materialize_canonical {rs : Resources} (finished : MatchRelC2Compile.Trace.Fragment rs) :
    materialize canonical finished = some (Graph.pack finished.graph) := by
  rw [materialize, replay_canonical, Build.replay_exact]
  rfl

def fromExpr (p : Program) (rs : Resources) (expr : Expr) : Option Graph :=
  (Build.invoke Build.witness (RustNfaCompile.plan rs.wordMax expr).depth rs (.initial rs) expr).bind
    (materialize p)

theorem from_expr_canonical (rs : Resources) (expr : Expr) :
    fromExpr canonical rs expr = (RustNfaCompile.fromExpr rs expr).map Graph.pack := by
  rw [← Build.fromExpr_eq Build.witness, fromExpr, Build.fromExpr]
  cases Build.invoke Build.witness (RustNfaCompile.plan rs.wordMax expr).depth rs
    (MatchRelC2Compile.Trace.Storage.initial rs) expr with
  | none => rfl
  | some f =>
    simp only [Option.bind_some, materialize_canonical, Build.materialize_eq, Option.map_some]

end RegexRel.SourceMatch.Trust.PackedArena
