module

public import RegexRel.SourceMatch.Trust.Compiler

/-! The selected Thompson transition helper checks the owned label's interval
vector and follows the normal return and cleanup edges. The local drop flag
and the owned argument are tracked separately. Vector indexing and push have
their existing logical arena effects. Dropping a live label consumes it in the
projection and assumes normal destructor completion. The compiler's bounds,
edge reserve and label checks delimit the admitted Rust execution. -/

@[expose] public section

namespace RegexRel.SourceMatch.Trust.CompileRoute

open RustAstAdapter (CheckedSet Expr)
open RustNfaArena RustNfaBuilderPrimitives
open RustNfaBuilderAtoms (literalLabel)
open RustNfaBuilderLists (Builder)
open SourceMatch.Artifact (rows)

inductive IndexArg where
  | source
  | target
  deriving DecidableEq

def IndexArg.get (arg : IndexArg) (source target : Nat) : Nat :=
  match arg with
  | .source => source
  | .target => target

structure Program where
  emptyReturn : Nat
  entryFlags : Bool × Bool
  testReturn : Nat
  emptiness : Compiler.Branch
  rowArg : IndexArg
  indexReturn : Nat
  moveFlag : Bool
  targetArg : IndexArg
  pushReturn : Nat
  cleanup : Compiler.Branch
  dropReturn : Nat
  deriving DecidableEq

def canonical : Program where
  emptyReturn := 1
  entryFlags := (false,true)
  testReturn := 1
  emptiness := ⟨[(0,2)],4⟩
  rowArg := .source
  indexReturn := 3
  moveFlag := false
  targetArg := .target
  pushReturn := 4
  cleanup := ⟨[(0,5)],6⟩
  dropReturn := 5

def flag (text : String) : Option Bool :=
  match text with
  | "        _13 = const false;" => some false
  | "        _13 = const true;" => some true
  | _ => none

def indexArg (text : String) : Option IndexArg :=
  match text with
  | "2" => some .source
  | "3" => some .target
  | _ => none

def callReturn (text : String) : Option Nat := do
  let [id, ""] := text.splitOn ", unwind unreachable];\n" | none
  id.toNat?

def decodeCandidate (mir : String) : Option Program := do
  let image := rows mir
  let test ← ({Compiler.isEmptySites with fixed := []}).capture image
  let body ← ({Compiler.transitionSites with fixed := []}).capture image
  let emptyExit ← Compiler.dropOpening
    "        _2 = &((*_1).0: std::vec::Vec<charset::Interval>);\n        _0 = Vec::<Interval>::is_empty(move _2) -> [return: bb"
    (← Compiler.blockAt test 0)
  guard ((← Compiler.blockAt test 1) == "        return;\n" &&
    (← Compiler.blockAt body 5) == "        return;\n")
  let emptyReturn ← callReturn emptyExit
  let [initial, owned, borrow, call, ""] := (← Compiler.blockAt body 0).splitOn "\n" | none
  guard (borrow == "        _6 = &_4;")
  let entryFlags ← Prod.mk <$> flag initial <*> flag owned
  let testReturn ← callReturn ((← Compiler.dropOpening
    "        _5 = CharSet::is_empty(move _6) -> [return: bb" call) ++ "\n")
  let emptiness ← Compiler.decodeBranch body 1 "        switchInt(move _5)"
  let index ← Compiler.dropOpening
    "        _10 = &mut ((*_1).0: std::vec::Vec<nfa::State>);\n        _9 = <Vec<State> as IndexMut<usize>>::index_mut(move _10, copy _"
    (← Compiler.blockAt body 2)
  let [row, indexExit] := index.splitOn ") -> [return: bb" | none
  let rowArg ← indexArg row
  let indexReturn ← callReturn indexExit
  let [borrowRow, clear, moveInput, makeEdge, push, ""] :=
    (← Compiler.blockAt body 3).splitOn "\n" | none
  guard (borrowRow == "        _8 = &mut ((*_9).1: std::vec::Vec<nfa::Transition>);" &&
    moveInput == "        _12 = move _4;")
  let target ← Compiler.dropOpening "        _11 = Transition { set: move _12, target: copy _" makeEdge
  let [arg, ""] := target.splitOn " };" | none
  let moveFlag ← flag clear
  let targetArg ← indexArg arg
  let pushReturn ← callReturn ((← Compiler.dropOpening
    "        _7 = Vec::<Transition>::push(move _8, move _11) -> [return: bb" push) ++ "\n")
  let cleanup ← Compiler.decodeBranch body 4 "        switchInt(copy _13)"
  let dropReturn ← callReturn (← Compiler.dropOpening
    "        drop(_4) -> [return: bb" (← Compiler.blockAt body 6))
  pure ⟨emptyReturn,entryFlags,testReturn,emptiness,rowArg,indexReturn,moveFlag,targetArg,
    pushReturn,cleanup,dropReturn⟩

def decode (mir : String) : Option Program := do
  let candidate ← decodeCandidate mir
  if candidate = canonical then some candidate else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) :
    p = canonical := by
  unfold decode at ok
  rcases Option.bind_eq_some_iff.mp ok with ⟨candidate,_,accepted⟩
  split at accepted
  · rename_i equal
    exact (Option.some.inj accepted).symm.trans equal
  · contradiction

inductive Release where
  | stored (row target : Nat)
  | dropped
  deriving DecidableEq, Repr

structure Result where
  arena : Arena
  release : Release
  blocks : List Nat
  deriving DecidableEq

/-- The flag is a distinct Boolean local. A moved-from label cannot be
dropped, and a live local cannot reach the normal return undischarged. -/
structure Frame where
  flag : Bool := false
  incoming : Option CheckedSet

def finish (p : Program) (frame : Frame) (arena : Arena) (release : Release)
    (blocks : List Nat) : Option Result :=
  match p.cleanup.boolean frame.flag, frame.incoming with
  | 5, none => some ⟨arena, release, blocks ++ [4,5]⟩
  | 6, some _ =>
    if p.dropReturn = 5 then some ⟨arena, .dropped, blocks ++ [4,6,5]⟩ else none
  | _, _ => none

/-- Project bb2–3. The index acquires the selected row and the pushed
record takes ownership of the label. The flag write alone does not
consume the argument. -/
def insert (p : Program) (rs : Resources) (arena : Arena)
    (source target : Nat) (frame : Frame) : Option Result := do
  let row := p.rowArg.get source target
  let state ← readState arena row
  if p.indexReturn = 3 ∧ p.pushReturn = 4 ∧ edgeCount arena < rs.edgeSlots then
    let temporary ← frame.incoming
    let edge : Transition := ⟨temporary, p.targetArg.get source target⟩
    let written := arena.set row {state with transitions := state.transitions ++ [edge]}
    finish p ⟨p.moveFlag, none⟩ written (.stored row edge.target) [0,1,2,3]
  else none

/-- The unguarded entry borrows the incoming label and reads the interval
vector in CharSet::is_empty. The empty arm never indexes the arena. -/
def execute (p : Program) (rs : Resources) (arena : Arena) (source target : Nat)
    (label : CheckedSet) : Option Result := do
  let frame : Frame := ⟨p.entryFlags.1, some label⟩
  let frame := {frame with flag := p.entryFlags.2}
  let borrowed ← frame.incoming
  if p.emptyReturn = 1 ∧ p.testReturn = 1 then
    match p.emptiness.boolean borrowed.val.isEmpty with
    | 2 => insert p rs arena source target frame
    | 4 => finish p frame arena .dropped [0,1]
    | _ => none
  else none

/-- Admission checks are outside the helper. They must succeed even on the
empty arm, although the native branch does not access either endpoint. -/
def transition (p : Program) (rs : Resources) (arena : Arena) (source target : Nat)
    (label : CheckedSet) : Option Result :=
  if source < arena.length ∧ target < arena.length ∧ labelAdmitted label = true then
    execute p rs arena source target label
  else none

theorem execute_empty {mir : String} {p : Program} (ok : decode mir = some p)
    (rs : Resources) (arena : Arena) (source target : Nat) (label : CheckedSet)
    (empty : label.val.isEmpty = true) :
    execute p rs arena source target label = some ⟨arena, .dropped, [0,1,4,6,5]⟩ := by
  simp only [admitted ok, execute, Bind.bind, Option.bind_some, empty]
  rfl

theorem execute_store {mir : String} {p : Program} (ok : decode mir = some p)
    (rs : Resources) (arena : Arena) (source target : Nat) (label : CheckedSet)
    (empty : label.val.isEmpty = false) (state : State)
    (read : readState arena source = some state) (room : edgeCount arena < rs.edgeSlots) :
    execute p rs arena source target label =
      some ⟨arena.set source {state with transitions := state.transitions ++ [⟨label,target⟩]},
        .stored source target, [0,1,2,3,4,5]⟩ := by
  simp only [admitted ok, execute, Bind.bind, Option.bind_some, empty]
  change insert canonical rs arena source target ⟨true,some label⟩ = _
  simp only [insert, canonical, IndexArg.get, read, Bind.bind, Option.bind_some, room, and_true, ↓reduceIte]
  rfl

theorem transition_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (rs : Resources) (arena : Arena) (source target : Nat) (label : CheckedSet) :
    (transition p rs arena source target label).map Result.arena =
      appendTransition rs arena source target label := by
  unfold transition appendTransition
  cases read : readState arena source with
  | none =>
    have invalid : ¬ source < arena.length := by
      simpa [readState, List.getElem?_eq_none_iff] using read
    simp [invalid]
  | some state =>
    have valid : source < arena.length := List.getElem?_eq_some_iff.mp read |>.choose
    simp only [valid, true_and, Bind.bind, Option.bind_some]
    split
    · cases empty : label.val.isEmpty
      · by_cases room : edgeCount arena < rs.edgeSlots
        · simp [execute_store ok rs arena source target label empty state read room, room]
        · have fail : execute p rs arena source target label = none := by
            simp only [admitted ok, execute, Bind.bind, Option.bind_some, empty]
            change insert canonical rs arena source target ⟨true,some label⟩ = none
            simp [insert, canonical, IndexArg.get, read, room]
          simp [fail, room]
      · simp [execute_empty ok rs arena source target label empty]
    · rfl

def atom (p : Program) (rs : Resources) (arena : Arena) (label : CheckedSet) : Option Nfa := do
  let (entry, first) ← allocate rs arena
  let (exit, pair) ← allocate rs first
  let result ← transition p rs pair entry exit label
  pure ⟨result.arena, entry, exit⟩

theorem atom_exact {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c)
    (rs : Resources) (arena : Arena) (label : CheckedSet) :
    atom p rs arena label = Compiler.atom c rs arena (.label label) := by
  have edge (arena : Arena) (source target : Nat) :
      Compiler.labelEdge c rs arena source target label = appendTransition rs arena source target label := by
    rw [Compiler.decoded_canonical compiler]
    cases empty : label.val.isEmpty
    · simp only [Compiler.labelEdge, empty]
      rfl
    · simp only [Compiler.labelEdge, empty]
      change (do
        let _ ← readState arena source
        if target < arena.length ∧ labelAdmitted label = true then pure arena else none) = _
      simp [appendTransition, empty]
  simp only [atom, Compiler.atom, edge]
  cases allocate rs arena with
  | none => rfl
  | some a =>
    rcases a with ⟨entry,first⟩
    simp only [Bind.bind, Option.bind_some]
    cases allocate rs first with
    | none => rfl
    | some a =>
      rcases a with ⟨exit,pair⟩
      simp only [Option.bind_some]
      rw [← transition_exact ok rs pair entry exit label]
      cases transition p rs pair entry exit label <;> rfl

def buildNode (p : Program) (c : Compiler.Program) (recurse : Builder)
    (rs : Resources) (arena : Arena) (expr : Expr) : Option Nfa :=
  match c.dispatch.select (Compiler.exprTag expr), expr with
  | 6, .literal value _ => atom p rs arena (literalLabel value)
  | 5, .charSet label _ => atom p rs arena label
  | _, _ => Compiler.buildNode c recurse rs arena expr

theorem build_node_exact {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c)
    (recurse : Builder) (rs : Resources) (arena : Arena) (expr : Expr) :
    buildNode p c recurse rs arena expr = Compiler.buildNode c recurse rs arena expr := by
  have pinned := Compiler.decoded_canonical compiler
  subst c
  have labelCase := atom_exact ok compiler rs arena
  cases expr <;> simp [buildNode, Compiler.exprTag, Compiler.canonical, Compiler.Branch.select,
    Compiler.buildNode, labelCase]

def build (p : Program) (c : Compiler.Program) : Nat → Builder
  | 0, _, _, _ => none
  | fuel+1, rs, arena, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
      (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
      checkArena rs arena = true ∧ RustNfaCompile.BuildEnvelope rs arena expr
    then buildNode p c (build p c fuel) rs arena expr
    else none

theorem build_exact {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c) :
    ∀ fuel, build p c fuel = Compiler.build c fuel := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext rs arena expr
    simp only [build, Compiler.build, ih, build_node_exact ok compiler]

def buildFrom (p : Program) (c : Compiler.Program) (rs : Resources) (arena : Arena)
    (expr : Expr) : Option Nfa :=
  build p c (RustNfaCompile.plan rs.wordMax expr).depth rs arena expr

theorem build_from_exact {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c)
    (rs : Resources) (arena : Arena) (expr : Expr) :
    buildFrom p c rs arena expr = Compiler.buildFrom c rs arena expr := by
  simp only [buildFrom, Compiler.buildFrom, build_exact ok compiler]

def fromExpr (p : Program) (c : Compiler.Program) (rs : Resources) (expr : Expr) : Option Nfa := do
  let result ← buildFrom p c rs [] expr
  pure ⟨result.states, c.entryField.pick result.start result.accept,
    c.exitField.pick result.start result.accept⟩

theorem from_expr_exact {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c)
    (rs : Resources) (expr : Expr) :
    fromExpr p c rs expr = Compiler.fromExpr c rs expr := by
  simp only [fromExpr, Compiler.fromExpr, build_from_exact ok compiler]

/-- The replacement runs at every literal and character-set node, including
nodes visited repeatedly under bounded or unbounded repetition. -/
theorem from_expr_contract {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c)
    (rs : Resources) (expr : Expr)
    (admitted : RustNfaCompile.SourceAdmissible rs.wordMax expr)
    (envelope : RustNfaCompile.BuildEnvelope rs [] expr) :
    ∃ output, fromExpr p c rs expr = some output ∧ ∃ wf : NfaWF rs output,
      output.states.length = RustNfaCompile.stateCost rs.wordMax expr ∧
      edgeCount output.states = RustNfaCompile.edgeCost rs.wordMax expr ∧
      ∀ word, (interpret output wf).Accepts word ↔ word ∈ expr.denote := by
  rw [from_expr_exact ok compiler]
  exact Compiler.from_expr_contract compiler rs expr admitted envelope

def run (mir : String) (rs : Resources) (expr : Expr) : Option Nfa := do
  let p ← decode mir
  let c ← Compiler.decode mir
  fromExpr p c rs expr

theorem run_exact {mir : String} {p : Program} {c : Compiler.Program}
    (ok : decode mir = some p) (compiler : Compiler.decode mir = some c)
    (rs : Resources) (expr : Expr) :
    run mir rs expr = Compiler.fromExpr c rs expr := by
  simp only [run, ok, compiler, Bind.bind, Option.bind_some, from_expr_exact ok compiler]

end RegexRel.SourceMatch.Trust.CompileRoute
