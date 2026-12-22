module

public import RegexRel.SourceMatch.Trust.ArenaOwnership
public import RegexRel.SourceMatch.Trust.PackedArena

/-! Execute the leaf arms of the captured Thompson builder. Each local file
is typed by the block that uses it. State allocation precedes label
construction, and the owned label local is consumed at the transition call.
The empty transition branch drops its argument inside that call. The caller
returns the two projected Fragment fields and the modified live arena.

Vec reads, growth, cloning, normal drop, and the singleton box's successful
memory contract remain external primitives. Capacity and representability
guards delimit the admitted arena operations. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.AtomBlocks

open RustNfaArena (Resources Arena Nfa State Transition readState edgeCount labelAdmitted)
open RustNfaBuilderPrimitives (allocate appendEpsilon appendTransition)
open RustNfaBuilderAtoms (Kind kindOf literalLabel)
open RustAstAdapter (Expr CheckedSet)
open Artifact (rows)
open Compiler (Branch Sites blockAt)

structure OutputFields where
  start : Nat
  finish : Nat
  deriving DecidableEq

structure Program where
  buildDispatch : Branch
  altNext : Branch
  zero : OutputFields
  chars : OutputFields
  ranges : OutputFields
  alt : OutputFields
  emptyEdge : OutputFields
  stateWrite : ArenaOwnership.Program
  eps : PackedArena.EpsilonProgram
  trans : CompileRoute.Program
  constructor : ConstructorRoute.Program

def canonical : Program :=
  ⟨Compiler.canonical.dispatch, Compiler.canonical.altTail, ⟨2,3⟩, ⟨6,7⟩,
    ⟨12,13⟩, ⟨37,38⟩, ⟨2,3⟩, ArenaOwnership.canonical, PackedArena.epsilonCanonical,
    CompileRoute.canonical, ConstructorRoute.canonical⟩

/-- Fixed blocks are consumed at the corresponding call boundaries. The
fragment-producing blocks have independent operand readers so that swapped
or unavailable endpoint locals are rejected by admission. -/
def buildSites : Sites :=
  { Compiler.buildSites with fixed := Compiler.buildSites.fixed.filter (fun b =>
      [1,3,5,6,7,8,9,10,12,13,14,29,30,31,32,38].contains b.id) }

def emptySites : Sites :=
  {Compiler.emptySites with fixed := Compiler.emptySites.fixed.filter (fun b => b.id != 3)}

def fields (body : List String) (id : Nat) (tail : String) : Option OutputFields := do
  let inner ← Compiler.dropOpening "        _0 = Fragment { start: copy _" (← blockAt body id)
  let [entry, second] := inner.splitOn ", end: copy _" | none
  let [exit, ""] := second.splitOn (" };\n" ++ tail) | none
  return ⟨← entry.toNat?, ← exit.toNat?⟩

def epsilonArgs (body : List String) : Option OutputFields := do
  let inner ← Compiler.dropOpening "        _4 = nfa::Builder::epsilon(copy _1, copy _" (← blockAt body 2)
  let [entry, second] := inner.splitOn ", copy _" | none
  let [exit, ""] := second.splitOn ") -> [return: bb3, unwind unreachable];\n" | none
  return ⟨← entry.toNat?, ← exit.toNat?⟩

structure Leaves where
  buildDispatch : Branch
  altNext : Branch
  zero : OutputFields
  chars : OutputFields
  ranges : OutputFields
  alt : OutputFields
  emptyEdge : OutputFields
  deriving DecidableEq

def pinnedLeaves : Leaves :=
  ⟨canonical.buildDispatch, canonical.altNext, canonical.zero, canonical.chars,
    canonical.ranges, canonical.alt, canonical.emptyEdge⟩

def candidate (mir : String) : Option Leaves := do
  let src := rows mir
  let builder ← buildSites.capture src
  let empty ← emptySites.capture src
  let dispatch ← Compiler.decodeBranch builder 0
    "        _3 = &((*_2).0: ast::ExprKind);\n        _4 = discriminant((*_3));\n        switchInt(move _4)"
  let alt ← Compiler.decodeBranch builder 33 "        _43 = discriminant(_41);\n        switchInt(move _43)"
  return ⟨dispatch, alt, ← fields empty 3 "        return;\n",
    ← fields builder 11 "        goto -> bb38;\n",
    ← fields builder 15 "        goto -> bb38;\n",
    ← fields builder 35 "        goto -> bb38;\n", ← epsilonArgs empty⟩

def decode (mir : String) : Option Program := do
  let c ← candidate mir
  let _ ← ArenaOwnership.decode mir
  let _ ← PackedArena.decodeEpsilon mir
  let _ ← CompileRoute.decode mir
  let _ ← ConstructorRoute.decode mir
  if c = pinnedLeaves then some canonical else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  unfold decode at ok
  simp only [Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨c, _, _, _, _, _, _, _, _, _, got⟩ := ok
  split at got
  · exact (Option.some.inj got).symm
  · contradiction

/-- The typed natural locals contain only usize values returned by a state
call. A fragment can never read a CharSet or an uninitialized local as an ID. -/
def Words := Nat → Option Nat

def Words.empty : Words := fun _ => none

def Words.write (values : Words) (dst value : Nat) : Words :=
  fun reg => if reg = dst then some value else values reg

structure Fragment where
  entry : Nat
  exit : Nat

def Fragment.publish (f : Fragment) (arena : Arena) : Nfa := ⟨arena, f.entry, f.exit⟩

def OutputFields.read (fields : OutputFields) (values : Words) : Option Fragment := do
  return ⟨← values fields.start, ← values fields.finish⟩

structure Live where
  words : Words
  arena : Arena

def state (p : Program) (rs : Resources) (dst : Nat) (live : Live) : Option Live := do
  let (id, next) ← ArenaOwnership.state p.stateWrite rs live.arena
  return ⟨live.words.write dst id, next⟩

theorem state_exact (rs : Resources) (dst : Nat) (live : Live) :
    state canonical rs dst live =
      (allocate rs live.arena).map (fun (id, arena) => ⟨live.words.write dst id, arena⟩) := by
  simp only [state, canonical, ArenaOwnership.state_exact]
  cases allocate rs live.arena with
  | none => rfl
  | some pair => cases pair; rfl

def twoStates (p : Program) (rs : Resources) (arena : Arena) (first second : Nat) : Option Live := do
  let one ← state p rs first ⟨Words.empty, arena⟩
  state p rs second one

/-- A single indexed mutable borrow is established before the push. Its
state is consumed while updating the same row before any later allocation. -/
structure EpsilonLoan where
  slot : Nat
  row : State

def borrowRow (arena : Arena) (slot : Nat) : Option EpsilonLoan :=
  (readState arena slot).map (fun row => ⟨slot,row⟩)

def EpsilonLoan.push (loan : EpsilonLoan) (arena : Arena) (target : Nat) : Arena :=
  arena.set loan.slot {loan.row with epsilon := loan.row.epsilon ++ [target]}

def epsilon (p : Program) (rs : Resources) (arena : Arena) (start stop : Nat) : Option Arena := do
  guard (p.eps.indexExit == 1)
  let row ← borrowRow arena (p.eps.index.get start stop)
  let target := p.eps.target.get start stop
  if target < arena.length ∧ edgeCount arena < rs.edgeSlots ∧ p.eps.pushExit = 2 then
    return row.push arena target
  else none

theorem epsilon_exact (rs : Resources) (arena : Arena) (start stop : Nat) :
    epsilon canonical rs arena start stop = appendEpsilon rs arena start stop := by
  unfold epsilon appendEpsilon
  simp only [canonical, PackedArena.epsilonCanonical, CompileRoute.IndexArg.get,
    Nat.reduceBEq, guard, pure, Bind.bind, and_true]
  unfold borrowRow
  cases readState arena start <;> rfl

/-- The transition call is already implemented at its exact MIR blocks.
Its slot admission gates are proof-side conditions outside the native call,
including the case where the inner branch drops an empty label. -/
def transition (p : Program) (rs : Resources) (arena : Arena) (start stop : Nat)
    (label : CheckedSet) : Option Arena :=
  (CompileRoute.transition p.trans rs arena start stop label).map CompileRoute.Result.arena

private theorem labelEdge_exact (rs : Resources) (arena : Arena) (start stop : Nat) (label : CheckedSet) :
    Compiler.labelEdge Compiler.canonical rs arena start stop label =
      appendTransition rs arena start stop label := by
  cases h : label.val.isEmpty
  · simp only [Compiler.labelEdge, h]
    rfl
  · simp only [Compiler.labelEdge, h]
    change (do
      let _ ← readState arena start
      if stop < arena.length ∧ labelAdmitted label = true then pure arena else none) = _
    simp [appendTransition, h]

theorem transition_exact (rs : Resources) (arena : Arena) (start stop : Nat) (label : CheckedSet) :
    transition canonical rs arena start stop label =
      Compiler.labelEdge Compiler.canonical rs arena start stop label := by
  rw [labelEdge_exact]
  unfold transition CompileRoute.transition appendTransition
  change (if start < arena.length ∧ stop < arena.length ∧ labelAdmitted label = true then
    CompileRoute.execute CompileRoute.canonical rs arena start stop label else none).map
    CompileRoute.Result.arena = _
  cases found : readState arena start with
  | none =>
    have outside : ¬ start < arena.length := by
      simpa [readState, List.getElem?_eq_none_iff] using found
    simp [outside]
  | some row =>
    have inside : start < arena.length := (List.getElem?_eq_some_iff.mp found).choose
    simp only [inside, true_and, Bind.bind, Option.bind_some]
    split
    · unfold CompileRoute.execute
      simp only [Bind.bind, Option.bind_some]
      cases empty : label.val.isEmpty
      · by_cases room : edgeCount arena < rs.edgeSlots
        · simp only [↓reduceIte, room]
          change (CompileRoute.insert CompileRoute.canonical rs arena start stop ⟨true, some label⟩).map
            CompileRoute.Result.arena = _
          simp only [CompileRoute.insert, CompileRoute.canonical, CompileRoute.IndexArg.get,
            found, Bind.bind, Option.bind_some, room, and_true, ↓reduceIte]
          rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, room]
          change (CompileRoute.insert CompileRoute.canonical rs arena start stop ⟨true, some label⟩).map
            CompileRoute.Result.arena = _
          simp [CompileRoute.insert, CompileRoute.canonical, CompileRoute.IndexArg.get, found, room]
      · rfl
    · rfl

/-- A label is written into the owned local by singleton/clone and moved out
into the callee. A second move through that local fails. -/
structure LabelLocal where
  value : Option CheckedSet

def LabelLocal.take (slot : LabelLocal) : Option (CheckedSet × LabelLocal) :=
  slot.value.map (fun value => (value, ⟨none⟩))

theorem no_second_move (set : CheckedSet) :
    (do let (_, rest) ← (⟨some set⟩ : LabelLocal).take
        rest.take) = none := rfl

def labelArm (p : Program) (rs : Resources) (arena : Arena) (start stop : Nat)
    (result : OutputFields) (make : Unit → Option CheckedSet) : Option Nfa := do
  let live ← twoStates p rs arena start stop
  let first ← live.words start
  let last ← live.words stop
  let constructed ← make ()
  let (owned, after) ← (⟨some constructed⟩ : LabelLocal).take
  let arena ← transition p rs live.arena first last owned
  guard after.value.isNone
  let fragment ← result.read live.words
  return fragment.publish arena

/-- Empty and anchor arms call Builder::empty before returning to bb38. -/
def emptyArm (p : Program) (rs : Resources) (arena : Arena) : Option Nfa := do
  let live ← twoStates p rs arena 2 3
  let origin ← live.words p.emptyEdge.start
  let target ← live.words p.emptyEdge.finish
  let next ← epsilon p rs live.arena origin target
  let fragment ← p.zero.read live.words
  return fragment.publish next

/-- The disconnected arm reaches Iterator::next at bb32, then takes its
None branch at bb33. A nonempty constructor belongs to the recursive lane. -/
def altArm (p : Program) (rs : Resources) (arena : Arena) (children : List Expr) : Option Nfa := do
  let live ← twoStates p rs arena 37 38
  let next := children.head?
  guard (p.altNext.boolean next.isSome == 35 && next.isNone)
  let fragment ← p.alt.read live.words
  return fragment.publish live.arena

def atom (p : Program) (rs : Resources) (arena : Arena) : Kind → Option Nfa
  | .disconnected => altArm p rs arena []
  | .epsilon => emptyArm p rs arena
  | .label set => labelArm p rs arena 12 13 p.ranges (fun _ => ConstructorRoute.clone p.constructor set)

def leaf (p : Program) (rs : Resources) (arena : Arena) (expr : Expr) : Option Nfa :=
  match p.buildDispatch.select (Compiler.exprTag expr), expr with
  | 6, .literal ch _ =>
    labelArm p rs arena 6 7 p.chars (fun _ =>
      ConstructorRoute.literal p.constructor (some Build.witness.address) ch)
  | 5, .charSet set _ => atom p rs arena (.label set)
  | 7, .empty _ | 7, .anchorStart _ | 7, .anchorEnd _ => emptyArm p rs arena
  | 3, .alt children _ => altArm p rs arena children
  | _, _ => none

private theorem twoStates_exact (rs : Resources) (arena : Arena) (first second : Nat) :
    twoStates canonical rs arena first second = (do
      let (entry, front) ← allocate rs arena
      let (exit, pair) ← allocate rs front
      pure ⟨(Words.empty.write first entry).write second exit, pair⟩) := by
  simp only [twoStates, state_exact]
  cases allocate rs arena with
  | none => rfl
  | some pair =>
    rcases pair with ⟨id, front⟩
    simp only [Option.map_some, Bind.bind, Option.bind_some]
    cases allocate rs front with
    | none => rfl
    | some pair => cases pair; rfl

theorem labelArm_exact (rs : Resources) (arena : Arena) (a b : Nat)
    (distinct : a ≠ b) (make : Unit → Option CheckedSet) (label : CheckedSet)
    (made : make () = some label) :
    labelArm canonical rs arena a b ⟨a,b⟩ make =
      Compiler.atom Compiler.canonical rs arena (.label label) := by
  simp only [labelArm, Compiler.atom, twoStates_exact]
  cases allocate rs arena with
  | none => rfl
  | some pair =>
    rcases pair with ⟨entry, front⟩
    cases h₂ : allocate rs front with
    | none =>
      simp only [Bind.bind, Option.bind_some, h₂, Option.bind_none]
    | some pair =>
      rcases pair with ⟨exit, after⟩
      simp only [Bind.bind, Option.bind_some, h₂]
      have first : ((Words.empty.write a entry).write b exit) a = some entry := by
        simp [Words.write, distinct]
      have last : ((Words.empty.write a entry).write b exit) b = some exit := by
        simp [Words.write]
      change (do
        let firstId ← ((Words.empty.write a entry).write b exit) a
        let lastId ← ((Words.empty.write a entry).write b exit) b
        let constructed ← make ()
        let (owned, rest) ← (⟨some constructed⟩ : LabelLocal).take
        let next ← transition canonical rs after firstId lastId owned
        guard rest.value.isNone
        let fragment ← (⟨a,b⟩ : OutputFields).read ((Words.empty.write a entry).write b exit)
        pure (fragment.publish next)) = _
      have fields : (⟨a,b⟩ : OutputFields).read ((Words.empty.write a entry).write b exit) =
          some ⟨entry, exit⟩ := by
        simp [OutputFields.read, first, last]
      simp only [first, last, made, Bind.bind, Option.bind_some, LabelLocal.take, Option.map_some,
        transition_exact, fields]
      cases Compiler.labelEdge Compiler.canonical rs after entry exit label <;> rfl

theorem emptyArm_exact (rs : Resources) (arena : Arena) :
    emptyArm canonical rs arena = Compiler.atom Compiler.canonical rs arena .epsilon := by
  simp only [emptyArm, Compiler.atom, twoStates_exact]
  cases allocate rs arena with
  | none => rfl
  | some pair =>
    rcases pair with ⟨entry, front⟩
    cases h₂ : allocate rs front with
    | none =>
      simp only [Bind.bind, Option.bind_some, h₂, Option.bind_none]
    | some pair =>
      rcases pair with ⟨exit, after⟩
      simp only [Bind.bind, Option.bind_some, h₂]
      change ((epsilon canonical rs after entry exit).bind
        (fun next => some (⟨next, entry, exit⟩ : Nfa))) = _
      rw [epsilon_exact]
      rfl

theorem altArm_exact (rs : Resources) (arena : Arena) :
    altArm canonical rs arena [] = Compiler.atom Compiler.canonical rs arena .disconnected := by
  simp only [altArm, Compiler.atom, twoStates_exact]
  cases allocate rs arena with
  | none => rfl
  | some pair =>
    rcases pair with ⟨entry, front⟩
    cases h₂ : allocate rs front with
    | none =>
      simp only [Bind.bind, Option.bind_some, h₂, Option.bind_none]
    | some pair =>
      rcases pair with ⟨exit, after⟩
      simp only [Bind.bind, Option.bind_some, h₂]
      rfl

theorem atom_exact (rs : Resources) (arena : Arena) (kind : Kind) :
    atom canonical rs arena kind = Compiler.atom Compiler.canonical rs arena kind := by
  cases kind with
  | disconnected => exact altArm_exact rs arena
  | epsilon => exact emptyArm_exact rs arena
  | label set =>
    unfold atom
    apply labelArm_exact rs arena 12 13 (by decide) _ set
    simp [ConstructorRoute.clone, canonical, ConstructorRoute.canonical]

/-- The singleton proof uses the constructor body admitted by the same
image, with the same normal-return box witness as the existing builder. -/
theorem leaf_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (rs : Resources) (arena : Arena) (expr : Expr) (kind : Kind)
    (found : kindOf expr = some kind) :
    leaf p rs arena expr = Compiler.atom Compiler.canonical rs arena kind := by
  have singletonBody : ∃ ctor, ConstructorRoute.decode mir = some ctor := by
    unfold decode at ok
    simp only [Bind.bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, _, _, _, _, _, ctor, c, _⟩ := ok
    exact ⟨ctor, c⟩
  obtain ⟨ctor, cert⟩ := singletonBody
  rw [admitted ok]
  cases expr with
  | empty => cases found; exact emptyArm_exact rs arena
  | anchorStart => cases found; exact emptyArm_exact rs arena
  | anchorEnd => cases found; exact emptyArm_exact rs arena
  | charSet set span =>
    cases found
    change atom canonical rs arena (.label set) = _
    exact atom_exact rs arena _
  | literal ch span =>
    cases found
    change labelArm canonical rs arena 6 7 ⟨6,7⟩ (fun _ =>
      ConstructorRoute.literal ConstructorRoute.canonical (some Build.witness.address) ch) = _
    apply labelArm_exact rs arena 6 7 (by decide)
    rw [← ConstructorRoute.admitted cert]
    exact ConstructorRoute.literal_exact cert Build.witness ch
  | alt children span =>
    cases children with
    | nil => cases found; exact altArm_exact rs arena
    | cons _ _ => cases found
  | concat => cases found
  | «repeat» => cases found

end RegexRel.SourceMatch.Trust.AtomBlocks
