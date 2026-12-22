module

public import RegexRel.SourceMatch.Trust.Compiler
public import RegexRel.SourceRelation.Checked.CallRoute

/-! Interpret the sequence arms of the pinned Thompson builder. The child
builder, state allocator and epsilon writer are the reached call contracts.
The slice iterator owns a remaining suffix. Copies preserve its source and
moves remove the source local. A returned fragment keeps only its endpoints
and the live arena, so slice references and iterator cursor slots are local
to the reached call frame. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SequenceBlocks

open RustAstAdapter (Expr)
open RustNfaArena (Resources Arena Nfa)
open RustNfaBuilderLists (Builder)
open RustNfaBuilderPrimitives (allocate appendEpsilon)
open RegexRel.SourceRelation.Checked.CallRoute (scan)

set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

inductive Arm where
  | concat | alt
  deriving DecidableEq, Repr

def Arm.tag : Arm → Nat
  | .concat => 3
  | .alt => 4

inductive Arg where
  | copy (slot : Nat)
  | move (slot : Nat)
  deriving DecidableEq, Repr

inductive Operation where
  | kind (dst source : Nat)
  | vector (dst source : Nat) (arm : Arm)
  | discriminant (dst source : Nat)
  | transfer (dst : Nat) (arg : Arg)
  | borrow (dst owner : Nat)
  | someExpr (dst source : Nat)
  | fragmentField (dst source field : Nat)
  | setFragmentField (dst field : Nat) (arg : Arg)
  | fragment (dst start finish : Nat)
  deriving DecidableEq, Repr

inductive Call where
  | dereference (source : Arg)
  | sliceIterator (source : Arg)
  | iteratorValue (source : Arg)
  | iteratorVector (source : Arg)
  | next (reference : Arg)
  | child (owner expression : Arg)
  | empty (owner : Arg)
  | allocate (owner : Arg)
  | epsilon (owner source target : Arg)
  deriving DecidableEq, Repr

inductive Terminator where
  | go (target : Nat)
  | branch (tag : Arg) (targets : Compiler.Branch)
  | call (dst target : Nat) (call : Call)
  | return_
  deriving DecidableEq

structure Block where
  ops : List Operation
  term : Terminator
  deriving DecidableEq

structure Program where
  blocks : List (Nat × Block)
  deriving DecidableEq

def Program.at (p : Program) (pc : Nat) : Option Block :=
  (p.blocks.find? (fun row => row.1 = pc)).map Prod.snd

def branch (entries : List (Nat × Nat)) (otherwise : Nat) : Compiler.Branch :=
  ⟨entries, otherwise⟩

def canonical : Program := ⟨[
  (0, ⟨[.kind 3 2, .discriminant 4 3],
    .branch (.move 4) (branch [(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,7),(7,7)] 1)⟩),
  (3, ⟨[.vector 36 3 .alt], .call 37 29 (.allocate (.copy 1))⟩),
  (4, ⟨[.vector 16 3 .concat], .call 18 16 (.dereference (.copy 16))⟩),
  (16, ⟨[], .call 17 17 (.sliceIterator (.copy 18))⟩),
  (17, ⟨[.borrow 21 17], .call 20 18 (.next (.move 21))⟩),
  (18, ⟨[.discriminant 22 20], .branch (.move 22) (branch [(1,19),(0,20)] 1)⟩),
  (19, ⟨[.someExpr 19 20], .call 23 21 (.child (.copy 1) (.copy 19))⟩),
  (20, ⟨[], .call 0 38 (.empty (.copy 1))⟩),
  (21, ⟨[.transfer 25 (.move 17)], .call 24 22 (.iteratorValue (.move 25))⟩),
  (22, ⟨[.transfer 26 (.move 24)], .go 23⟩),
  (23, ⟨[.borrow 28 26], .call 27 24 (.next (.copy 28))⟩),
  (24, ⟨[.discriminant 29 27], .branch (.move 29) (branch [(0,26),(1,25)] 1)⟩),
  (25, ⟨[.someExpr 30 27], .call 31 27 (.child (.copy 1) (.copy 30))⟩),
  (26, ⟨[.transfer 0 (.copy 23)], .go 38⟩),
  (27, ⟨[.fragmentField 33 23 1, .fragmentField 34 31 0],
    .call 32 28 (.epsilon (.copy 1) (.move 33) (.move 34))⟩),
  (28, ⟨[.fragmentField 35 31 1, .setFragmentField 23 1 (.move 35)], .go 23⟩),
  (29, ⟨[], .call 38 30 (.allocate (.copy 1))⟩),
  (30, ⟨[], .call 39 31 (.iteratorVector (.copy 36))⟩),
  (31, ⟨[.transfer 40 (.move 39)], .go 32⟩),
  (32, ⟨[.borrow 42 40], .call 41 33 (.next (.copy 42))⟩),
  (33, ⟨[.discriminant 43 41], .branch (.move 43) (branch [(0,35),(1,34)] 1)⟩),
  (34, ⟨[.someExpr 44 41], .call 45 36 (.child (.copy 1) (.copy 44))⟩),
  (35, ⟨[.fragment 0 37 38], .go 38⟩),
  (36, ⟨[.fragmentField 47 45 0], .call 46 37 (.epsilon (.copy 1) (.copy 37) (.move 47))⟩),
  (37, ⟨[.fragmentField 49 45 1], .call 48 32 (.epsilon (.copy 1) (.move 49) (.copy 38))⟩),
  (38, ⟨[], .return_⟩)
]⟩

def slots (template block : String) : Option (List Nat) :=
  scan template.toList block.toList

/-- The return target and every local are read from the body text. Ownership
modes are part of the grammar, and unsupported changes fail decoding. -/
def readBlock (body : List String) (pc : Nat) : Option Block := do
  let text ← Compiler.blockAt body pc
  let fields := fun format => slots format text
  match pc with
  | 0 => do
    let [before, suffix] := text.splitOn "        switchInt(move _" | none
    let [a, b, c, d] ← slots r###"        _§ = &((*_§).0: ast::ExprKind);
        _§ = discriminant((*_§));
"### before | none
    let [operand, arms] := suffix.splitOn ") -> [" | none
    let [explicit, tail] := arms.splitOn ", otherwise: bb" | none
    let [fallback, ""] := tail.splitOn "];\n" | none
    let destinations ← (explicit.splitOn ", ").mapM Compiler.decodeEdge
    return ⟨[.kind a b, .discriminant c d], .branch (.move (← operand.toNat?))
      ⟨destinations, ← fallback.toNat?⟩⟩
  | 3 => do
    let [a, b, c, d, e] ← fields r###"        _§ = &(((*_§) as Alt).0: std::vec::Vec<ast::Expr>);
        _§ = nfa::Builder::state(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.vector a b .alt], .call c e (.allocate (.copy d))⟩
  | 4 => do
    let [a, b, c, d, e] ← fields r###"        _§ = &(((*_§) as Concat).0: std::vec::Vec<ast::Expr>);
        _§ = <Vec<Expr> as Deref>::deref(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.vector a b .concat], .call c e (.dereference (.copy d))⟩
  | 16 => do
    let [a, b, c] ← fields r###"        _§ = core::slice::<impl [Expr]>::iter(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[], .call a c (.sliceIterator (.copy b))⟩
  | 17 => do
    let [a, b, c, d, e] ← fields r###"        _§ = &mut _§;
        _§ = <std::slice::Iter<'_, Expr> as Iterator>::next(move _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.borrow a b], .call c e (.next (.move d))⟩
  | 18 => do
    let [before, suffix] := text.splitOn "        switchInt(move _" | none
    let [a, b] ← slots r###"        _§ = discriminant(_§);
"### before | none
    let [operand, arms] := suffix.splitOn ") -> [" | none
    let [explicit, tail] := arms.splitOn ", otherwise: bb" | none
    let [fallback, ""] := tail.splitOn "];\n" | none
    let destinations ← (explicit.splitOn ", ").mapM Compiler.decodeEdge
    return ⟨[.discriminant a b], .branch (.move (← operand.toNat?))
      ⟨destinations, ← fallback.toNat?⟩⟩
  | 19 => do
    let [a, b, c, d, e, f] ← fields r###"        _§ = copy ((_§ as Some).0: &ast::Expr);
        _§ = nfa::Builder::build(copy _§, copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.someExpr a b], .call c f (.child (.copy d) (.copy e))⟩
  | 20 => do
    let [a, b, c] ← fields r###"        _§ = nfa::Builder::empty(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[], .call a c (.empty (.copy b))⟩
  | 21 => do
    let [a, b, c, d, e] ← fields r###"        _§ = move _§;
        _§ = <std::slice::Iter<'_, Expr> as IntoIterator>::into_iter(move _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.transfer a (.move b)], .call c e (.iteratorValue (.move d))⟩
  | 22 => do
    let [a, b, c] ← fields r###"        _§ = move _§;
        goto -> bb§;
"### | none
    return ⟨[.transfer a (.move b)], .go c⟩
  | 23 => do
    let [a, b, c, d, e] ← fields r###"        _§ = &mut _§;
        _§ = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.borrow a b], .call c e (.next (.copy d))⟩
  | 24 => do
    let [before, suffix] := text.splitOn "        switchInt(move _" | none
    let [a, b] ← slots r###"        _§ = discriminant(_§);
"### before | none
    let [operand, arms] := suffix.splitOn ") -> [" | none
    let [explicit, tail] := arms.splitOn ", otherwise: bb" | none
    let [fallback, ""] := tail.splitOn "];\n" | none
    let destinations ← (explicit.splitOn ", ").mapM Compiler.decodeEdge
    return ⟨[.discriminant a b], .branch (.move (← operand.toNat?))
      ⟨destinations, ← fallback.toNat?⟩⟩
  | 25 => do
    let [a, b, c, d, e, f] ← fields r###"        _§ = copy ((_§ as Some).0: &ast::Expr);
        _§ = nfa::Builder::build(copy _§, copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.someExpr a b], .call c f (.child (.copy d) (.copy e))⟩
  | 26 => do
    let [a, b, c] ← fields r###"        _§ = copy _§;
        goto -> bb§;
"### | none
    return ⟨[.transfer a (.copy b)], .go c⟩
  | 27 => do
    let [a, b, c, d, e, f, g, h, i, j, k] ← fields r###"        _§ = copy (_§.§: usize);
        _§ = copy (_§.§: usize);
        _§ = nfa::Builder::epsilon(copy _§, move _§, move _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.fragmentField a b c, .fragmentField d e f], .call g k (.epsilon (.copy h) (.move i) (.move j))⟩
  | 28 => do
    let [a, b, c, d, e, f, g] ← fields r###"        _§ = copy (_§.§: usize);
        (_§.§: usize) = move _§;
        goto -> bb§;
"### | none
    return ⟨[.fragmentField a b c, .setFragmentField d e (.move f)], .go g⟩
  | 29 => do
    let [a, b, c] ← fields r###"        _§ = nfa::Builder::state(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[], .call a c (.allocate (.copy b))⟩
  | 30 => do
    let [a, b, c] ← fields r###"        _§ = <&Vec<Expr> as IntoIterator>::into_iter(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[], .call a c (.iteratorVector (.copy b))⟩
  | 31 => do
    let [a, b, c] ← fields r###"        _§ = move _§;
        goto -> bb§;
"### | none
    return ⟨[.transfer a (.move b)], .go c⟩
  | 32 => do
    let [a, b, c, d, e] ← fields r###"        _§ = &mut _§;
        _§ = <std::slice::Iter<'_, Expr> as Iterator>::next(copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.borrow a b], .call c e (.next (.copy d))⟩
  | 33 => do
    let [before, suffix] := text.splitOn "        switchInt(move _" | none
    let [a, b] ← slots r###"        _§ = discriminant(_§);
"### before | none
    let [operand, arms] := suffix.splitOn ") -> [" | none
    let [explicit, tail] := arms.splitOn ", otherwise: bb" | none
    let [fallback, ""] := tail.splitOn "];\n" | none
    let destinations ← (explicit.splitOn ", ").mapM Compiler.decodeEdge
    return ⟨[.discriminant a b], .branch (.move (← operand.toNat?))
      ⟨destinations, ← fallback.toNat?⟩⟩
  | 34 => do
    let [a, b, c, d, e, f] ← fields r###"        _§ = copy ((_§ as Some).0: &ast::Expr);
        _§ = nfa::Builder::build(copy _§, copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.someExpr a b], .call c f (.child (.copy d) (.copy e))⟩
  | 35 => do
    let [a, b, c, d] ← fields r###"        _§ = Fragment { start: copy _§, end: copy _§ };
        goto -> bb§;
"### | none
    return ⟨[.fragment a b c], .go d⟩
  | 36 => do
    let [a, b, c, d, e, f, g, h] ← fields r###"        _§ = copy (_§.§: usize);
        _§ = nfa::Builder::epsilon(copy _§, copy _§, move _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.fragmentField a b c], .call d h (.epsilon (.copy e) (.copy f) (.move g))⟩
  | 37 => do
    let [a, b, c, d, e, f, g, h] ← fields r###"        _§ = copy (_§.§: usize);
        _§ = nfa::Builder::epsilon(copy _§, move _§, copy _§) -> [return: bb§, unwind unreachable];
"### | none
    return ⟨[.fragmentField a b c], .call d h (.epsilon (.copy e) (.move f) (.copy g))⟩
  | 38 => do
    let [] ← fields r###"        return;
"### | none
    return ⟨[], .return_⟩
  | _ => none

def readProgram (mir : String) : Option Program := do
  let sites := Compiler.buildSites
  let (body, _) ← Artifact.readBody sites.header ((Artifact.rows mir).drop (sites.first - 1))
  let image := Artifact.rows body
  let blocks ← canonical.blocks.mapM fun (pc, _) => do
    pure (pc, ← readBlock image pc)
  return ⟨blocks⟩

def decode (mir : String) : Option Program := do
  let program ← readProgram mir
  if program = canonical then some program else none

theorem admitted {mir : String} {program : Program} (h : decode mir = some program) :
    program = canonical := by
  obtain ⟨parsed, _, result⟩ := Option.bind_eq_some_iff.mp h
  split at result
  · exact (Option.some.inj result).symm.trans (by assumption)
  · contradiction

inductive Value where
  | builder
  | root (arm : Arm) (children : List Expr)
  | kind (arm : Arm) (children : List Expr)
  | vector (children : List Expr)
  | slice (children : List Expr)
  | iterator (remaining : List Expr)
  | mutRef (owner : Nat)
  | item (value : Option Expr)
  | expr (value : Expr)
  | word (value : Nat)
  | fragment (start finish : Nat)
  | unit

/-- Only the arena is shared with child calls. Local slots belong to the
current builder invocation, including slice and iterator references. -/
structure Frame where
  arena : Arena
  locals : Nat → Option Value

def Frame.put (s : Frame) (slot : Nat) (value : Value) : Frame :=
  {s with locals := fun i => if i = slot then some value else s.locals i}

def Frame.erase (s : Frame) (slot : Nat) : Frame :=
  {s with locals := fun i => if i = slot then none else s.locals i}

def Frame.start (arena : Arena) (arm : Arm) (children : List Expr) : Frame :=
  ((⟨arena, fun _ => none⟩ : Frame).put 1 .builder).put 2 (.root arm children)

def Frame.arg (state : Frame) (arg : Arg) : Option (Value × Frame) := do
  match arg with
  | .copy slot => return (← state.locals slot, state)
  | .move slot => return (← state.locals slot, state.erase slot)

def Frame.ret (s : Frame) : Option Nfa := do
  let .fragment start finish ← s.locals 0 | none
  return ⟨s.arena, start, finish⟩

def fragField (start finish : Nat) : Nat → Option Nat
  | 0 => some start
  | 1 => some finish
  | _ => none

def setFragField (field start finish value : Nat) : Option Value :=
  match field with
  | 0 => some (.fragment value finish)
  | 1 => some (.fragment start value)
  | _ => none

def Operation.run (state : Frame) : Operation → Option Frame
  | .kind dst source => do
    let .root arm children ← state.locals source | none
    return state.put dst (.kind arm children)
  | .vector dst source arm => do
    let .kind actual children ← state.locals source | none
    if arm = actual then some (state.put dst (.vector children)) else none
  | .discriminant dst source => do
    let tag ← match ← state.locals source with
      | .kind arm _ => some arm.tag
      | .item item => some (if item.isSome then 1 else 0)
      | _ => none
    return state.put dst (.word tag)
  | .transfer dst arg => do
    let (value, next) ← state.arg arg
    return next.put dst value
  | .borrow dst owner => do
    let .iterator _ ← state.locals owner | none
    return state.put dst (.mutRef owner)
  | .someExpr dst source => do
    let .item (some item) ← state.locals source | none
    return state.put dst (.expr item)
  | .fragmentField dst source field => do
    let .fragment start finish ← state.locals source | none
    return state.put dst (.word (← fragField start finish field))
  | .setFragmentField dst field arg => do
    let (.word value, next) ← state.arg arg | none
    let .fragment start finish ← next.locals dst | none
    return next.put dst (← setFragField field start finish value)
  | .fragment dst start finish => do
    let .word first ← state.locals start | none
    let .word last ← state.locals finish | none
    return state.put dst (.fragment first last)

def runOps : List Operation → Frame → Option Frame
  | [], state => some state
  | op :: rest, state => (op.run state).bind (runOps rest)

def Call.run (build : Builder) (resources : Resources) (state : Frame) : Call → Option (Value × Frame)
  | .dereference arg => do
    let (.vector children, later) ← state.arg arg | none
    return (.slice children, later)
  | .sliceIterator arg => do
    let (.slice children, later) ← state.arg arg | none
    return (.iterator children, later)
  | .iteratorValue arg => do
    let (.iterator children, later) ← state.arg arg | none
    return (.iterator children, later)
  | .iteratorVector arg => do
    let (.vector children, later) ← state.arg arg | none
    return (.iterator children, later)
  | .next arg => do
    let (.mutRef owner, later) ← state.arg arg | none
    let .iterator remaining ← later.locals owner | none
    return (.item remaining.head?, later.put owner (.iterator remaining.tail))
  | .child owner expr => do
    let (.builder, before) ← state.arg owner | none
    let (.expr childExpr, before) ← before.arg expr | none
    let graph ← build resources before.arena childExpr
    return (.fragment graph.start graph.accept, {before with arena := graph.states})
  | .empty owner => do
    let (.builder, before) ← state.arg owner | none
    let graph ← Compiler.atom Compiler.canonical resources before.arena .epsilon
    return (.fragment graph.start graph.accept, {before with arena := graph.states})
  | .allocate owner => do
    let (.builder, before) ← state.arg owner | none
    let (slot, arena) ← RustNfaBuilderPrimitives.allocate resources before.arena
    return (.word slot, {before with arena})
  | .epsilon owner source target => do
    let (.builder, before) ← state.arg owner | none
    let (.word first, before) ← before.arg source | none
    let (.word second, before) ← before.arg target | none
    let arena ← appendEpsilon resources before.arena first second
    return (.unit, {before with arena})

inductive Step where
  | next (pc : Nat) (state : Frame)
  | returned (graph : Nfa)

def Terminator.run (build : Builder) (resources : Resources) (state : Frame) :
    Terminator → Option Step
  | .go pc => some (.next pc state)
  | .branch tag targets => do
    let (.word select, next) ← state.arg tag | none
    return .next (targets.select select) next
  | .call dst pc callee => do
    let (value,next) ← callee.run build resources state
    return .next pc (next.put dst value)
  | .return_ => state.ret.map .returned

def step (program : Program) (build : Builder) (resources : Resources)
    (pc : Nat) (state : Frame) : Option Step := do
  let block ← program.at pc
  let next ← runOps block.ops state
  block.term.run build resources next

/-- A chunk ends on return or at the next visit to either iterator header.
The executed header itself is included, so an empty suffix runs through its
None branch and return block. The number of graph children bounds chunks,
and the finite non-loop part of this body bounds blocks per chunk. -/
def chunk (program : Program) (build : Builder) (resources : Resources) :
    Nat → Nat → Frame → Option Step
  | 0, _, _ => none
  | fuel + 1, pc, state => do
    match ← step program build resources pc state with
    | .returned graph => return .returned graph
    | .next target next =>
      if target = 23 ∨ target = 32 then some (.next target next)
      else chunk program build resources fuel target next

def loop (program : Program) (build : Builder) (resources : Resources) :
    Nat → Nat → Frame → Option Nfa
  | 0, _, _ => none
  | fuel + 1, pc, state => do
    match ← chunk program build resources 6 pc state with
    | .returned graph => return graph
    | .next target next => loop program build resources fuel target next

def execute (program : Program) (build : Builder) (resources : Resources) (arena : Arena)
    (arm : Arm) (children : List Expr) : Option Nfa := do
  match ← chunk program build resources 9 0 (Frame.start arena arm children) with
  | .returned graph => return graph
  | .next target next => loop program build resources (children.length + 1) target next

def concat (program : Program) (build : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) : Option Nfa :=
  execute program build resources arena .concat children

def alt (program : Program) (build : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) : Option Nfa :=
  execute program build resources arena .alt children

@[local simp] private theorem at0 : canonical.at 0 = some ⟨[.kind 3 2, .discriminant 4 3],
    .branch (.move 4) (branch [(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,7),(7,7)] 1)⟩ := rfl
@[local simp] private theorem at3 : canonical.at 3 = some ⟨[.vector 36 3 .alt], .call 37 29 (.allocate (.copy 1))⟩ := rfl
@[local simp] private theorem at4 : canonical.at 4 = some ⟨[.vector 16 3 .concat], .call 18 16 (.dereference (.copy 16))⟩ := rfl
@[local simp] private theorem at16 : canonical.at 16 = some ⟨[], .call 17 17 (.sliceIterator (.copy 18))⟩ := rfl
@[local simp] private theorem at17 : canonical.at 17 = some ⟨[.borrow 21 17], .call 20 18 (.next (.move 21))⟩ := rfl
@[local simp] private theorem at18 : canonical.at 18 = some ⟨[.discriminant 22 20], .branch (.move 22) (branch [(1,19),(0,20)] 1)⟩ := rfl
@[local simp] private theorem at19 : canonical.at 19 = some ⟨[.someExpr 19 20], .call 23 21 (.child (.copy 1) (.copy 19))⟩ := rfl
@[local simp] private theorem at20 : canonical.at 20 = some ⟨[], .call 0 38 (.empty (.copy 1))⟩ := rfl
@[local simp] private theorem at21 : canonical.at 21 = some ⟨[.transfer 25 (.move 17)], .call 24 22 (.iteratorValue (.move 25))⟩ := rfl
@[local simp] private theorem at22 : canonical.at 22 = some ⟨[.transfer 26 (.move 24)], .go 23⟩ := rfl
@[local simp] private theorem at23 : canonical.at 23 = some ⟨[.borrow 28 26], .call 27 24 (.next (.copy 28))⟩ := rfl
@[local simp] private theorem at24 : canonical.at 24 = some ⟨[.discriminant 29 27], .branch (.move 29) (branch [(0,26),(1,25)] 1)⟩ := rfl
@[local simp] private theorem at25 : canonical.at 25 = some ⟨[.someExpr 30 27], .call 31 27 (.child (.copy 1) (.copy 30))⟩ := rfl
@[local simp] private theorem at26 : canonical.at 26 = some ⟨[.transfer 0 (.copy 23)], .go 38⟩ := rfl
@[local simp] private theorem at27 : canonical.at 27 = some ⟨[.fragmentField 33 23 1, .fragmentField 34 31 0],
    .call 32 28 (.epsilon (.copy 1) (.move 33) (.move 34))⟩ := rfl
@[local simp] private theorem at28 : canonical.at 28 = some ⟨[.fragmentField 35 31 1, .setFragmentField 23 1 (.move 35)], .go 23⟩ := rfl
@[local simp] private theorem at29 : canonical.at 29 = some ⟨[], .call 38 30 (.allocate (.copy 1))⟩ := rfl
@[local simp] private theorem at30 : canonical.at 30 = some ⟨[], .call 39 31 (.iteratorVector (.copy 36))⟩ := rfl
@[local simp] private theorem at31 : canonical.at 31 = some ⟨[.transfer 40 (.move 39)], .go 32⟩ := rfl
@[local simp] private theorem at32 : canonical.at 32 = some ⟨[.borrow 42 40], .call 41 33 (.next (.copy 42))⟩ := rfl
@[local simp] private theorem at33 : canonical.at 33 = some ⟨[.discriminant 43 41], .branch (.move 43) (branch [(0,35),(1,34)] 1)⟩ := rfl
@[local simp] private theorem at34 : canonical.at 34 = some ⟨[.someExpr 44 41], .call 45 36 (.child (.copy 1) (.copy 44))⟩ := rfl
@[local simp] private theorem at35 : canonical.at 35 = some ⟨[.fragment 0 37 38], .go 38⟩ := rfl
@[local simp] private theorem at36 : canonical.at 36 = some ⟨[.fragmentField 47 45 0], .call 46 37 (.epsilon (.copy 1) (.copy 37) (.move 47))⟩ := rfl
@[local simp] private theorem at37 : canonical.at 37 = some ⟨[.fragmentField 49 45 1], .call 48 32 (.epsilon (.copy 1) (.move 49) (.copy 38))⟩ := rfl
@[local simp] private theorem at38 : canonical.at 38 = some ⟨[], .return_⟩ := rfl

@[local simp] private theorem readPut (state : Frame) (slot query : Nat) (value : Value) :
    (state.put slot value).locals query =
      if query = slot then some value else state.locals query := rfl

@[local simp] private theorem readErase (state : Frame) (slot query : Nat) :
    (state.erase slot).locals query =
      if query = slot then none else state.locals query := rfl

@[local simp] private theorem arenaPut (state : Frame) (slot : Nat) (value : Value) :
    (state.put slot value).arena = state.arena := rfl

@[local simp] private theorem arenaErase (state : Frame) (slot : Nat) :
    (state.erase slot).arena = state.arena := rfl

private theorem concat_loop (build : Builder) (resources : Resources) (children : List Expr)
    (state : Frame) (start finish : Nat)
    (builder : state.locals 1 = some .builder)
    (cursor : state.locals 26 = some (.iterator children))
    (fragment : state.locals 23 = some (.fragment start finish)) :
    loop canonical build resources (children.length + 2) 23 state =
      Compiler.concatRest Compiler.canonical build resources ⟨state.arena, start, finish⟩ children := by
  induction children generalizing state start finish with
  | nil =>
    change loop canonical build resources 2 23 state = some ⟨state.arena, start, finish⟩
    rw [loop]
    repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
      Frame.arg, Frame.ret, branch, Compiler.Branch.select, cursor, fragment])
  | cons child rest ih =>
    change loop canonical build resources ((rest.length + 2) + 1) 23 state = _
    rw [loop, Compiler.concatRest]
    simp only [show Compiler.canonical.concatTail.select 1 = 25 by rfl, ↓reduceIte]
    cases built : build resources state.arena child with
    | none =>
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.arg, branch, Compiler.Branch.select, cursor, builder, built])
    | some childGraph =>
      cases written : appendEpsilon resources childGraph.states finish childGraph.start with
      | none =>
        repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
          Frame.arg, branch, Compiler.Branch.select, cursor, builder, fragment, fragField, written, built])
      | some states =>
        repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
          Frame.arg, branch, Compiler.Branch.select, cursor, builder, fragment, fragField, setFragField,
          written, built])
        apply ih <;> simp [builder]

private theorem alt_loop (build : Builder) (resources : Resources) (children : List Expr)
    (state : Frame) (start finish : Nat)
    (builder : state.locals 1 = some .builder)
    (cursor : state.locals 40 = some (.iterator children))
    (entry : state.locals 37 = some (.word start))
    (exit : state.locals 38 = some (.word finish)) :
    loop canonical build resources (children.length + 1) 32 state =
      Compiler.altRest Compiler.canonical build resources ⟨state.arena, start, finish⟩ children := by
  induction children generalizing state start finish with
  | nil =>
    change loop canonical build resources 1 32 state = some ⟨state.arena, start, finish⟩
    rw [loop]
    repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
      Frame.arg, Frame.ret, branch, Compiler.Branch.select, cursor, entry, exit])
  | cons child rest ih =>
    change loop canonical build resources ((rest.length + 1) + 1) 32 state = _
    rw [loop, Compiler.altRest]
    simp only [show Compiler.canonical.altTail.select 1 = 34 by rfl, ↓reduceIte]
    cases built : build resources state.arena child with
    | none =>
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.arg, branch, Compiler.Branch.select, cursor, builder, built])
    | some childGraph =>
      cases entered : appendEpsilon resources childGraph.states start childGraph.start with
      | none =>
        repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
          Frame.arg, branch, Compiler.Branch.select, cursor, builder, entry, fragField, entered, built])
      | some inward =>
        cases exited : appendEpsilon resources inward childGraph.accept finish with
        | none =>
          repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run, Frame.arg,
            branch, Compiler.Branch.select, cursor, builder, entry, exit, fragField, entered, exited, built])
        | some states =>
          repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run, Frame.arg,
            branch, Compiler.Branch.select, cursor, builder, entry, exit, fragField, entered, exited, built])
          apply ih <;> simp [builder, entry, exit]

theorem concat_exact (build : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) :
    concat canonical build resources arena children =
      Compiler.concat Compiler.canonical build resources arena children := by
  cases children with
  | nil =>
    change concat canonical build resources arena [] =
      Compiler.atom Compiler.canonical resources arena .epsilon
    cases empty : Compiler.atom Compiler.canonical resources arena .epsilon with
    | none =>
      simp only [concat, execute]
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.start, Frame.arg, Frame.ret, branch, Compiler.Branch.select, Arm.tag, empty])
    | some graph =>
      simp only [concat, execute]
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.start, Frame.arg, Frame.ret, branch, Compiler.Branch.select, Arm.tag, empty])
  | cons child rest =>
    rw [Compiler.concat]
    simp only [show Compiler.canonical.concatFirst.select 1 = 19 by rfl, ↓reduceIte]
    cases built : build resources arena child with
    | none =>
      simp only [concat, execute]
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.start, Frame.arg, branch, Compiler.Branch.select, Arm.tag, built])
    | some graph =>
      simp only [concat, execute]
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.start, Frame.arg, branch, Compiler.Branch.select, Arm.tag, built])
      apply concat_loop <;> simp

theorem alt_exact (build : Builder) (resources : Resources) (arena : Arena)
    (children : List Expr) :
    alt canonical build resources arena children =
      Compiler.alt Compiler.canonical build resources arena children := by
  unfold Compiler.alt
  cases allocated : allocate resources arena with
  | none =>
    simp only [alt, execute]
    repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
      Frame.start, Frame.arg, branch, Compiler.Branch.select, Arm.tag, allocated])
  | some first =>
    obtain ⟨entry, firstArena⟩ := first
    cases allocatedAgain : allocate resources firstArena with
    | none =>
      simp only [alt, execute]
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.start, Frame.arg, branch, Compiler.Branch.select, Arm.tag, allocated, allocatedAgain])
    | some last =>
      obtain ⟨exit, pairArena⟩ := last
      simp only [alt, execute]
      repeat (rw [chunk]; simp [step, runOps, Operation.run, Terminator.run, Call.run,
        Frame.start, Frame.arg, branch, Compiler.Branch.select, Arm.tag, allocated, allocatedAgain])
      apply alt_loop <;> simp

end RegexRel.SourceMatch.Trust.SequenceBlocks
