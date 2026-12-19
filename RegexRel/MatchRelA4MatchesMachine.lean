module

public import RegexRel.MatchRelA4Wired

@[expose] public section

namespace RegexRel.MatchRelA4Matches

open RustNfaArena (Nfa)
open MatchRelA4 (Exit Observation)
open MatchRelA1Image (RawImage)

/-- Operands carry their register and copy or move mode. -/
inductive Operand where
  | copy (reg : Nat)
  | move (reg : Nat)
  deriving DecidableEq, Repr

inductive Rvalue where
  | operand (op : Operand)
  | borrow (reg : Nat) (mutable : Bool)
  | discriminant (reg : Nat)
  | optionPayload (reg field : Nat)
  | bool (b : Bool)
  deriving DecidableEq, Repr

inductive Callee where
  | start | chars | intoIter | nextChar | derefVec | advance | isEmpty | accept
  deriving DecidableEq, Repr

inductive Terminator where
  | jump (pc : Nat)
  | call (out : Nat) (callee : Callee) (args : List Operand) (next : Nat)
  | drop (reg next : Nat)
  | branch (op : Operand) (cases : List (Nat × Nat)) (fallback : Nat)
  | unreachable
  | ret
  deriving DecidableEq, Repr

def Terminator.targets : Terminator → List Nat
  | .jump pc => [pc]
  | .call _ _ _ next | .drop _ next => [next]
  | .branch _ cases fallback => fallback :: cases.map Prod.snd
  | .unreachable | .ret => []

structure Block where
  assignments : List (Nat × Rvalue)
  terminator : Terminator
  deriving DecidableEq, Repr

def programClosed (program : List Block) : Bool :=
  !program.isEmpty && program.all fun b =>
    b.terminator.targets.all fun target => target < program.length

theorem closed_program_jump {program : List Block} (closed : programClosed program = true)
    {block : Block} (present : block ∈ program) (target : Nat)
    (reached : target ∈ block.terminator.targets) :
    ∃ next, program[target]? = some next := by
  simp only [programClosed, Bool.and_eq_true] at closed
  have all := closed.2
  have inRange := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all _ present) _ reached)
  exact ⟨program[target], List.getElem?_eq_getElem inRange⟩

/-- The NFA call boundaries accept independent implementations. -/
structure Methods where
  start : Nfa → Nat → Option (List Nat)
  advance : Nfa → Nat → List Nat → Scalar → Option (List Nat)
  accept : Nfa → List Nat → Option Bool

def modelMethods (image : RawImage) : Methods :=
  ⟨RustNfaStep.startSubset, MatchRelA4.evalMove image, RustNfaSubset.accepting⟩

inductive Origin where
  | literal
  | acceptance
  deriving DecidableEq, Repr

/-- Provenance and visits instrument the Boolean return. -/
structure Result where
  value : Bool
  origin : Origin
  visits : Nat
  deriving DecidableEq, Repr

def Result.observe (r : Result) : Option Observation :=
  match r.origin, r.value with
  | .literal, false => some ⟨.emptied, r.visits⟩
  | .literal, true => none
  | .acceptance, b => some ⟨.tested b, r.visits⟩

def resultOf (visits : Nat) (o : Observation) : Result :=
  match o.exit with
  | .emptied => ⟨false, .literal, visits + o.visits⟩
  | .tested b => ⟨b, .acceptance, visits + o.visits⟩

theorem result_observes (o : Observation) : (resultOf 0 o).observe = some o := by
  rcases o with ⟨exit, visits⟩
  cases exit <;> simp [resultOf, Result.observe]

inductive Value where
  | receiver
  | subject (word : List Scalar)
  | chars (suffix : List Scalar)
  | charOption (ch : Option Scalar)
  | scalar (ch : Scalar)
  | tag (discriminant : Nat)
  | vector (ids : List Nat)
  | slice (ids : List Nat)
  | reference (reg : Nat) (mutable : Bool)
  | bool (value : Bool)

structure Frame where
  regs : Nat → Option Value
  visits : Nat
  origin : Origin

def Frame.write (s : Frame) (i : Nat) (v : Value) : Frame :=
  {s with regs := fun j => if j = i then some v else s.regs j}

def Frame.clear (s : Frame) (i : Nat) : Frame :=
  {s with regs := fun j => if j = i then none else s.regs j}

def Frame.visit (s : Frame) : Frame := {s with visits := s.visits + 1}

def Frame.setOrigin (s : Frame) (origin : Origin) : Frame := {s with origin}

@[simp] theorem Frame.read_write (s : Frame) (i j : Nat) (v : Value) :
    (s.write i v).regs j = if j = i then some v else s.regs j := rfl

@[simp] theorem Frame.read_clear (s : Frame) (i j : Nat) :
    (s.clear i).regs j = if j = i then none else s.regs j := rfl

@[simp] theorem Frame.read_visit (s : Frame) (j : Nat) : s.visit.regs j = s.regs j := rfl

@[simp] theorem Frame.read_set_origin (s : Frame) (origin : Origin) (j : Nat) :
    (s.setOrigin origin).regs j = s.regs j := rfl

@[simp] theorem Frame.visits_write (s : Frame) (i : Nat) (v : Value) :
    (s.write i v).visits = s.visits := rfl

@[simp] theorem Frame.visits_clear (s : Frame) (i : Nat) :
    (s.clear i).visits = s.visits := rfl

@[simp] theorem Frame.visits_visit (s : Frame) : s.visit.visits = s.visits + 1 := rfl

@[simp] theorem Frame.visits_set_origin (s : Frame) (origin : Origin) :
    (s.setOrigin origin).visits = s.visits := rfl

@[simp] theorem Frame.origin_write (s : Frame) (i : Nat) (v : Value) :
    (s.write i v).origin = s.origin := rfl

@[simp] theorem Frame.origin_clear (s : Frame) (i : Nat) :
    (s.clear i).origin = s.origin := rfl

@[simp] theorem Frame.origin_set (s : Frame) (origin : Origin) :
    (s.setOrigin origin).origin = origin := rfl

def Frame.writeResult (s : Frame) (i : Nat) (v : Value) (origin : Origin) : Frame :=
  let s' := s.write i v
  if i = 0 then s'.setOrigin origin else s'

def initialFrame (word : List Scalar) : Frame :=
  ⟨fun i => if i = 1 then some .receiver else if i = 2 then some (.subject word) else none,
    0, .literal⟩

def evalOperand (s : Frame) : Operand → Option (Value × Frame)
  | .copy i => (s.regs i).map fun v => (v, s)
  | .move i => (s.regs i).map fun v => (v, s.clear i)

def evalOperands : Frame → List Operand → Option (List Value × Frame)
  | s, [] => some ([], s)
  | s, op :: ops => do
    let (v, s') ← evalOperand s op
    let (vs, out) ← evalOperands s' ops
    return (v :: vs, out)

def evalAssignment (s : Frame) (out : Nat) : Rvalue → Option Frame
  | .operand op => (evalOperand s op).map fun (v, s') => s'.write out v
  | .borrow i mutable => (s.regs i).map fun _ => s.write out (.reference i mutable)
  | .discriminant i => do
    let .charOption ch ← s.regs i | none
    return s.write out (.tag (if ch.isSome then 1 else 0))
  | .optionPayload i 0 => do
    let .charOption (some ch) ← s.regs i | none
    return s.write out (.scalar ch)
  | .optionPayload _ (_ + 1) => none
  | .bool b => some (s.writeResult out (.bool b) .literal)

def evalAssignments : Frame → List (Nat × Rvalue) → Option Frame
  | s, [] => some s
  | s, (out, rhs) :: rest => (evalAssignment s out rhs).bind fun s' => evalAssignments s' rest

/-- The iterator state is the remaining decoded scalar sequence. A vector
reference observes a live local. A slice is passed as its element sequence. -/
def evalCall (m : Methods) (g : Nfa) (slots : Nat) (s : Frame) :
    Callee → List Value → Option (Value × Frame)
  | .start, [.receiver] => (m.start g slots).map fun ids => (.vector ids, s)
  | .chars, [.subject word] => some (.chars word, s)
  | .intoIter, [.chars word] => some (.chars word, s)
  | .nextChar, [.reference i true] => do
    let .chars word ← s.regs i | none
    match word with
    | [] => some (.charOption none, s)
    | c :: cs =>
      some (.charOption (some c), (s.write i (.chars cs)).visit)
  | .derefVec, [.reference i false] => do
    let .vector ids ← s.regs i | none
    return (.slice ids, s)
  | .advance, [.receiver, .slice ids, .scalar c] =>
    (m.advance g slots ids c).map fun next => (.vector next, s)
  | .isEmpty, [.reference i false] => do
    let .vector ids ← s.regs i | none
    return (.bool ids.isEmpty, s)
  | .accept, [.receiver, .slice ids] => (m.accept g ids).map fun b => (.bool b, s)
  | _, _ => none

inductive Control where
  | go (pc : Nat) (frame : Frame)
  | done (result : Result)

def evalBranch (cases : List (Nat × Nat)) (fallback : Nat) (value : Value) : Option Nat :=
  match value with
  | .tag n => some ((cases.lookup n).getD fallback)
  | .bool b => some ((cases.lookup (if b then 1 else 0)).getD fallback)
  | _ => none

def evalTerminator (m : Methods) (g : Nfa) (slots : Nat) (s : Frame) :
    Terminator → Option Control
  | .jump pc => some (.go pc s)
  | .call out method args next => do
    let (values, s') ← evalOperands s args
    let (v, outFrame) ← evalCall m g slots s' method values
    let outFrame := if method = .accept then outFrame.writeResult out v .acceptance else outFrame.write out v
    return .go next outFrame
  | .drop reg next => do
    let .vector _ ← s.regs reg | none
    return .go next (s.clear reg)
  | .branch op cases fallback => do
    let (value, s') ← evalOperand s op
    let pc ← evalBranch cases fallback value
    return .go pc s'
  | .unreachable => none
  | .ret => do
    let .bool b ← s.regs 0 | none
    return .done ⟨b, s.origin, s.visits⟩

def evalBlock (m : Methods) (g : Nfa) (slots : Nat) (s : Frame) (b : Block) :
    Option Control :=
  (evalAssignments s b.assignments).bind fun out => evalTerminator m g slots out b.terminator

def evalAt (program : List Block) (m : Methods) (g : Nfa) (slots pc : Nat) (s : Frame) :
    Option Control := program[pc]?.bind (evalBlock m g slots s)

def continueFrom (resume : Nat → Frame → Option Result) : Option Control → Option Result
  | none => none
  | some (.go next updated) => resume next updated
  | some (.done result) => some result

def run (program : List Block) (m : Methods) (g : Nfa) (slots : Nat) :
    Nat → Nat → Frame → Option Result
  | 0, _, _ => none
  | fuel + 1, pc, s =>
    continueFrom (run program m g slots fuel) (evalAt program m g slots pc s)

theorem run_successor (program : List Block) (m : Methods) (g : Nfa)
    (slots fuel pc : Nat) (s : Frame) :
    run program m g slots (fuel + 1) pc s =
      continueFrom (run program m g slots fuel) (evalAt program m g slots pc s) := rfl

def loopFuel : List Scalar → Nat
  | [] => 6
  | _ :: tail => loopFuel tail + 7

def execute (program : List Block) (m : Methods) (g : Nfa) (slots : Nat) (word : List Scalar) :
    Option Result :=
  run program m g slots (loopFuel word + 4) 0 (initialFrame word)

end RegexRel.MatchRelA4Matches
