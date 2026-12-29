import RegexRel.OneReader.ValueAccessTrace

/-! Raw MIR access evidence, before copy/move distinctions and local
types are erased by lowering. This is a record of reached syntax,
resolved value places and operation kinds, not a Rust ownership proof.
In particular a MIR move operand is a candidate for an owned move;
Copy-typed operands and compiler temporaries must not be classified
as ownership transfers merely because the text says move. -/
namespace RegexRel.OneReader.ValueMemory

inductive AccessMode where
  | copy (retag : Bool)
  | moveCandidate
  | borrow (kind : RefKind)
  | tagRead
  | write
  | drop
  deriving DecidableEq, Repr

structure Access where
  mode : AccessMode
  place : Place
  sourceType : Option String
  target : Option Target
  ordinary : Bool
  deriving DecidableEq, Repr

def placeType (locals : Nat → Option String) (p : Place) : Option String :=
  match p.path.getLast? with
  | none => locals p.base
  | some (.field _ ty) => some ty
  | _ => none

def Access.at (locals : Nat → Option String) (s : Store) (kind : AccessMode) (p : Place) : Access :=
  let resolved := p.core.bind (locate s)
  ⟨kind,p,placeType locals p,resolved.map (fun (owner,path) => ⟨owner,path⟩),
    (p.core.bind (ordinaryLocate s)).isSome⟩

def Access.ordinaryTarget (a : Access) : Option Target :=
  if a.ordinary then a.target else none

theorem Access.at_ordinary {locals s mode p t}
    (ordinary : (Access.at locals s mode p).ordinaryTarget = some t) :
    ∃ loc, p.core = some loc ∧ ordinaryLocate s loc = some (t.owner,t.path) ∧
      locate s loc = some (t.owner,t.path) := by
  unfold Access.ordinaryTarget Access.at at ordinary
  cases lowered : p.core with
  | none => simp [lowered] at ordinary
  | some loc =>
    cases resolved : ordinaryLocate s loc with
    | none => simp [lowered,resolved] at ordinary
    | some pair =>
      have sound := ordinaryLocate_sound resolved
      rcases pair with ⟨owner,path⟩
      simp [lowered,resolved,sound] at ordinary
      subst t
      exact ⟨loc,rfl,resolved,sound⟩

def operandAccesses (locals : Nat → Option String) (s : Store) : Operand → List Access
  | .copy b p => [Access.at locals s (.copy b) p]
  | .move p => [Access.at locals s .moveCandidate p]
  | .const _ | .item _ => []

def operandListAccesses (locals : Nat → Option String) (s : Store) (args : List Operand) : List Access :=
  args.flatMap (operandAccesses locals s)

def rvalueAccesses (locals : Nat → Option String) (s : Store) : Rvalue → List Access
  | .use a | .cast a _ _ => operandAccesses locals s a
  | .op _ args => operandListAccesses locals s args
  | .make _ _ args => operandListAccesses locals s (args.map Prod.snd)
  | .ref k p => [Access.at locals s (.borrow k) p]
  | .discriminant p => [Access.at locals s .tagRead p]

def assignAccesses (locals : Nat → Option String) (s : Store) (a : Assign) : List Access :=
  rvalueAccesses locals s a.value ++ [Access.at locals s .write a.dest]

def termReads (locals : Nat → Option String) (s : Store) : Term → List Access
  | .switch a _ | .check _ a _ _ _ => operandAccesses locals s a
  | .call _ _ args (some _) => operandListAccesses locals s args
  | .drop p _ => [Access.at locals s .drop p]
  | _ => []

def termWrites (locals : Nat → Option String) (s : Store) : Term → List Access
  | .call d _ _ (some _) => [Access.at locals s .write d]
  | _ => []

/-- An assertion failure's diagnostic operands are not read on its
successful edge. The actual predicate is included; formatting a failing
assertion is outside these successful-route traces. -/
theorem termReads_check (locals : Nat → Option String) (s : Store) (want : Bool)
    (a : Operand) (message : List Operand) (text : String) (pc : Nat) :
    termReads locals s (.check want a message text pc) = operandAccesses locals s a := rfl

theorem operand_move_candidate (locals : Nat → Option String) (s : Store) (p : Place) :
    operandAccesses locals s (.move p) = [Access.at locals s .moveCandidate p] := rfl

end RegexRel.OneReader.ValueMemory
