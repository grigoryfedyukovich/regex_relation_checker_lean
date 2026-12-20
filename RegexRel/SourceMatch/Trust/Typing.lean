module

public import RegexRel.SourceMatch.Trust.Decode

@[expose] public section
namespace RegexRel.SourceMatch.Trust

open MatchRelA4Matches (Operand Rvalue Callee Terminator Block)

abbrev Locals := List (Nat × LocalType)

inductive Boundary where
  | firstParty (line : Nat)
  | library
  deriving DecidableEq, Repr

structure Contract where
  target : Callee
  inputs : List LocalType
  output : LocalType
  boundary : Boundary
  deriving DecidableEq, Repr

/-- First-party line numbers resolve the three printed NFA method symbols
against the admitted library MIR. Their implementations remain call parameters. -/
def matchesContracts : List Contract :=
  [⟨.start, [.receiver], .vector, .firstParty 51490⟩,
   ⟨.chars, [.subject], .iterator, .library⟩,
   ⟨.intoIter, [.iterator], .iterator, .library⟩,
   ⟨.nextChar, [.iteratorMut], .optionChar, .library⟩,
   ⟨.derefVec, [.vectorRef], .slice, .library⟩,
   ⟨.advance, [.receiver, .slice, .char], .vector, .firstParty 51507⟩,
   ⟨.isEmpty, [.vectorRef], .boolean, .library⟩,
   ⟨.accept, [.receiver, .slice], .boolean, .firstParty 51675⟩]

def checkOperand (locals : Locals) (reborrow : Bool) : Operand → Option LocalType
  | .move i => locals.lookup i
  | .copy i => do
    let ty ← locals.lookup i
    match ty with
    | .vector | .iterator => none
    | .iteratorMut => if reborrow then some ty else none
    | _ => some ty

/-- The printed Some payload is a copy of field 0 at type char. The
discriminant type is isize and the semantic cases are None = 0, Some = 1. -/
def infer (locals : Locals) : Rvalue → Option LocalType
  | .operand operand => checkOperand locals false operand
  | .borrow i true => if locals.lookup i == some .iterator then some .iteratorMut else none
  | .borrow i false => if locals.lookup i == some .vector then some .vectorRef else none
  | .discriminant i => if locals.lookup i == some .optionChar then some .tag else none
  | .optionPayload i field =>
    if locals.lookup i == some .optionChar && field == 0 then some .char else none
  | .bool _ => some .boolean

def checkAssignment (locals : Locals) (assignment : Nat × Rvalue) : Bool :=
  match infer locals assignment.2 with
  | some ty => locals.lookup assignment.1 == some ty
  | none => false

def checkBranch (locals : Locals) (op : Operand) (cases : List (Nat × Nat)) : Bool :=
  (checkOperand locals false op == some .tag || checkOperand locals false op == some .boolean) &&
  cases.all (fun arm => arm.1 ≤ 1) && decide ((cases.map Prod.fst).Nodup)

def checkTerminator (locals : Locals) (contracts : List Contract) : Terminator → Bool
  | .jump _ | .unreachable => true
  | .ret => locals.lookup 0 == some .boolean
  | .drop reg _ => locals.lookup reg == some .vector
  | .branch op cases _ => checkBranch locals op cases
  | .call out target args _ =>
    match contracts.find? (·.target == target) with
    | none => false
    | some contract =>
      args.mapM (checkOperand locals (target == .nextChar)) == some contract.inputs &&
      locals.lookup out == some contract.output

def checkBlock (locals : Locals) (contracts : List Contract) (block : Block) : Bool :=
  block.assignments.all (checkAssignment locals) && checkTerminator locals contracts block.terminator

def checkProgram (locals : Locals) (contracts : List Contract) (program : List Block) : Bool :=
  decide ((locals.map Prod.fst).Nodup) && decide ((contracts.map Contract.target).Nodup) &&
  MatchRelA4Matches.programClosed program && program.all (checkBlock locals contracts)

theorem checkAssignment_types {locals a} (checked : checkAssignment locals a = true) :
    ∃ ty, infer locals a.2 = some ty ∧ locals.lookup a.1 = some ty := by
  cases inferred : infer locals a.2 with
  | none => simp [checkAssignment, inferred] at checked
  | some ty => exact ⟨ty, rfl, by simpa [checkAssignment, inferred] using checked⟩

theorem checkCall_types {locals contracts out target args next}
    (checked : checkTerminator locals contracts (.call out target args next) = true) :
    ∃ contract ∈ contracts, contract.target = target ∧
      args.mapM (checkOperand locals (target == .nextChar)) = some contract.inputs ∧
      locals.lookup out = some contract.output := by
  cases found : contracts.find? (·.target == target) with
  | none => simp [checkTerminator, found] at checked
  | some contract =>
    have mem := List.mem_of_find?_eq_some found
    have named := List.find?_some found
    simp only [checkTerminator, found, beq_iff_eq, Bool.and_eq_true] at checked
    exact ⟨contract, mem, beq_iff_eq.mp named, checked⟩

theorem checkProgram_block {locals contracts program block}
    (checked : checkProgram locals contracts program = true) (mem : block ∈ program) :
    checkBlock locals contracts block = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ mem

theorem checkProgram_targets {locals contracts program block i}
    (checked : checkProgram locals contracts program = true) (mem : block ∈ program)
    (target : i ∈ block.terminator.targets) :
    ∃ successor, program[i]? = some successor :=
  MatchRelA4Matches.closed_program_jump
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2 mem i target

theorem checkProgram_calls {locals contracts program block out target args next}
    (checked : checkProgram locals contracts program = true) (mem : block ∈ program)
    (call : block.terminator = .call out target args next) :
    ∃ contract ∈ contracts, contract.target = target ∧
      args.mapM (checkOperand locals (target == .nextChar)) = some contract.inputs ∧
      locals.lookup out = some contract.output := by
  have typed := (Bool.and_eq_true_iff.mp (checkProgram_block checked mem)).2
  rw [call] at typed
  exact checkCall_types typed

theorem checkProgram_payload {locals contracts program block destination source field}
    (checked : checkProgram locals contracts program = true) (mem : block ∈ program)
    (projected : (destination, Rvalue.optionPayload source field) ∈ block.assignments) :
    locals.lookup source = some .optionChar ∧ field = 0 ∧
      locals.lookup destination = some .char := by
  have assigns := (Bool.and_eq_true_iff.mp (checkProgram_block checked mem)).1
  obtain ⟨ty, inferred, assigned⟩ :=
    checkAssignment_types (List.all_eq_true.mp assigns _ projected)
  simp only [infer] at inferred
  split at inferred
  · rename_i safe
    have shape : locals.lookup source = some LocalType.optionChar ∧ field = 0 := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using safe
    obtain rfl := Option.some.inj inferred.symm
    exact ⟨shape.1, shape.2, assigned⟩
  · contradiction

theorem checkProgram_drop {locals contracts program block register next}
    (checked : checkProgram locals contracts program = true) (mem : block ∈ program)
    (drop : block.terminator = .drop register next) :
    locals.lookup register = some .vector := by
  have typed := (Bool.and_eq_true_iff.mp (checkProgram_block checked mem)).2
  simpa only [drop, checkTerminator, beq_iff_eq] using typed

theorem reject_missing_call {locals contracts program block out target args next}
    (mem : block ∈ program) (call : block.terminator = .call out target args next)
    (missing : ∀ c ∈ contracts, c.target ≠ target) :
    checkProgram locals contracts program = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  obtain ⟨c, inside, named, _⟩ := checkProgram_calls checked mem call
  exact missing c inside named

end RegexRel.SourceMatch.Trust
