module

public import RegexRel.SourceRelation.Checked.Inventory

/-! A partial storage and call-frame interpreter. Its pinned slice covers the
unary worker's key construction, first-party Clone frame, hash-set insert,
return dispatch, and duplicate drop. The external primitives interpret the
value effects of vector clone, insertion, and drop. They carry no claims about
the allocator, hashing schedule, raw pointers, or the full Rust borrow rules.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.StorageFrames

open RegexRel.SourceRelation.Checked
open SourceMatch.Artifact (rows join)

inductive Function where
  | worker | cloneKey
  deriving DecidableEq, BEq, Repr

inductive Projection where
  | whole | keyField (field : Nat)
  deriving DecidableEq, Repr

structure Ref where
  frame : Nat
  reg : Nat
  epoch : Nat
  projection : Projection
  writable : Bool
  deriving DecidableEq, Repr

inductive Value where
  | vector (items : List Nat)
  | key (items : List Nat)
  | visited (keys : List (List Nat))
  | boolean (flag : Bool)
  | optionChar (letter : Option Char)
  | char (letter : Char)
  | tag (value : Nat)
  | usize (value : Nat)
  | checkedSum (value : Option Nat) (overflow : Option Bool)
  | reference (address : Ref)
  deriving DecidableEq, Repr

structure Cell where
  epoch : Nat
  content : Option Value
  deriving DecidableEq, Repr

structure Resume where
  destination : Nat
  block : Nat
  deriving DecidableEq, Repr

structure Frame where
  identity : Nat
  owner : Function
  block : Nat
  cells : List (Nat × Cell)
  resume : Option Resume
  deriving DecidableEq, Repr

structure State where
  frames : List Frame
  nextFrame : Nat
  dropped : List (Nat × Nat)
  deriving DecidableEq, Repr

def Frame.cell (frame : Frame) (reg : Nat) : Cell :=
  (frame.cells.lookup reg).getD ⟨0, none⟩

def Frame.read (frame : Frame) (reg : Nat) : Option Value :=
  (frame.cell reg).content

def Frame.write (frame : Frame) (reg : Nat) (content : Option Value) : Frame :=
  { frame with cells := (reg, ⟨(frame.cell reg).epoch + 1, content⟩) ::
      frame.cells.filter (fun entry => entry.1 != reg) }

def State.put (state : State) (top : Frame) : State :=
  { state with frames := top :: state.frames.drop 1 }

def State.readRef (state : State) (ref : Ref) : Option Value := do
  let source ← state.frames.find? (·.identity == ref.frame)
  let cell := source.cell ref.reg
  if cell.epoch != ref.epoch then none else
    match ref.projection, cell.content with
    | .whole, content => content
    | .keyField 0, some (.key keys) => some (.vector keys)
    | _, _ => none

def State.writeVisited (state : State) (ref : Ref) (keys : List (List Nat)) : Option State := do
  let some (.visited _) := state.readRef ref | none
  let .whole := ref.projection | none
  if !ref.writable then none else
    pure { state with frames := state.frames.map (fun frame =>
      if frame.identity = ref.frame then frame.write ref.reg (some (.visited keys)) else frame) }

inductive Operand where
  | move (reg : Nat)
  | copy (reg : Nat)
  deriving DecidableEq, Repr

def Value.copyable : Value → Bool
  | .boolean _ | .char _ | .tag _ | .optionChar _ | .usize _ => true
  | .reference ref => !ref.writable
  | _ => false

def State.readOperand (state : State) (operand : Operand) : Option (Value × State) := do
  let top ← state.frames.head?
  match operand with
  | .move reg =>
    let val ← top.read reg
    pure (val, state.put (top.write reg none))
  | .copy reg =>
    let val ← top.read reg
    if val.copyable then some (val, state) else none

def State.writeTop (state : State) (reg : Nat) (value : Value) : Option State := do
  let top ← state.frames.head?
  pure (state.put (top.write reg (some value)))

def State.jump (state : State) (next : Nat) : Option State := do
  let top ← state.frames.head?
  pure (state.put { top with block := next })

inductive Statement where
  | key (destination : Nat) (operand : Operand)
  | borrow (destination source : Nat) (writable : Bool)
  | borrowKeyField (destination reference field : Nat)
  | optionTag (destination source : Nat)
  | somePayload (destination source field : Nat)
  | checkedIncrement (destination : Nat) (operand : Operand)
  | moveSum (destination source : Nat)
  deriving DecidableEq, Repr

def usizeModulus : Nat := 2 ^ 64

def executeStatement (state : State) : Statement → Option State
  | .key destination operand => do
    let (.vector keys, after) ← state.readOperand operand | none
    after.writeTop destination (.key keys)
  | .borrow destination source writable => do
    let top ← state.frames.head?
    let cell := top.cell source
    let some val := cell.content | none
    match writable, val with
    | true, .visited _ | false, .key _ =>
      state.writeTop destination
        (.reference ⟨top.identity, source, cell.epoch, .whole, writable⟩)
    | _, _ => none
  | .borrowKeyField destination address field => do
    let top ← state.frames.head?
    let .reference ref ← top.read address | none
    let .key _ ← state.readRef ref | none
    if field != 0 || ref.writable then none else
      state.writeTop destination (.reference { ref with projection := .keyField field })
  | .optionTag destination source => do
    let top ← state.frames.head?
    let .optionChar letter ← top.read source | none
    state.writeTop destination (.tag (Inventory.optionTag letter))
  | .somePayload destination source field => do
    let top ← state.frames.head?
    let .optionChar (some letter) ← top.read source | none
    if field != 0 then none else state.writeTop destination (.char letter)
  | .checkedIncrement destination operand => do
    let (.usize value, after) ← state.readOperand operand | none
    if usizeModulus.ble value then none else
      let sum := value + 1
      let overflow := sum == usizeModulus
      after.writeTop destination (.checkedSum (some (if overflow then 0 else sum)) (some overflow))
  | .moveSum destination source => do
    let top ← state.frames.head?
    let .checkedSum (some sum) flag ← top.read source | none
    let after ← state.writeTop source (.checkedSum none flag)
    after.writeTop destination (.usize sum)

inductive Callback where
  | subsetHash | subsetEq | other
  deriving DecidableEq, BEq, Repr

inductive Target where
  | keyClone
  | vectorClone
  | insert (callbacks : List Callback)
  deriving DecidableEq, Repr

inductive Exit where
  | call (destination : Nat) (target : Target) (arguments : List Operand) (next : Nat)
  | branchBool (operand : Operand) (no yes : Nat)
  | branchOption (operand : Operand) (none some invalid : Nat)
  | drop (reg : Nat) (next : Nat)
  | assertNoOverflow (reg next : Nat)
  | returnKey
  | stop | reject
  deriving DecidableEq, Repr

structure Block where
  owner : Function
  address : Nat
  statements : List Statement
  exit : Exit
  deriving DecidableEq, Repr

abbrev Program := List Block

def Program.lookupBlock (program : Program) (owner : Function) (address : Nat) : Option Block :=
  program.find? (fun block => block.owner == owner && block.address == address)

def Block.point (block : Block) : Function × Nat :=
  (block.owner, block.address)

def Exit.destinations : Exit → List Nat
  | .call _ _ _ next | .drop _ next | .assertNoOverflow _ next => [next]
  | .branchBool _ no yes => [no, yes]
  | .branchOption _ absent present invalid => [absent, present, invalid]
  | _ => []

def hashSetTargets : List Callback := [.subsetHash, .subsetEq]

def Exit.checkTargets (owner : Function) (program : Program) (exit : Exit) : Bool :=
  (exit.destinations.all (fun address => (program.lookupBlock owner address).isSome)) &&
    match exit with
    | .call _ .keyClone _ _ => (program.lookupBlock .cloneKey 0).isSome
    | .call _ (.insert targets) _ _ => decide (targets = hashSetTargets)
    | _ => true

def Program.check (program : Program) : Bool :=
  decide ((program.map Block.point).Nodup) &&
    program.all (fun block => block.exit.checkTargets block.owner program)

def takeOperands (state : State) : List Operand → Option (List Value × State)
  | [] => some ([], state)
  | first :: remaining => do
    let (value, after) ← state.readOperand first
    let (rest, finished) ← takeOperands after remaining
    pure (value :: rest, finished)

def finishCall (state : State) (destination next : Nat) (value : Value) : Option State := do
  let after ← state.writeTop destination value
  after.jump next

def call (state : State) (destination : Nat) (target : Target) (arguments : List Operand)
    (next : Nat) : Option State := do
  let (values, after) ← takeOperands state arguments
  match target, values with
  | .keyClone, [.reference ref] => do
    let .key _ ← after.readRef ref | none
    if ref.writable then none else
      let frame : Frame :=
        ⟨after.nextFrame, .cloneKey, 0, [(1, ⟨1, some (.reference ref)⟩)], some ⟨destination, next⟩⟩
      pure { after with frames := frame :: after.frames, nextFrame := after.nextFrame + 1 }
  | .vectorClone, [.reference ref] => do
    let .vector items ← after.readRef ref | none
    if ref.writable then none else finishCall after destination next (.vector items)
  | .insert targets, [.reference ref, .key items] => do
    if targets != hashSetTargets then none else
      let .visited keys ← after.readRef ref | none
      let fresh := !keys.contains items
      let updated ← after.writeVisited ref (if fresh then keys ++ [items] else keys)
      finishCall updated destination next (.boolean fresh)
  | _, _ => none

def returnKey (state : State) : Option State :=
  match state.frames with
  | callee :: caller :: rest => do
    let control ← callee.resume
    let .key items ← callee.read 0 | none
    finishCall { state with frames := caller :: rest } control.destination control.block (.key items)
  | _ => none

def executeExit (state : State) : Exit → Option State
  | .call destination target args next => call state destination target args next
  | .branchBool operand no yes => do
    let (.boolean result, after) ← state.readOperand operand | none
    after.jump (if result then yes else no)
  | .branchOption operand absent present _ => do
    let (.tag tag, after) ← state.readOperand operand | none
    match tag with
    | 0 => after.jump absent
    | 1 => after.jump present
    | _ => none
  | .drop reg next => do
    let top ← state.frames.head?
    let .key _ ← top.read reg | none
    let after := state.put (top.write reg none)
    let nextState ← after.jump next
    pure { nextState with dropped := nextState.dropped ++ [(top.identity, reg)] }
  | .assertNoOverflow reg next => do
    let top ← state.frames.head?
    let .checkedSum value (some false) ← top.read reg | none
    let after ← state.writeTop reg (.checkedSum value none)
    after.jump next
  | .returnKey => returnKey state
  | .stop | .reject => none

def run (program : Program) : Nat → State → Option State
  | 0, _ => none
  | fuel + 1, state => do
    let top ← state.frames.head?
    let block ← program.lookupBlock top.owner top.block
    let after ← block.statements.foldlM executeStatement state
    match block.exit with
    | .stop => pure after
    | exit =>
      let next ← executeExit after exit
      run program fuel next

def selectBlock (body : String) (address : Nat) : Option String :=
  match (rows body).dropWhile (· != "    bb" ++ toString address ++ ": {") with
  | [] => none
  | _ :: remaining =>
    if (remaining.dropWhile (· != "    }")).isEmpty then none else
      some (join (remaining.takeWhile (· != "    }")) ++ "\n")

/-- Boundary blocks at bb39, bb43 and bb55 transfer to worker services outside
this slice. On the Some arm bb42 stops after projection before the clock call.
The counter slice stops in bb49 after moving the checked sum. -/
abbrev Stage := Bool × Nat × String × Block

def stagedBlocks : List Stage := [
  (false, 40, r###"        _71 = discriminant(_69);
        switchInt(move _71) -> [0: bb43, 1: bb42, otherwise: bb41];
"###, ⟨.worker, 40, [.optionTag 71 69], .branchOption (.move 71) 43 42 41⟩),
  (false, 41, "        unreachable;\n", ⟨.worker, 41, [], .reject⟩),
  (false, 42, r###"        _72 = copy ((_69 as Some).0: char);
        _76 = &_3;
        _75 = Instant::elapsed(move _76) -> [return: bb44, unwind unreachable];
"###, ⟨.worker, 42, [.somePayload 72 69 0], .stop⟩),
  (false, 43, "        drop(_68) -> [return: bb64, unwind unreachable];\n",
    ⟨.worker, 43, [], .stop⟩),
  (false, 48, r###"        _82 = AddWithOverflow(copy _19, const 1_usize);
        assert(!move (_82.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _19, const 1_usize) -> [success: bb49, unwind unreachable];
"###, ⟨.worker, 48, [.checkedIncrement 82 (.copy 19)], .assertNoOverflow 82 49⟩),
  (false, 49, r###"        _19 = move (_82.0: usize);
        _88 = &_8;
        _87 = <Vec<analysis::SearchNode<SubsetKey>> as std::ops::Index<usize>>::index(move _88, copy _23) -> [return: bb50, unwind unreachable];
"###, ⟨.worker, 49, [.moveSum 19 82], .stop⟩),
  (false, 52, r###"        _83 = SubsetKey(move _84);
        _90 = &mut _14;
        _92 = &_83;
        _91 = <SubsetKey as Clone>::clone(move _92) -> [return: bb53, unwind unreachable];
"###, ⟨.worker, 52, [.key 83 (.move 84), .borrow 90 14 true, .borrow 92 83 false],
    .call 91 .keyClone [.move 92] 53⟩),
  (false, 53, r###"        _89 = HashSet::<SubsetKey>::insert(move _90, move _91) -> [return: bb54, unwind unreachable];
"###, ⟨.worker, 53, [], .call 89 (.insert hashSetTargets) [.move 90, .move 91] 54⟩),
  (false, 54, "        switchInt(move _89) -> [0: bb56, otherwise: bb55];\n",
    ⟨.worker, 54, [], .branchBool (.move 89) 56 55⟩),
  (false, 55, r###"        _95 = &_8;
        _94 = Vec::<analysis::SearchNode<SubsetKey>>::len(move _95) -> [return: bb57, unwind unreachable];
"###, ⟨.worker, 55, [], .stop⟩),
  (false, 56, "        drop(_83) -> [return: bb39, unwind unreachable];\n",
    ⟨.worker, 56, [], .drop 83 39⟩),
  (false, 39, r###"        _70 = &mut _68;
        _69 = <std::vec::IntoIter<char> as Iterator>::next(copy _70) -> [return: bb40, unwind unreachable];
"###, ⟨.worker, 39, [], .stop⟩),
  (true, 0, r###"        _3 = &((*_1).0: std::vec::Vec<usize>);
        _2 = <Vec<usize> as Clone>::clone(copy _3) -> [return: bb1, unwind unreachable];
"###, ⟨.cloneKey, 0, [.borrowKeyField 3 1 0], .call 2 .vectorClone [.copy 3] 1⟩),
  (true, 1, r###"        _0 = SubsetKey(move _2);
        return;
"###, ⟨.cloneKey, 1, [.key 0 (.move 2)], .returnKey⟩)]

def canonicalProgram : Program :=
  stagedBlocks.map (fun (_, _, _, block) => block)

def matchesStage (worker clone : String) : Stage → Bool
  | (inClone, address, expected, _) =>
    selectBlock (if inClone then clone else worker) address == some expected

def decodeBlocks (worker clone : String) : Option Program :=
  if stagedBlocks.all (matchesStage worker clone) && canonicalProgram.check
  then some canonicalProgram
  else none

def decode (mir : String) : Option Program := do
  let worker ← Inventory.single.select (rows mir)
  let clone ← Inventory.SubsetKeyClone_clone.select (rows mir)
  decodeBlocks worker clone

def checkedDecode (mir : String) : Option Program :=
  if Inventory.check mir then decode mir else none

theorem decode_exact_inputs {mir : String} (pin : Inventory.check mir = true) :
    checkedDecode mir = decodeBlocks Inventory.single.text Inventory.SubsetKeyClone_clone.text := by
  have cloneMember : Inventory.SubsetKeyClone_clone ∈ Inventory.bodies := by simp [Inventory.bodies]
  simp [checkedDecode, pin, decode, Inventory.checked_single pin,
    (Inventory.checked_body pin cloneMember).1]

theorem checked_blocks_sound {worker clone : String} {program : Program}
    (decoded : decodeBlocks worker clone = some program) :
    program = canonicalProgram ∧ program.check = true := by
  unfold decodeBlocks at decoded
  split at decoded
  · rename_i conditions
    cases decoded
    exact ⟨rfl, (Bool.and_eq_true_iff.mp conditions).2⟩
  · contradiction

theorem checked_block_present {worker clone : String} {program : Program}
    (decoded : decodeBlocks worker clone = some program)
    {inClone : Bool} {address : Nat} {expected : String} {block : Block}
    (member : (inClone, address, expected, block) ∈ stagedBlocks) :
    selectBlock (if inClone then clone else worker) address = some expected := by
  unfold decodeBlocks at decoded
  split at decoded
  · rename_i conditions
    have matched := List.all_eq_true.mp (Bool.and_eq_true_iff.mp conditions).1
      (inClone, address, expected, block) member
    exact beq_iff_eq.mp matched
  · contradiction

theorem stale_reference_rejected {state : State} {address : Ref} {owner : Frame}
    (found : state.frames.find? (·.identity == address.frame) = some owner)
    (stale : (owner.cell address.reg).epoch ≠ address.epoch) :
    state.readRef address = none := by
  simp [State.readRef, found, stale]

theorem return_uses_continuation {state : State} {callee caller : Frame} {rest : List Frame}
    {control : Resume} {items : List Nat}
    (stack : state.frames = callee :: caller :: rest) (resume : callee.resume = some control)
    (result : callee.read 0 = some (.key items)) :
    returnKey state = some
      { state with frames :=
          { caller.write control.destination (some (.key items)) with block := control.block } :: rest } := by
  simp [returnKey, stack, resume, result, finishCall, State.writeTop, State.put, State.jump]

theorem accepted_callback_targets {program : Program} {block : Block}
    {destination next : Nat} {targets : List Callback} {args : List Operand}
    (checked : program.check = true) (present : block ∈ program)
    (exit : block.exit = .call destination (.insert targets) args next) :
    targets = hashSetTargets := by
  have passes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ present
  rw [exit] at passes
  simp only [Exit.checkTargets, Bool.and_eq_true, decide_eq_true_eq] at passes
  exact passes.2

theorem accepted_continuation {program : Program} {block : Block} {next : Nat}
    (checked : program.check = true) (present : block ∈ program)
    (edge : next ∈ block.exit.destinations) :
    (program.lookupBlock block.owner next).isSome = true := by
  have passes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ present
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp passes).1 _ edge

def seed (items : List Nat) (visited : List (List Nat)) : State :=
  ⟨[⟨0, .worker, 52, [(14, ⟨1, some (.visited visited)⟩), (84, ⟨1, some (.vector items)⟩)], none⟩], 1, []⟩

def optionSeed (value : Option Char) : State :=
  ⟨[⟨0, .worker, 40, [(69, ⟨1, some (.optionChar value)⟩)], none⟩], 1, []⟩

def observation (state : State) :
    Option (Nat × Option Value × Option Value × List (Nat × Nat)) := do
  let top ← state.frames.head?
  pure (top.block, top.read 83, top.read 14, state.dropped)

theorem duplicate_executes_drop :
    (run canonicalProgram 7 (seed [0, 1] [[0, 1]]) >>= observation) =
      some (39, none, some (.visited [[0, 1]]), [(0, 83)]) := by rfl

theorem fresh_returns_with_owned_key :
    (run canonicalProgram 6 (seed [1] [[0]]) >>= observation) =
      some (55, some (.key [1]), some (.visited [[0], [1]]), []) := by rfl

theorem option_some_executes_projection :
    ((run canonicalProgram 2 (optionSeed (some 'x'))).bind
      (fun state => state.frames.head?.bind (·.read 72))) = some (.char 'x') := by rfl

theorem option_none_selects_exhaustion :
    ((run canonicalProgram 2 (optionSeed none)).map (fun state => state.frames.map Frame.block)) =
      some [43] := by rfl

def rewriteBlock (program : Program) (owner : Function) (address : Nat) (edit : Block → Block) :
    Program := program.map fun block =>
  if block.point = (owner, address) then edit block else block

theorem rejects_callback_outside_contract :
    (rewriteBlock canonicalProgram .worker 53 (fun block =>
      { block with exit := .call 89 (.insert [.subsetHash, .other]) [.move 90, .move 91] 54 })).check =
      false := by rfl

theorem rejects_missing_return_block :
    (rewriteBlock canonicalProgram .worker 52 (fun block =>
      { block with exit := .call 91 .keyClone [.move 92] 999 })).check = false := by rfl

def overwrittenBorrowSeed : State :=
  let state := seed [0, 1] [[0, 1]]
  { state with frames := state.frames.map (fun frame => frame.write 85 (some (.vector [2]))) }

theorem rejects_stale_projection :
    run (rewriteBlock canonicalProgram .worker 52 (fun block =>
      { block with statements := block.statements ++ [.key 83 (.move 85)] }))
      7 overwrittenBorrowSeed = none := by rfl

theorem rejects_wrong_projected_field :
    run (rewriteBlock canonicalProgram .cloneKey 0 (fun block =>
      { block with statements := [.borrowKeyField 3 1 1] })) 7 (seed [0, 1] [[0, 1]]) = none := by rfl

theorem rejects_wrong_discriminant {state : State} :
    executeExit
      { state with frames := [⟨0, .worker, 40, [(71, ⟨1, some (.tag 2)⟩)], none⟩] }
      (.branchOption (.move 71) 43 42 41) = none := by rfl

theorem rejects_drop_before_clone :
    (executeExit (seed [0, 1] [[0, 1]]) (.drop 83 39)) = none := by rfl

theorem rejects_changed_site {worker clone : String} {inClone : Bool} {address : Nat}
    {expected : String} {block : Block}
    (member : (inClone, address, expected, block) ∈ stagedBlocks)
    (changed : selectBlock (if inClone then clone else worker) address ≠ some expected) :
    decodeBlocks worker clone = none := by
  cases decoded : decodeBlocks worker clone with
  | none => rfl
  | some _ => exact False.elim (changed (checked_block_present decoded member))

def counterSeed (value : Nat) : State :=
  ⟨[⟨0, .worker, 48, [(19, ⟨1, some (.usize value)⟩)], none⟩], 1, []⟩

theorem counter_increment_executes_move :
    ((run canonicalProgram 2 (counterSeed 42)).bind
      (fun state => state.frames.head?.bind (·.read 19))) = some (.usize 43) := by rfl

theorem counter_overflow_rejected :
    run canonicalProgram 2 (counterSeed (usizeModulus - 1)) = none := by rfl

end RegexRel.SourceMatch.Trust.StorageFrames
