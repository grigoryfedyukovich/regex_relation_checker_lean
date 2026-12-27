module

public import RegexRel.SourceMatch.Trust.NativeLoan14
public import RegexRel.SourceMatch.Trust.MirSourceParserCall14
public import RegexRel.SourceMatch.Trust.MirCursorAdmission14

/-! Address-indexed execution of the captured Parser::bump. The shared peek
callee receives the projection of the actual child loan. The address,
allocation identity, epoch and active loan are checked before that projection
and again before the exclusive parent writes the position. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserLoan14

open NativeLoan14
open MirCursor14 (Cursor Locals copyable)
open RustParserStream (Entry)

structure Result (cfg : Type) where
  memory : Memory (Cursor cfg)
  item : Option Entry
  blocks : List Nat

/-- bb0 transfers the shared child in local _2 and receives the callee's
actual return in _0. The child ends before control reaches bb1. -/
def startCall (m : Memory (Cursor cfg)) (address : Nat) (parent : Pointer) :
    Option (Memory (Cursor cfg) × Locals cfg) := do
  if parent.loan.kind ≠ .exclusive then none else
    let (child, locked) ← reborrowShared m address parent
    let slot ← locateLoan locked address child
    let f ← MirFrame14.init (MirBump14.parentArgs (projectRef parent)) 2
      (.parserRef (projectRef child))
    let (_, g) ← MirEffect14.call copyable MirSourceParserCall14.peekExec
      (project slot) f [.move 2] 0
    let resumed ← release locked address child
    return (resumed, g)

/-- bb3 and bb4 read and write through the restored parent. The checked
sum's overflow flag gates the position update. -/
def increment (m : Memory (Cursor cfg)) (address : Nat) (parent : Pointer) (f : Locals cfg) :
    Option (Memory (Cursor cfg) × Locals cfg) := do
  let cursor ← read m address parent
  let g ← MirFrame14.init f 5
    (.sum ((cursor.pos + 1) % (2^64)) (decide (2^64 ≤ cursor.pos + 1)))
  let .sum n false ← g 5 | none
  let after ← write m address parent {cursor with pos := n}
  return (after, MirFrame14.put g 5 none)

def returnItem (m : Memory (Cursor cfg)) (f : Locals cfg) (blocks : List Nat) :
    Option (Result cfg) := do
  let (.optionalEntry item, _) ← MirFrame14.fetch copyable f (.move 0) | none
  return ⟨m, item, blocks⟩

def bump (m : Memory (Cursor cfg)) (address : Nat) (parent : Pointer) : Option (Result cfg) := do
  let (resumed, f) ← startCall m address parent
  let (present, g) ← MirBump14.choose f
  if present then
    let (written, h) ← increment resumed address parent g
    returnItem written h [0,1,2,3,4,5]
  else returnItem resumed g [0,1,2,5]

private theorem locate_project_read {m : Memory (Cursor cfg)} {address : Nat}
    {parent : Pointer} {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s) :
    MirBorrow14.read (project a) (projectRef parent) = some s := by
  obtain ⟨found, same, _⟩ := locateLoan_sound live
  have atTarget : parent.place.address = address := (congrArg Place.address same).symm
  rw [← read_refines m address parent a found atTarget]
  simp [NativeLoan14.read, live, initialized]

/-- The native child is derived by reborrowing the actual receiver. The
first-party call moves that child's projected handle through local _2. -/
theorem source_call {m : Memory (Cursor cfg)} {address : Nat}
    {parent : Pointer} {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s) :
    let child := issue address a .shared
    let locked := store m address (some (push a .shared))
    let f := MirSourceParserCall14.bumpFrame (cfg := cfg) (projectRef parent) (projectRef child)
    let g := MirBump14.afterPeek (cfg := cfg) (projectRef parent) s.entries[s.pos]?
    reborrowShared m address parent = some (child, locked) ∧
    locateLoan locked address child = some (push a .shared) ∧
    MirSourceCall14.Call copyable MirSourceParserCall14.PeekMemory (project (push a .shared))
      f [.move 2] 0 (project (push a .shared)) g ∧
    MirEffect14.call copyable MirSourceParserCall14.peekExec (project (push a .shared))
      f [.move 2] 0 = some (project (push a .shared), g) := by
  dsimp only
  have ran := MirSourceParserCall14.bump_call (project a) (projectRef parent) s
    (locate_project_read live initialized)
  dsimp only at ran
  simp only [project_push, project_issue]
  exact ⟨by simp [reborrowShared, live, initialized],
    by simp [locateLoan, locate, place, issue, push], ran,
    MirSourceCall14.effect_sound copyable MirSourceParserCall14.peekExec
      MirSourceParserCall14.PeekMemory MirSourceParserCall14.peek_memory_sound ran⟩

/-- The shared child is the only usable loan while suspended. The parent
resumes with the original payload and the issued token remains spent. -/
theorem child_lifecycle {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) :
    let child := issue address a .shared
    let locked := store m address (some (push a .shared))
    let resumed := store m address (some {a with nextLoan := a.nextLoan + 1})
    read locked address child = some s ∧
    (∀ value, write locked address child value = none) ∧
    locateLoan locked address parent = none ∧
    release locked address child = some resumed ∧
    read resumed address parent = some s ∧
    locateLoan resumed address child = none := by
  obtain ⟨_, matching, head⟩ := locateLoan_sound live
  have different : (⟨a.nextLoan, .shared⟩ : MirBorrow14.Loan) ≠ parent.loan := by
    intro eq
    have kinds := congrArg MirBorrow14.Loan.kind eq
    simp [exclusive] at kinds
  have placeEq : (⟨address, a.id, a.epoch⟩ : Place) = parent.place := matching
  simp [NativeLoan14.read, write, release, locateLoan, locate, place, issue, push,
    store_overwrite, placeEq, head, initialized, different, Ne.symm different]

theorem startCall_exact {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) :
    startCall m address parent =
      some (store m address (some {a with nextLoan := a.nextLoan + 1}),
        MirBump14.afterPeek (projectRef parent) s.entries[s.pos]?) := by
  obtain ⟨borrowed, foundChild, _, called⟩ := source_call live initialized
  obtain ⟨_, _, _, released, _, _⟩ := child_lifecycle live initialized exclusive
  have installed : MirFrame14.init (MirBump14.parentArgs (cfg := cfg) (projectRef parent)) 2
      (.parserRef (projectRef (issue address a .shared))) =
      some (MirSourceParserCall14.bumpFrame (projectRef parent) (projectRef (issue address a .shared))) := by
    simp [MirBump14.parentArgs, MirFrame14.args, MirFrame14.install, MirFrame14.put,
      MirFrame14.empty, MirFrame14.init, MirSourceParserCall14.bumpFrame]
  simp [startCall, exclusive, borrowed, foundChild, installed,
    called, released, -project_push, -project_issue]

theorem bump_exact {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) :
    bump m address parent =
      match s.entries[s.pos]? with
      | none => some ⟨store m address (some {a with nextLoan := a.nextLoan + 1}), none, [0,1,2,5]⟩
      | some entry =>
        if s.pos + 1 < 2^64 then
          some ⟨store m address (some {a with
            nextLoan := a.nextLoan + 1,
            payload := some {s with pos := s.pos + 1} }), some entry, [0,1,2,3,4,5]⟩
        else none := by
  obtain ⟨_, matching, head⟩ := locateLoan_sound live
  have placeEq : (⟨address, a.id, a.epoch⟩ : Place) = parent.place := matching
  unfold bump
  rw [startCall_exact live initialized exclusive]
  change (do
    let (present, g) ← MirBump14.choose (MirBump14.afterPeek (cfg := cfg) (projectRef parent) s.entries[s.pos]?)
    if present then
      let (written, h) ← increment (store m address (some {a with nextLoan := a.nextLoan + 1})) address parent g
      returnItem written h [0,1,2,3,4,5]
    else returnItem (store m address (some {a with nextLoan := a.nextLoan + 1})) g [0,1,2,5]) = _
  rw [MirBump14.choose_exact]
  cases seen : s.entries[s.pos]? with
  | none =>
    simp [returnItem, MirBump14.afterFlag, MirBump14.afterPeek, MirFrame14.fetch, MirFrame14.put]
  | some entry =>
    by_cases fits : s.pos + 1 < 18446744073709551616
    · have safe : ¬ 18446744073709551615 ≤ s.pos := by omega
      simp [increment, returnItem, NativeLoan14.read, write, locateLoan, locate, place, placeEq, head,
        initialized, exclusive, store_overwrite, MirBump14.afterFlag, MirBump14.afterPeek,
        MirBump14.parentArgs, MirFrame14.init, MirFrame14.fetch, MirFrame14.args,
        MirFrame14.install, MirFrame14.empty, MirFrame14.put, fits, safe, Nat.mod_eq_of_lt fits]
    · have overflow : 18446744073709551615 ≤ s.pos := by omega
      simp [increment, NativeLoan14.read, locateLoan, locate, place, placeEq, head, initialized,
        MirBump14.afterFlag, MirBump14.afterPeek, MirBump14.parentArgs, MirFrame14.init,
        MirFrame14.args, MirFrame14.install, MirFrame14.empty, MirFrame14.put, fits, overflow]

def projectResult (address : Nat) (result : Result cfg) : Option (MirBump14.Result cfg) := do
  let c ← observe result.memory address
  return ⟨c, result.item, result.blocks⟩

/-- The observed target and control path agree with the complete typed
MIR bump execution. The result is calculated by the two interpreters. -/
theorem bump_refines {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) :
    (bump m address parent).bind (projectResult address) =
      MirBump14.body (project a) (MirBump14.parentArgs (projectRef parent)) := by
  rw [bump_exact live initialized exclusive, MirBump14.body_exact _ _ _
    (locate_project_read live initialized) exclusive]
  cases h : s.entries[s.pos]? with
  | none => simp [projectResult, project]
  | some e =>
    by_cases fits : s.pos + 1 < 18446744073709551616 <;> simp [fits, projectResult, project]

theorem bound_bump_refines (image : MirCursorAdmission14.Image rows) {m : Memory (Cursor cfg)}
    {address : Nat} {parent : Pointer} {a : Allocation (Cursor cfg)} {s : Cursor cfg}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) :
    MirCursorAdmission14.BoundTemplate rows MirCursorAdmission14.bump ∧
    MirCursorAdmission14.BoundTemplate rows MirCursorAdmission14.peek ∧
    (bump m address parent).bind (projectResult address) =
      MirBump14.body (project a) (MirBump14.parentArgs (projectRef parent)) := by
  exact ⟨image.bound _ (by simp [MirCursorAdmission14.templates]),
    image.bound _ (by simp [MirCursorAdmission14.templates]),
    bump_refines live initialized exclusive⟩

theorem bump_refuses_missing {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    (missing : locateLoan m address parent = none) : bump m address parent = none := by
  by_cases exclusive : parent.loan.kind = .exclusive <;>
    simp [bump, startCall, reborrowShared, missing, exclusive]

theorem bump_refuses_wrong_address (m : Memory (Cursor cfg)) (address : Nat) (parent : Pointer)
    (wrong : parent.place.address ≠ address) : bump m address parent = none := by
  apply bump_refuses_missing
  simp [locateLoan, locate_rejects_wrong_address m address parent.place wrong]

theorem bump_refuses_foreign_id {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} (found : m.atAddress address = some a)
    (foreignId : parent.place.id ≠ a.id) : bump m address parent = none := by
  apply bump_refuses_missing
  simp [locateLoan, locate_rejects_foreign_id m address parent.place a found foreignId]

theorem bump_refuses_stale_epoch {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} (found : m.atAddress address = some a)
    (stale : parent.place.epoch ≠ a.epoch) : bump m address parent = none := by
  apply bump_refuses_missing
  simp [locateLoan, locate_rejects_stale_epoch m address parent.place a found stale]

theorem bump_refuses_shared (m : Memory (Cursor cfg)) (address : Nat) (parent : Pointer)
    (shared : parent.loan.kind = .shared) : bump m address parent = none := by
  simp [bump, startCall, shared]

theorem bump_refuses_uninitialized {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} (live : locateLoan m address parent = some a)
    (empty : a.payload = none) : bump m address parent = none := by
  by_cases exclusive : parent.loan.kind = .exclusive <;>
    simp [bump, startCall, reborrowShared, live, empty, exclusive]

theorem bump_refuses_overflow {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {a : Allocation (Cursor cfg)} {s : Cursor cfg} {entry : Entry}
    (live : locateLoan m address parent = some a) (initialized : a.payload = some s)
    (exclusive : parent.loan.kind = .exclusive) (seen : s.entries[s.pos]? = some entry)
    (overflow : 2^64 ≤ s.pos + 1) : bump m address parent = none := by
  rw [bump_exact live initialized exclusive, seen]
  exact ite_eq_right (Nat.not_lt.mpr overflow)

/-- Every normal return writes the same allocation slot back with its
identity, epoch and preexisting stack intact. -/
theorem bump_target {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {result : Result cfg} (done : bump m address parent = some result) :
    ∃ a : Allocation (Cursor cfg), ∃ cursor : Cursor cfg,
      locateLoan m address parent = some a ∧
      result.memory = store m address
        (some {a with nextLoan := a.nextLoan + 1, payload := some cursor}) := by
  cases found : locateLoan m address parent with
  | none => simp [bump_refuses_missing found] at done
  | some a =>
    cases payload : a.payload with
    | none => simp [bump_refuses_uninitialized found payload] at done
    | some s =>
      cases kind : parent.loan.kind with
      | shared => simp [bump_refuses_shared m address parent kind] at done
      | exclusive =>
        rw [bump_exact found payload kind] at done
        cases seen : s.entries[s.pos]? with
        | none =>
          simp [seen] at done
          subst result
          exact ⟨a, s, rfl, by rw [payload]⟩
        | some e =>
          simp only [seen] at done
          split at done
          · simp at done
            subst result
            exact ⟨a, {s with pos := s.pos + 1}, rfl, rfl⟩
          · simp at done

theorem bump_frame {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {result : Result cfg} (done : bump m address parent = some result) :
    result.memory.nextId = m.nextId ∧ PreservesElsewhere m result.memory address := by
  obtain ⟨_, _, _, memory⟩ := bump_target done
  rw [memory]
  exact ⟨rfl, fun _ h => store_elsewhere _ _ _ _ h⟩

theorem bump_idsValid {m : Memory (Cursor cfg)} {address : Nat} {parent : Pointer}
    {result : Result cfg} (valid : IdsValid m) (done : bump m address parent = some result) :
    IdsValid result.memory := by
  obtain ⟨_, _, live, memory⟩ := bump_target done
  rw [memory]
  exact existing_store_idsValid valid (locateLoan_sound live).1 rfl

end RegexRel.SourceMatch.Trust.NativeParserLoan14
