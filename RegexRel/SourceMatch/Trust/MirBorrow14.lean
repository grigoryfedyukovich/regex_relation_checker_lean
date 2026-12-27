module

public import RegexRel.SourceMatch.Trust.MirFrame14

/-! A scoped reference semantics for one live owner. Shared reborrowing
suspends the parent handle until the child returns; exclusive write and
owner replacement are refused while the relevant loan remains live.
Owner identity, generation and monotonically allocated loan tokens are
checked before a dereference. This is a logical object model, not a
general Rust alias analysis or a model of raw addresses. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirBorrow14

inductive Kind where
  | shared | exclusive
  deriving DecidableEq, Repr

structure Loan where
  token : Nat
  kind : Kind
  deriving DecidableEq, Repr

structure Ref where
  owner : Nat
  epoch : Nat
  loan : Loan
  deriving DecidableEq, Repr

structure Cell (α : Type) where
  owner : Nat
  epoch : Nat
  next : Nat
  contents : Option α
  loans : List Loan

def fresh (owner : Nat) (value : α) : Cell α := ⟨owner,0,0,some value,[]⟩

def handle (c : Cell α) (kind : Kind) : Ref := ⟨c.owner,c.epoch,⟨c.next,kind⟩⟩

def push (c : Cell α) (kind : Kind) : Cell α :=
  {c with next := c.next+1, loans := (handle c kind).loan :: c.loans}

def active (c : Cell α) (r : Ref) : Bool :=
  decide (c.owner = r.owner ∧ c.epoch = r.epoch ∧ c.loans.head? = some r.loan)

def borrow (c : Cell α) (kind : Kind) : Option (Ref × Cell α) :=
  if c.loans.isEmpty && c.contents.isSome then some (handle c kind,push c kind)
  else none

def reborrowShared (c : Cell α) (r : Ref) : Option (Ref × Cell α) :=
  if active c r && c.contents.isSome then some (handle c .shared,push c .shared)
  else none

def read (c : Cell α) (r : Ref) : Option α :=
  if active c r then c.contents else none

def write (c : Cell α) (r : Ref) (v : α) : Option (Cell α) :=
  if active c r && decide (r.loan.kind = .exclusive) && c.contents.isSome
  then some {c with contents := some v} else none

def release (c : Cell α) (r : Ref) : Option (Cell α) :=
  if active c r then some {c with loans := c.loans.tail} else none

def replace (c : Cell α) (v : Option α) : Option (Cell α) :=
  if c.loans.isEmpty then some {c with epoch := c.epoch+1,contents := v} else none

@[simp] theorem active_new (c : Cell α) (kind : Kind) :
    active (push c kind) (handle c kind) = true := by
  simp [active,push,handle]

theorem borrow_fresh (owner : Nat) (value : α) (kind : Kind) :
    borrow (fresh owner value) kind = some (handle (fresh owner value) kind,push (fresh owner value) kind) := rfl

theorem read_new (c : Cell α) (kind : Kind) :
    read (push c kind) (handle c kind) = c.contents := by rw [read,active_new]; rfl

theorem no_shared_write (c : Cell α) (r : Ref) (v : α) (shared : r.loan.kind = .shared) :
    write c r v = none := by simp [write,shared]

theorem suspended (c : Cell α) (r : Ref) (_valid : active c r = true)
    (older : r.loan.token < c.next) :
    active (push c .shared) r = false := by
  have different : (handle c .shared).loan ≠ r.loan := by
    intro eq
    have := congrArg Loan.token eq
    simp [handle] at this
    omega
  simp [active,push,different]

theorem suspended_read (c : Cell α) (r : Ref) (valid : active c r = true)
    (older : r.loan.token < c.next) :
    read (push c .shared) r = none := by simp [read,suspended c r valid older]

theorem suspended_write (c : Cell α) (r : Ref) (v : α) (valid : active c r = true)
    (older : r.loan.token < c.next) :
    write (push c .shared) r v = none := by simp [write,suspended c r valid older]

theorem child_release (c : Cell α) (kind : Kind) :
    release (push c kind) (handle c kind) = some {c with next := c.next+1} := by
  rw [release,active_new]
  rfl

theorem parent_restored (c : Cell α) (r : Ref) :
    active {c with next := c.next+1} r = active c r := rfl

theorem new_token_distinct (c : Cell α) (kind : Kind) :
    handle {c with next := c.next+1} kind ≠ handle c kind := by
  intro eq
  have h := congrArg (fun r : Ref => r.loan.token) eq
  simp [handle] at h

theorem owner_change_refused (c : Cell α) (v : Option α) (kind : Kind) :
    replace (push c kind) v = none := rfl

theorem owner_replaced_stale (c : Cell α) (r : Ref) (v : Option α)
    (current : r.epoch = c.epoch) :
    read {c with epoch := c.epoch+1,contents := v} r = none := by
  simp [read,active,current]

theorem released_fresh_stale (owner : Nat) (value : α) (kind : Kind) :
    read {fresh owner value with next := 1} (handle (fresh owner value) kind) = none := by simp [read,active,fresh,handle]

/-- All loan tokens were issued earlier than the next free token, and the
    live stack contains no token twice. This ensures that the currently
    suspended handle can never alias the freshly issued child. -/
def Valid (c : Cell α) : Prop :=
  (∀ l ∈ c.loans, l.token < c.next) ∧ (c.loans.map Loan.token).Nodup

theorem fresh_valid (owner : Nat) (value : α) : Valid (fresh owner value) := by
  simp [Valid,fresh]

theorem push_valid (c : Cell α) (kind : Kind) (valid : Valid c) : Valid (push c kind) := by
  unfold Valid
  constructor
  · intro l member
    simp [push] at member
    rcases member with rfl|member
    · simp [push,handle]
    · exact Nat.lt_succ_of_lt (valid.1 l member)
  · simp [push,handle,valid.2]
    intro l member same
    have before := valid.1 l member
    omega

theorem release_valid (c : Cell α) (r : Ref) (valid : Valid c)
    {d : Cell α} (released : release c r = some d) : Valid d := by
  unfold release at released
  split at released
  · simp only [Option.some.injEq] at released
    subst d
    constructor
    · intro l mem
      exact valid.1 l (List.mem_of_mem_tail mem)
    · rw [List.map_tail]
      exact valid.2.tail
  · contradiction

theorem active_older (c : Cell α) (r : Ref) (valid : Valid c) (current : active c r = true) :
    r.loan.token < c.next := by
  simp only [active,decide_eq_true_eq] at current
  have h := current.2.2
  cases hs : c.loans with
  | nil => simp [hs] at h
  | cons l ls =>
    simp [hs] at h
    exact valid.1 _ (by rw [hs,← h]; simp)

/-- A child issued after returning from a previous child cannot revalidate
    its old reference even if it has the same owner, epoch and loan kind. -/
theorem reissue_stale (c : Cell α) (kind : Kind) :
    active (push {c with next := c.next+1} kind) (handle c kind) = false := by
  simp [active,push,handle]

end RegexRel.SourceMatch.Trust.MirBorrow14
