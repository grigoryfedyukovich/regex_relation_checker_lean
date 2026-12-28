module

/-! A cumulative allocator budget. Accepted heap-payload allocations debit
their full size. A placement failure reports a separate outcome. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativePlacementPayMeter14

structure Request where
  line : Nat
  header : Nat
  owner : Nat
  epoch : Nat
  data : Nat
  capacity : Nat
  alignment : Nat
  deriving DecidableEq, Repr

def Request.bytes (r : Request) : Nat := 8 * r.capacity

def Request.endpoint (r : Request) : Nat := r.data + r.bytes

inductive Stop (Checkpoint : Type) where
  | denied (checkpoint : Checkpoint) (request : Request)
  | unavailable (checkpoint : Checkpoint) (request : Request)
  | invalid (checkpoint : Checkpoint)

structure Receipt (Checkpoint α : Type) where
  accepted : List Request
  remaining : Nat
  outcome : Except (Stop Checkpoint) α

abbrev Exec (Checkpoint α : Type) := Nat → Receipt Checkpoint α

def pure (a : α) : Exec Checkpoint α :=
  fun funds => ⟨[], funds, .ok a⟩

def reject (checkpoint : Checkpoint) : Exec Checkpoint α :=
  fun funds => ⟨[], funds, .error (.invalid checkpoint)⟩

def lift (checkpoint : Checkpoint) (action : Unit → Option α) : Exec Checkpoint α :=
  fun funds =>
    match action () with
    | some value => ⟨[], funds, .ok value⟩
    | none => ⟨[], funds, .error (.invalid checkpoint)⟩

def Receipt.prepend (r : Receipt Checkpoint α) (earlier : List Request) : Receipt Checkpoint α :=
  ⟨earlier ++ r.accepted, r.remaining, r.outcome⟩

def bind (p : Exec Checkpoint α) (next : α → Exec Checkpoint β) : Exec Checkpoint β :=
  fun funds =>
    let r := p funds
    match r.outcome with
    | .error reason => ⟨r.accepted, r.remaining, .error reason⟩
    | .ok value => (next value r.remaining).prepend r.accepted

/-- Test funds before calling the allocator. A funded placement rejected by
the storage model does not debit the meter or issue an admitted request. -/
def gate (checkpoint : Checkpoint) (request : Request) (alloc : Unit → Option α) :
    Exec Checkpoint α :=
  fun funds =>
    if request.bytes ≤ funds then
      match alloc () with
      | some value => ⟨[request], funds - request.bytes, .ok value⟩
      | none => ⟨[], funds, .error (.unavailable checkpoint request)⟩
    else ⟨[], funds, .error (.denied checkpoint request)⟩

theorem gate_denied {checkpoint : Checkpoint} {request funds} (alloc : Unit → Option α)
    (short : funds < request.bytes) :
    gate checkpoint request alloc funds = ⟨[], funds, .error (.denied checkpoint request)⟩ := by
  simp [gate, Nat.not_le.mpr short]

theorem gate_unavailable {checkpoint : Checkpoint} {request funds} {alloc : Unit → Option α}
    (enough : request.bytes ≤ funds) (missing : alloc () = none) :
    gate checkpoint request alloc funds = ⟨[], funds, .error (.unavailable checkpoint request)⟩ := by
  simp [gate, enough, missing]

theorem gate_accepted {checkpoint : Checkpoint} {request funds} {alloc : Unit → Option α} {value}
    (enough : request.bytes ≤ funds) (allocated : alloc () = some value) :
    gate checkpoint request alloc funds = ⟨[request], funds - request.bytes, .ok value⟩ := by
  simp [gate, enough, allocated]

def Receipt.conserves (r : Receipt Checkpoint α) (funds : Nat) : Prop :=
  r.remaining + (r.accepted.map Request.bytes).sum = funds

theorem pure_conserves (value : α) (funds : Nat) :
    (pure (Checkpoint := Checkpoint) value funds).conserves funds := by
  simp [pure, Receipt.conserves]

theorem lift_conserves (checkpoint : Checkpoint) (action : Unit → Option α) (funds : Nat) :
    (lift checkpoint action funds).conserves funds := by
  cases ran : action () <;> simp [lift, Receipt.conserves, ran]

theorem reject_conserves (checkpoint : Checkpoint) (funds : Nat) :
    (reject (α := α) checkpoint funds).conserves funds := by
  simp [reject, Receipt.conserves]

theorem gate_conserves (checkpoint : Checkpoint) (request : Request)
    (alloc : Unit → Option α) (funds : Nat) :
    (gate checkpoint request alloc funds).conserves funds := by
  unfold gate
  split
  · rename_i enough
    cases alloc () <;> simp [Receipt.conserves, Nat.sub_add_cancel enough]
  · simp [Receipt.conserves]

theorem bind_conserves {p : Exec Checkpoint α} {next : α → Exec Checkpoint β} {funds : Nat}
    (earlier : (p funds).conserves funds)
    (suffix : ∀ value remaining, (next value remaining).conserves remaining) :
    (bind p next funds).conserves funds := by
  unfold bind
  cases ran : (p funds).outcome with
  | error reason =>
    simpa [ran, Receipt.conserves] using earlier
  | ok value =>
    have rest := suffix value (p funds).remaining
    simp only [ran, Receipt.conserves, Receipt.prepend, List.map_append, List.sum_append] at *
    omega

theorem bind_accepted {p : Exec Checkpoint α} {next : α → Exec Checkpoint β}
    {funds : Nat} {accepted value remaining} (ran : p funds = ⟨accepted, remaining, .ok value⟩) :
    bind p next funds = (next value remaining).prepend accepted := by
  simp [bind, ran]

theorem bind_stopped {p : Exec Checkpoint α} {next : α → Exec Checkpoint β}
    {funds : Nat} {accepted reason remaining} (ran : p funds = ⟨accepted, remaining, .error reason⟩) :
    bind p next funds = ⟨accepted, remaining, .error reason⟩ := by
  simp [bind, ran]

end RegexRel.SourceMatch.Trust.NativePlacementPayMeter14
