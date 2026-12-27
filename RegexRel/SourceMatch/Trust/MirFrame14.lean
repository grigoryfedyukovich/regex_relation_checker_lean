module

public import RegexRel.Alphabet

/-! Local storage and call-frame transfer for selected printed MIR bodies.
A move consumes its slot; a copy is admitted only for a value with the
specified Copy predicate. Call arguments are evaluated in order, in the
caller frame, and then installed in a fresh callee frame. The return
value alone is written back. This does not model the native stack pointer,
provenance of raw pointers, or the compiler's validity judgments. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirFrame14

abbrev Frame (α : Type) := Nat → Option α

def empty : Frame α := fun _ => none

def put (f : Frame α) (k : Nat) (v : Option α) : Frame α :=
  fun j => if j = k then v else f j

@[simp] theorem empty_read (k : Nat) : (empty : Frame α) k = none := rfl
@[simp] theorem put_same (f : Frame α) (k : Nat) (v : Option α) :
    put f k v k = v := by simp [put]
@[simp] theorem put_other (f : Frame α) (k j : Nat) (v : Option α) (different : j ≠ k) :
    put f k v j = f j := by simp [put,different]

def init (f : Frame α) (k : Nat) (v : α) : Option (Frame α) :=
  match f k with
  | none => some (put f k (some v))
  | some _ => none

inductive Operand where
  | copy (slot : Nat)
  | move (slot : Nat)
  deriving DecidableEq, Repr

def fetch (copyable : α → Bool) (f : Frame α) : Operand → Option (α × Frame α)
  | .copy k => do
    let v ← f k
    if copyable v then some (v,f) else none
  | .move k => do
    let v ← f k
    return (v,put f k none)

theorem fetch_copy {copyable : α → Bool} {f : Frame α} {k : Nat} {v : α} :
    fetch copyable f (.copy k) = some (v,f) ↔ f k = some v ∧ copyable v = true := by
  cases h : f k with
  | none => simp [fetch,h]
  | some w => cases hc : copyable w <;> simp [fetch,h,hc] <;> aesop

theorem copy_preserves {copyable : α → Bool} {f g : Frame α} {k : Nat} {v : α}
    (read : fetch copyable f (.copy k) = some (v,g)) :
    g = f ∧ f k = some v ∧ copyable v = true := by
  cases h : f k with
  | none => simp [fetch,h] at read
  | some w => cases hc : copyable w <;> simp [fetch,h,hc] at read <;> aesop

theorem move_consumes {copyable : α → Bool} {f g : Frame α} {k : Nat} {v : α}
    (read : fetch copyable f (.move k) = some (v,g)) :
    f k = some v ∧ g k = none ∧ ∀ j, j ≠ k → g j = f j := by
  cases h : f k <;> simp [fetch,h] at read
  rcases read with ⟨rfl,rfl⟩
  exact ⟨rfl,by simp,fun j different => by simp [different]⟩

theorem dead_slot_refuses (copyable : α → Bool) (f : Frame α) (k : Nat)
    (dead : f k = none) :
    fetch copyable f (.move k) = none ∧ fetch copyable f (.copy k) = none := by
  simp [fetch,dead]

theorem repeated_move_refused (copyable : α → Bool) (f : Frame α) (k : Nat) :
    (do let (_,g) ← fetch copyable f (.move k); fetch copyable g (.move k)) = none := by
  cases h : f k <;> simp [fetch,h]

theorem init_preserves {f g : Frame α} {k : Nat} {v : α}
    (written : init f k v = some g) :
    f k = none ∧ g k = some v ∧ ∀ j, j ≠ k → g j = f j := by
  cases h : f k <;> simp [init,h] at written
  subst g
  exact ⟨rfl,by simp,fun j different => by simp [different]⟩

/-- Evaluate operands left-to-right; later operands see earlier moves. -/
def collect (copyable : α → Bool) (f : Frame α) :
    List Operand → Option (List α × Frame α)
  | [] => some ([],f)
  | op::ops => do
      let (v,g) ← fetch copyable f op
      let (vs,h) ← collect copyable g ops
      return (v::vs,h)

/-- Callee numbered argument slots start at _1. Never import caller scratch
    locals or the caller's return slot. -/
def install (f : Frame α) (k : Nat) : List α → Frame α
  | [] => f
  | v::vs => install (put f k (some v)) (k+1) vs

def args (vs : List α) : Frame α := install empty 1 vs

theorem install_before (f : Frame α) (k j : Nat) (vs : List α)
    (before : j < k) : install f k vs j = f j := by
  induction vs generalizing f k with
  | nil => rfl
  | cons v vs ih =>
    rw [install,ih _ _ (by omega)]
    simp [show j ≠ k by omega]

theorem install_after (f : Frame α) (k j : Nat) (vs : List α)
    (after : k + vs.length ≤ j) : install f k vs j = f j := by
  induction vs generalizing f k with
  | nil => rfl
  | cons v vs ih =>
    rw [install,ih _ _ (by simp at after; omega)]
    simp [show j ≠ k by simp at after; omega]

theorem install_argument (f : Frame α) (k i : Nat) (vs : List α) (v : α)
    (atIndex : vs[i]? = some v) : install f k vs (k+i) = some v := by
  induction vs generalizing f k i with
  | nil => simp at atIndex
  | cons head tail ih =>
    cases i with
    | zero =>
      simp at atIndex
      subst head
      simp only [install,Nat.add_zero]
      rw [install_before _ _ _ _ (by omega)]
      simp
    | succ i =>
      have found : tail[i]? = some v := by simpa using atIndex
      rw [install]
      have eq : k + (i+1) = (k+1)+i := by omega
      rw [eq]
      exact ih _ _ _ found

@[simp] theorem args_return_empty (vs : List α) : args vs 0 = none := by
  rw [args,install_before _ _ _ _ (by decide)]
  rfl

theorem args_scratch_empty (vs : List α) (j : Nat) (outside : vs.length < j) :
    args vs j = none := by
  rw [args,install_after _ _ _ _ (by omega)]
  rfl

theorem args_argument (vs : List α) (i : Nat) (v : α) (atIndex : vs[i]? = some v) :
    args vs (i+1) = some v := by
  rw [Nat.add_comm]
  exact install_argument _ _ _ _ _ atIndex

/-- A return has exactly one payload. Failed callee executions do not
    synthesize a return value. The caller's destination must be vacant. -/
def call (copyable : α → Bool) (callee : Frame α → Option α)
    (f : Frame α) (operands : List Operand) (dest : Nat) : Option (Frame α) := do
  let (vs,g) ← collect copyable f operands
  let ret ← callee (args vs)
  init g dest ret

theorem call_provenance {copyable : α → Bool} {callee : Frame α → Option α}
    {f g : Frame α} {operands : List Operand} {dest : Nat}
    (done : call copyable callee f operands dest = some g) :
    ∃ vs middle ret, collect copyable f operands = some (vs,middle) ∧
      callee (args vs) = some ret ∧ middle dest = none ∧ g dest = some ret ∧
      ∀ j, j ≠ dest → g j = middle j := by
  unfold call at done
  cases got : collect copyable f operands with
  | none => simp [got] at done
  | some pair =>
    rcases pair with ⟨vs,middle⟩
    cases returned : callee (args vs) with
    | none => simp [got,returned] at done
    | some ret =>
      simp only [got] at done
      change (callee (args vs)).bind (init middle dest) = some g at done
      rw [returned,Option.bind_some] at done
      obtain ⟨vacant,result,rest⟩ := init_preserves done
      exact ⟨vs,middle,ret,rfl,returned,vacant,result,rest⟩

end RegexRel.SourceMatch.Trust.MirFrame14
