module

public import RegexRel.MirEntry

@[expose] public section
namespace RegexRel.MirDeadline

open MirTrace MirLocals MirEntry
open RustNfaMatch (Key expired)
open SliceBackend (Table snapshot card_view)

def poll : List Nat := [9,10,12,14,15]
def timeoutTrace := poll ++ [16,17,18,19,47,48]

def polled (c : Context) (a : Scalar) (w : List Scalar) (cur : Key)
    (t : Table) (i : Nat) (scratch : Key) : Regs :=
  {frame w cur t i with
    item := some a,cloned := scratch,reads := i+1,
    elapsed := c.nanos i,flag := decide (c.deadline * 1000000 ≤ c.nanos i)}

theorem dispatch (c : Context) (a : Scalar) (w : List Scalar) (cur : Key)
    (t : Table) (i : Nat) (scratch : Key) :
    run (machine c) poll (head (a :: w) cur t i scratch) =
      some (if c.deadline ≤ ms c i then 16 else 20,polled c a w cur t i scratch) := by
  have pre : run (machine c) [9,10,12,14] (head (a :: w) cur t i scratch) =
      some (15,polled c a w cur t i scratch) := rfl
  have split : run (machine c) [15] (15,polled c a w cur t i scratch) =
      some (if c.deadline ≤ ms c i then 16 else 20,polled c a w cur t i scratch) := by
    apply branch (pred := .flag) (a := 20) (b := 16) rfl
    simp only [test,polled,decide_eq_true_eq,time_test]
  exact join pre split

theorem live {c : Context} {i} (early : ms c i < c.deadline)
    (a : Scalar) (w : List Scalar) (cur : Key) (t : Table) (scratch : Key) :
    run (machine c) poll (head (a :: w) cur t i scratch) =
      some (20,polled c a w cur t i scratch) := by
  rw [dispatch,ite_eq_right (Nat.not_le.mpr early)]

theorem timeout {c : Context} {i} (late : c.deadline ≤ ms c i)
    (a : Scalar) (w : List Scalar) (cur : Key) (t : Table) (scratch : Key) :
    run (machine c) timeoutTrace (head (a :: w) cur t i scratch) =
      some (halt (answer c (expired (snapshot cur t i)) w.length)) := by
  have h := dispatch c a w cur t i scratch
  rw [ite_eq_left late] at h
  unfold answer expired snapshot
  rw [card_view]
  exact join h (ys := [16,17,18,19,47,48]) rfl

/-- The terminal timing is a separate observation and need not equal the poll. -/
theorem timing (c : Context) (i : Nat) (cur : Key) (t : Table) (n : Nat) :
    let o := answer c (expired (snapshot cur t i)) n
    o.analysisMs = ms c (i+1) ∧ o.reads = i+2 ∧ o.generated = i ∧ o.remaining = n :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem blocked_add (c : Context) (r : Regs) (full : maxWord ≤ r.generated) :
    step (machine c) (20,r) = none := by
  change (add r).map (fun v => (21,v)) = none
  rw [(overflow r).mpr full]
  rfl

end RegexRel.MirDeadline
