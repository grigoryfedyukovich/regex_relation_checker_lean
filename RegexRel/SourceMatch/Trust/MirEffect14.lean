module

public import RegexRel.SourceMatch.Trust.MirBorrow14

/-! Stateful first-party or logical primitive call transfer. The callee
receives a fresh frame and the existing logical memory; its actual
updated memory and return value are the only results written back.
A mutable reborrow carries a fresh exclusive loan and suspends its
parent just as a shared reborrow does. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirEffect14

open MirFrame14
open MirBorrow14 (Cell Ref Kind active read write push handle release)

def call (copyable : α → Bool) (callee : μ → Frame α → Option (μ × α))
    (mem : μ) (f : Frame α) (operands : List Operand) (dest : Nat) :
    Option (μ × Frame α) := do
  let (vs,g) ← collect copyable f operands
  let (updated,ret) ← callee mem (args vs)
  let h ← init g dest ret
  return (updated,h)

theorem call_provenance {copyable : α → Bool} {callee : μ → Frame α → Option (μ × α)}
    {before after : μ} {f g : Frame α} {operands : List Operand} {dest : Nat}
    (done : call copyable callee before f operands dest = some (after,g)) :
    ∃ vs middle ret, collect copyable f operands = some (vs,middle) ∧
      callee before (args vs) = some (after,ret) ∧ middle dest = none ∧ g dest = some ret ∧
      ∀ j, j ≠ dest → g j = middle j := by
  unfold call at done
  cases got : collect copyable f operands with
  | none => simp [got] at done
  | some pair =>
    rcases pair with ⟨vs,middle⟩
    cases returned : callee before (args vs) with
    | none => simp [got,returned] at done
    | some result =>
      rcases result with ⟨memory,ret⟩
      cases installed : init middle dest ret with
      | none => simp [got,returned,installed] at done
      | some h =>
        simp [got,returned,installed] at done
        rcases done with ⟨rfl,rfl⟩
        obtain ⟨vacant,value,rest⟩ := init_preserves installed
        exact ⟨vs,middle,ret,rfl,returned,vacant,value,rest⟩

/-- Compiler-generated copy of a mutable reference at a known scoped call
    is interpreted as a temporary exclusive reborrow, not creation of
    a second independently usable mutable capability. -/
def reborrowExclusive (c : Cell α) (parent : Ref) : Option (Ref × Cell α) :=
  if active c parent && decide (parent.loan.kind = .exclusive) && c.contents.isSome
    then some (handle c .exclusive,push c .exclusive)
    else none

theorem suspended_any (c : Cell α) (r : Ref) (kind : Kind) (older : r.loan.token < c.next) :
    active (push c kind) r = false := by
  have different : (handle c kind).loan ≠ r.loan := by
    intro same
    have e := congrArg MirBorrow14.Loan.token same
    simp [handle] at e
    omega
  simp [active,push,different]

theorem reborrow_exclusive_exact (c : Cell α) (r : Ref) (v : α)
    (live : read c r = some v) (exclusive : r.loan.kind = .exclusive) :
    reborrowExclusive c r = some (handle c .exclusive,push c .exclusive) := by
  have issued : active c r = true := by
    unfold MirBorrow14.read at live
    split at live
    · assumption
    · contradiction
  have content : c.contents = some v := by simpa [MirBorrow14.read,issued] using live
  simp [reborrowExclusive,issued,exclusive,content]

theorem only_child_writes (c : Cell α) (r : Ref) (v : α)
    (older : r.loan.token < c.next) (owned : c.contents.isSome = true) :
    write (push c .exclusive) r v = none ∧
      write (push c .exclusive) (handle c .exclusive) v = some {push c .exclusive with contents := some v} := by
  constructor
  · simp [write,suspended_any c r .exclusive older]
  · have h : (handle c .exclusive).loan.kind = .exclusive := rfl
    have hc : (push c .exclusive).contents.isSome = true := owned
    simp [write,MirBorrow14.active_new,h,hc]

theorem child_write_release (c : Cell α) (v : α) (owned : c.contents.isSome = true) :
    (do let changed ← write (push c .exclusive) (handle c .exclusive) v
        release changed (handle c .exclusive)) =
      some {c with next := c.next+1,contents := some v} := by
  have hc : (push c .exclusive).contents.isSome = true := owned
  have hk : (handle c .exclusive).loan.kind = .exclusive := rfl
  simp [write,release,active,push,handle,owned]

end RegexRel.SourceMatch.Trust.MirEffect14
