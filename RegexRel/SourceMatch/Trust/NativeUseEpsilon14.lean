module

public import RegexRel.SourceMatch.Trust.NativeUseStep14
public import RegexRel.SourceMatch.Trust.NativeUseSearchSubset14

/-! Execute the epsilon worklist using the state vector that also supplies
the transition rows. Each successful pop loads its own vector of successors.
Neither the closure program nor the worker takes a logical graph as input.
The representation proof covers arbitrary rows, including cycles. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeUseEpsilon14

open NativeDomainOwners14 (State)
open NativeUseStep14 (NfaView stateHeader)
open NativeUseSearchSubset14 (SubsetAt subset subset_exact)
open RustNfaArena (Nfa readState)
open MatchRelA4ClosureStorage (arrayPop)
open Epsilon (Frame Run scan finish)

structure View where
  graph : NfaView
  offset : Nat

def address (v : View) (h : VecHeader14.Header) (id : Nat) :=
  h.data + v.graph.stateStride * id + v.offset

def read (s : State) (v : View) (id : Nat) : Option (List Nat) := do
  let h ← stateHeader v.graph s
  guard (id < h.len)
  subset s (address v h id)

structure Rows (s : State) (v : View) (g : Nfa) : Prop where
  table : ∃ h, stateHeader v.graph s = some h ∧ h.len = g.states.length ∧
    ∀ i row, readState g.states i = some row → SubsetAt s (address v h i) row.epsilon

theorem Rows.later {s t : State} {v g} (h : Rows s v g) (same : t.bytes = s.bytes) :
    Rows t v g := by
  obtain ⟨hd,loaded,len,rows⟩ := h.table
  refine ⟨hd,by simpa [stateHeader,same] using loaded,len,?_⟩
  intro i row found
  exact ⟨by simpa only [same] using (rows i row found).words⟩

theorem projected {s v g} (h : Rows s v g) (i : Nat) :
    read s v i = (readState g.states i).map RustNfaArena.State.epsilon := by
  obtain ⟨hd,loaded,len,rows⟩ := h.table
  cases found : readState g.states i with
  | none =>
    have high : ¬ i < hd.len := by
      rw [len]
      change g.states[i]? = none at found
      exact Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp found)
    simp [read,loaded,high,guard]
  | some row =>
    have low : i < hd.len := by
      rw [len]
      by_contra tooHigh
      have miss : g.states[i]? = none := List.getElem?_eq_none (by omega)
      cases miss.symm.trans found
    simp [read,loaded,low,guard,subset_exact (rows i row found)]

/-- Preserve the dependent trace, including the PC and fault at a failed
pop, missing row or refused worklist push. -/
def drain (s : State) (v : View) (slots : Nat) : Nat → Frame → Run 13 24 Frame
  | 0, w =>
    if w.pending.size = 0 then .ok ⟨[14,24],rfl⟩ w
    else .stop 13 ⟨[],rfl⟩ .popBudget
  | fuel+1, w =>
    match arrayPop w.pending with
    | none => .ok ⟨[14,24],rfl⟩ w
    | some (id,rest) =>
      match read s v id with
      | none => .stop 15 ⟨[14,15],rfl⟩ (.row id)
      | some ids =>
        let inner := scan .target slots ids ⟨w.flags,rest⟩
        (inner.andThen (drain s v slots fuel)).prepend ⟨[14,15,16,17,18],rfl⟩

theorem drain_exact {s v g} (h : Rows s v g) (slots fuel : Nat) :
    drain s v slots fuel = Epsilon.drain g slots fuel := by
  induction fuel with
  | zero => funext w; rw [drain,Epsilon.drain]
  | succ fuel ih =>
    funext w
    rw [drain,Epsilon.drain,ih]
    cases arrayPop w.pending with
    | none => rfl
    | some pair =>
      obtain ⟨i,rest⟩ := pair
      simp only [projected h,List.getElem?_toArray,RustNfaArena.readState]
      cases g.states[i]? <;> rfl

def execute (s : State) (v : View) (slots : Nat) (seeds : List Nat) :
    Option (Run 0 29 (List Nat)) := do
  let h ← stateHeader v.graph s
  let fresh : Frame := ⟨Array.replicate h.len false,#[]⟩
  let seeded := scan .seed slots seeds fresh
  return ((seeded.andThen (drain s v slots h.len)).andThen finish).prepend ⟨[1,2,3,4,5],rfl⟩

theorem execute_exact {s v g} (h : Rows s v g) (slots : Nat) (seeds : List Nat) :
    execute s v slots seeds = some (Epsilon.execute g slots seeds) := by
  obtain ⟨hd,loaded,len,_⟩ := h.table
  simp [execute,loaded,len,drain_exact h,Epsilon.execute]

def close (s : State) (v : View) (slots : Nat) (seeds : List Nat) : Option (List Nat) :=
  (execute s v slots seeds).bind Run.result

theorem close_exact {s v g} (h : Rows s v g) (slots : Nat) (seeds : List Nat) :
    close s v slots seeds = RustNfaSubset.closureSubset g slots seeds := by
  rw [close,execute_exact h,Option.bind_some,Epsilon.execute_eq]

end RegexRel.SourceMatch.Trust.NativeUseEpsilon14
