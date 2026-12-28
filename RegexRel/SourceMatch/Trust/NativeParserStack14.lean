module

public import RegexRel.SourceMatch.Trust.NativeParserFrame14
public import RegexRel.SourceMatch.Trust.NativeRepeatReturn14

/-! Derive the frame at both calls from a single vacant suffix before
repetition entry. The receiver and start offset survive as actual values
at the checked stack addresses. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserStack14

open NativeFrame14 (Stack Region Cell init enter setCell splice argumentCells)
open NativeParserFrame14
open NativeRepeatReturn14 (Value AtomResult copyable Ready scratch)

variable {ρ ε : Type}

abbrev Store (ρ ε : Type) := Stack (Value ρ ε)

def repeatIn (b : Nat) (s : Store ρ ε) (r : ρ) :=
  splice (repeatFrame b) s (argumentCells [.self r])

def flagged (b : Nat) (s : Store ρ ε) (r : ρ) :=
  setCell (repeatIn b s r) (b+88) (.initialized (.flag false))

def atomIn (b : Nat) (s : Store ρ ε) (r : ρ) :=
  splice (atomFrame b) (flagged b s r) (argumentCells [.self r])

def started (b : Nat) (s : Store ρ ε) (r : ρ) (lo : Nat) :=
  setCell (atomIn b s r) ((atomFrame b).base+2) (.initialized (.word lo))

def classIn (b : Nat) (s : Store ρ ε) (r : ρ) (lo : Nat) :=
  splice (classFrame b) (started b s r lo) (argumentCells [.self r,.word lo])

variable {b cap : Nat} {s : Store ρ ε} {r : ρ} {lo : Nat}

theorem repeat_loc {j : Nat} (range : j < 89) (diff : j ≠ 1) :
    repeatIn b s r (b+j) = .vacant := by
  change repeatIn b s r ((repeatFrame b).base+j) = _
  rw [repeatIn,NativeFrame14.splice_inside range]
  cases j with
  | zero => rfl
  | succ j =>
    have h : j ≠ 0 := by omega
    simp [argumentCells,h]

theorem atom_loc {j : Nat} (range : j < 94) (diff : j ≠ 1) :
    atomIn b s r ((atomFrame b).base+j) = .vacant := by
  rw [atomIn,NativeFrame14.splice_inside range]
  cases j with
  | zero => rfl
  | succ j =>
    have h : j ≠ 0 := by omega
    simp [argumentCells,h]

theorem class_loc {j : Nat} (range : j < 100) (one : j ≠ 1) (two : j ≠ 2) :
    classIn b s r lo ((classFrame b).base+j) = .vacant := by
  rw [classIn,NativeFrame14.splice_inside range]
  cases j with
  | zero => rfl
  | succ j =>
    have h : 2 ≤ j := by omega
    simp [argumentCells,List.getElem?_eq_none (show ([.self r,.word lo] : List (Value ρ ε)).length ≤ j from h)]

theorem atom_self (b : Nat) (s : Store ρ ε) (r : ρ) :
    atomIn b s r ((atomFrame b).base+1) = .initialized (.self r) := by
  rw [atomIn,NativeFrame14.splice_inside (by change 1 < 94; decide)]
  rfl

theorem class_args (b : Nat) (s : Store ρ ε) (r : ρ) (lo : Nat) :
    classIn b s r lo ((classFrame b).base+1) = .initialized (.self r) ∧
    classIn b s r lo ((classFrame b).base+2) = .initialized (.word lo) := by
  rw [classIn,NativeFrame14.splice_inside (by change 1 < 100; decide),
    NativeFrame14.splice_inside (by change 2 < 100; decide)]
  exact ⟨rfl,rfl⟩

theorem atom_entry (room : classRoom b cap) (fresh : VacantAbove b cap s) (r : ρ) :
    enter (repeatFrame b) s [.self r] = some (repeatIn b s r) ∧
    init cap (repeatFrame b) (repeatIn b s r) 88 (.flag false) = some (flagged b s r) ∧
    push cap (repeatFrame b) (atomFrame b) copyable (flagged b s r) [1] =
      some (atomIn b s r) ∧
    VacantAbove (RegionEnd (atomFrame b)) cap (atomIn b s r) := by
  have tail : VacantAbove (RegionEnd (repeatFrame b)) cap (flagged b s r) := by
    apply VacantAbove.preserve (r := repeatFrame b) (fresh.after (Nat.le_add_right b 89))
    intro a outside
    have ne : a ≠ b+88 := by
      change ¬ (b ≤ a ∧ a < b + 89) at outside
      omega
    simp [flagged,setCell,ne,repeatIn,NativeFrame14.splice_outside outside]
  have self : flagged b s r ((repeatFrame b).base+1) = .initialized (.self r) := by
    rw [flagged,setCell,ite_eq_right (by change b+1 ≠ b+88;omega),repeatIn,
      NativeFrame14.splice_inside (by change 1 < 89; decide)]
    rfl
  have launched := repeat_push (copyable := copyable) room tail self rfl
  refine ⟨enter_vacant (repeat_fits room) fresh (by change 1 < 89; decide),?_,launched,
    (push_restores launched).2.2 tail⟩
  have loc := NativeFrame14.locate_of_within (repeat_fits room) (show 88 < 89 by decide)
  simp [init,loc,show (repeatFrame b).base = b from rfl,repeat_loc (j := 88) (by decide) (by decide),Cell.value,flagged]

theorem class_entry (room : classRoom b cap) (fresh : VacantAbove b cap s) (r : ρ) (lo : Nat) :
    init cap (atomFrame b) (atomIn b s r) 2 (.word lo) = some (started b s r lo) ∧
    push cap (atomFrame b) (classFrame b) copyable (started b s r lo) [1,2] =
      some (classIn b s r lo) ∧
    VacantAbove (RegionEnd (classFrame b)) cap (classIn b s r lo) := by
  have tail : VacantAbove (RegionEnd (atomFrame b)) cap (started b s r lo) := by
    apply VacantAbove.preserve (atom_entry room fresh r).2.2.2
    intro a outside
    have ne : a ≠ (atomFrame b).base+2 := by
      intro eq
      exact outside (eq ▸ NativeFrame14.address_contains (by change 2 < 94; decide))
    simp [started,setCell,ne]
  have recv : started b s r lo ((atomFrame b).base+1) = .initialized (.self r) := by
    simp [started,setCell,atom_self]
  have byte : started b s r lo ((atomFrame b).base+2) = .initialized (.word lo) := by
    simp [started,setCell]
  have launched := atom_push (copyable := copyable) room tail recv byte rfl rfl
  refine ⟨?_,launched,(push_restores launched).2.2 tail⟩
  have loc := NativeFrame14.locate_of_within (atom_fits room) (show 2 < 94 by decide)
  simp [init,loc,atom_loc (j := 2) (by decide) (by decide),Cell.value,started]

end RegexRel.SourceMatch.Trust.NativeParserStack14
