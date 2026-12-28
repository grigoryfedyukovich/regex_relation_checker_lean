module

public import RegexRel.SourceMatch.Trust.NativeParserStack14

/-! Write back the callee's returned value and reclaim its scratch storage.
The nested path reaches repetition by two pops. The direct path uses one.
Both establish the preconditions of the MIR Try branch. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.NativeParserPop14

open NativeFrame14 (Cell Stack Region setCell splice)
open NativeParserFrame14
open NativeParserStack14
open NativeRepeatReturn14 (Value AtomResult Ready scratch)

variable {ρ ε : Type} {b cap : Nat} {s : Store ρ ε} {r : ρ} {lo : Nat}

def publish (f : Region) (t : Store ρ ε) (v : AtomResult ε) :=
  setCell t f.base (.initialized (.result v))

def Restored (b cap : Nat) (s t : Store ρ ε) (r : ρ) (v : AtomResult ε) : Prop :=
  Ready cap (repeatFrame b) t r v ∧
  VacantAbove (RegionEnd (repeatFrame b)) cap t ∧
  ∀ a, ∀ (_lt : a < b), t a = s a

theorem pre_repeat (b : Nat) (s : Store ρ ε) (r : ρ) (a : Nat) (before : a < b + 89) :
    atomIn b s r a = flagged b s r a := by
  apply NativeFrame14.splice_outside
  exact fun inside => (Nat.not_le.mpr before) inside.1

theorem pre_atom (b : Nat) (s : Store ρ ε) (r : ρ) (lo a : Nat)
    (before : a < b + 89) : classIn b s r lo a = flagged b s r a := by
  have out : ¬ (classFrame b).contains a := by
    change ¬ (b+89+94 ≤ a ∧ a < b+89+94+100)
    omega
  have ne : a ≠ (atomFrame b).base+2 := by change a ≠ b+89+2; omega
  simp [classIn,NativeFrame14.splice_outside out,started,setCell,ne,pre_repeat b s r a before]

theorem ready {v : AtomResult ε} {t : Store ρ ε} (room : classRoom b cap)
    (stored : t (b+4) = .initialized (.result v))
    (same : ∀ a, ∀ (_lt : a < b+89), ∀ (_diff : a ≠ b+4), t a = flagged b s r a)
    (tail : VacantAbove (RegionEnd (repeatFrame b)) cap t) :
    Restored b cap s t r v := by
  refine ⟨⟨repeat_fits room,by change 89 ≤ 89; decide,?_,stored,?_,?_⟩,tail,?_⟩
  · change t (b+1) = _
    rw [same _ (by omega) (by omega),flagged,setCell,ite_eq_right (by omega)]
    change repeatIn b s r ((repeatFrame b).base+1) = _
    rw [repeatIn,NativeFrame14.splice_inside (by change 1 < 89; decide)]
    rfl
  · change t (b+88) = _
    rw [same _ (by omega) (by omega)]
    simp [flagged,setCell]
  · intro j mem
    simp only [scratch,List.mem_cons,List.not_mem_nil,or_false] at mem
    have range : j < 89 := by omega
    change (t (b+j)).value = _
    rw [same _ (by omega) (by omega),flagged,setCell,ite_eq_right (by omega),
      repeat_loc range (by omega)]
    rfl
  · intro a lt
    have out : ¬ (repeatFrame b).contains a := fun inside => Nat.not_le.mpr lt inside.1
    rw [same _ (by omega) (by omega),flagged,setCell,ite_eq_right (by omega),
      repeatIn,NativeFrame14.splice_outside out]

theorem direct (room : classRoom b cap) (fresh : VacantAbove b cap s) (r : ρ) (v : AtomResult ε) :
    ∃ t, pop cap (repeatFrame b) (atomFrame b) (publish (atomFrame b) (atomIn b s r) v) 4 = some t ∧
      Restored b cap s t r v := by
  let z := publish (atomFrame b) (atomIn b s r) v
  have ret : z (atomFrame b).base = .initialized (.result v) := by simp [z,publish,setCell]
  have same (a : Nat) (lt : a < b+89) : z a = flagged b s r a := by
    have ne : a ≠ (atomFrame b).base := Nat.ne_of_lt lt
    simp [z,publish,setCell,ne,pre_repeat _ _ _ a lt]
  have dest : (z ((repeatFrame b).base+4)).value = none := by
    change (z (b+4)).value = _
    rw [same _ (by omega),flagged,setCell,ite_eq_right (by omega),
      repeat_loc (by decide) (by decide)]
    rfl
  have ran := atom_pop room ret dest
  obtain ⟨w,src,_,at4,_,other,suffix⟩ := pop_restores ran
  rw [ret] at src
  cases src
  refine ⟨_,ran,ready room at4 ?_ (suffix ?_)⟩
  · intro a lt ne
    exact (other a (fun inside => Nat.not_le.mpr lt inside.1) ne).trans (same a lt)
  · apply VacantAbove.preserve (atom_entry room fresh r).2.2.2
    intro a out
    have ne : a ≠ (atomFrame b).base := by
      rintro rfl
      exact out ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 94; decide)⟩
    simp [z,publish,setCell,ne]

theorem nested (room : classRoom b cap) (fresh : VacantAbove b cap s) (r : ρ) (lo : Nat)
    (v : AtomResult ε) :
    ∃ t, returnClass cap b (publish (classFrame b) (classIn b s r lo) v) = some t ∧
      Restored b cap s t r v := by
  let z := publish (classFrame b) (classIn b s r lo) v
  have ret : z (classFrame b).base = .initialized (.result v) := by simp [z,publish,setCell]
  have same (a : Nat) (lt : a < b+89) : z a = flagged b s r a := by
    have ne : a ≠ (classFrame b).base := by change a ≠ b+89+94;omega
    simp [z,publish,setCell,ne,pre_atom _ _ _ _ a lt]
  have dest : (z ((repeatFrame b).base+4)).value = none := by
    change (z (b+4)).value = _
    rw [same _ (by omega),flagged,setCell,ite_eq_right (by omega),
      repeat_loc (by decide) (by decide)]
    rfl
  have openAtom : (z (atomFrame b).base).value = none := by
    have ne : (atomFrame b).base ≠ (classFrame b).base := by change b+89 ≠ b+89+94;omega
    have out : ¬ (classFrame b).contains (atomFrame b).base :=
      fun h => Nat.not_le.mpr (show b+89 < b+89+94 by omega) h.1
    have zero := atom_loc (b := b) (s := s) (r := r) (j := 0) (by decide) (by decide)
    simp [z,publish,setCell,ne,classIn,NativeFrame14.splice_outside out,started,
      show atomIn b s r (atomFrame b).base = .vacant from zero,Cell.value]
  have ran := returnClass_exact room ret openAtom dest
  obtain ⟨w,src,at4,_,other,suffix⟩ := returnClass_restores ran
  rw [ret] at src
  cases src
  refine ⟨_,ran,ready room at4 ?_ (suffix ?_)⟩
  · intro a lt ne
    have out : ¬ (classFrame b).contains a :=
      fun h => Nat.not_le.mpr (show a < b+89+94 by omega) h.1
    exact (other a (fun inside => Nat.not_le.mpr lt inside.1) out ne).trans (same a lt)
  · apply VacantAbove.preserve (class_entry room fresh r lo).2.2
    intro a out
    have ne : a ≠ (classFrame b).base := by
      rintro rfl
      exact out ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 100; decide)⟩
    simp [z,publish,setCell,ne]

end RegexRel.SourceMatch.Trust.NativeParserPop14
