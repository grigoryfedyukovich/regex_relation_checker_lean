import RegexRel.OneReader.RelocateSccRank

/-! One block allowance covers every old local budget reached on this
input. Taking the maximum over possible indices avoids any assumption
of a computable schedule or a uniform bound for all inputs. -/
namespace RegexRel.OneReader.Relocate
open ParserGroup (Id SccLocalBudget)

def required (b : SccLocalBudget) : Nat :=
  b.cursorBlocks + b.atomClip + b.atomClass + b.atomBlocks + b.braceNumber +
  b.braceBlocks + b.repeatBlocks + b.concatBlocks + b.altBlocks

private def largest {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x n => max (f x) n) 0

private theorem largest_ge {α : Type} {l : List α} {x : α} (f : α → Nat) (h : x ∈ l) :
    f x ≤ largest l f := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    change f x ≤ max (f a) (largest l f)
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

def scheduleFuel (depth length : Nat) (s : TokenSchedule) : Nat :=
  largest (List.range (depth+1)) fun level =>
    largest ([.alt,.concat,.repeat,.atom,.offset,.peek,.bump] : List Id) fun id =>
      largest (List.range (length+1)) fun pos => required (s level id pos)

theorem scheduleFuel_ge {level depth length pos : Nat} (s : TokenSchedule) (id : Id)
    (lev : level ≤ depth) (inside : pos ≤ length) :
    required (s level id pos) ≤ scheduleFuel depth length s := by
  unfold scheduleFuel
  apply Nat.le_trans _ (largest_ge _ (List.mem_range.mpr (Nat.lt_succ_of_le lev)))
  apply Nat.le_trans _ (largest_ge _ (x := id) (by cases id <;> simp))
  exact largest_ge (fun p => required (s level id p)) (List.mem_range.mpr (Nat.lt_succ_of_le inside))

structure Covers (fuel : Nat) (b : SccLocalBudget) : Prop where
  cursor : b.cursorBlocks ≤ fuel
  clip : b.atomClip ≤ fuel
  classBound : b.atomClass ≤ fuel
  atom : b.atomBlocks ≤ fuel
  number : b.braceNumber ≤ fuel
  brace : b.braceBlocks ≤ fuel
  rep : b.repeatBlocks ≤ fuel
  concat : b.concatBlocks ≤ fuel
  alt : b.altBlocks ≤ fuel

theorem schedule_covers {level depth length pos fuel : Nat} {s : TokenSchedule}
    (le : scheduleFuel depth length s ≤ fuel) (id : Id)
    (lev : level ≤ depth) (inside : pos ≤ length) : Covers fuel (s level id pos) := by
  have h := Nat.le_trans (scheduleFuel_ge s id lev inside) le
  unfold required at h
  constructor <;> omega

end RegexRel.OneReader.Relocate
