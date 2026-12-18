module

public import RegexRel.MirDeadline

@[expose] public section
namespace RegexRel.MirStep

open MirTrace MirLocals MirEntry MirDeadline
open RustNfaMatch (Key)
open SliceBackend (Table intern)

def lookup := poll ++ [20,21,22,23,24]
def capacity := lookup ++ [25,26]
def repeatTrace := lookup ++ [33,34]
def freshTrace := capacity ++ [31,32,33,34]

def charged (r : Regs) : Regs :=
  {r with sum := r.generated+1,generated := r.generated+1}

def pending (r : Regs) (k : Key) : Regs :=
  {charged r with nextKey := k,flag := r.seen.contains k}

def sized (r : Regs) (k : Key) := {pending r k with count := r.seen.size}

theorem charge {c : Context} {r : Regs} (room : r.generated < maxWord) :
    run (machine c) [20,21] (20,r) = some (22,charged r) := by
  have h : run (machine c) [20] (20,r) = some (21,{r with sum := r.generated+1}) :=
    call (op := .checked) rfl (by simp only [act,add,ite_eq_left room])
  exact join h (ys := [21]) rfl

variable {c : Context} {i : Nat} {a : Scalar} {cur k : Key} {t : Table}

theorem compute (early : ms c i < c.deadline) (fits : i < maxWord)
    (moved : SliceReplay.original.move c.g c.slots cur a = some k)
    (w : List Scalar) (t : Table) (scratch : Key) :
    run (machine c) lookup (head (a :: w) cur t i scratch) =
      some (if t.contains k then 33 else 25,pending (polled c a w cur t i scratch) k) := by
  let r := polled c a w cur t i scratch
  have h : run (machine c) [20,21] (20,r) = some (22,charged r) := charge fits
  have move : run (machine c) [22] (22,charged r) = some (23,{charged r with nextKey := k}) := by
    apply call (op := .moveKey) rfl
    simp only [act,charged,r,polled,frame,Option.bind_eq_bind,Option.bind_some,moved,Option.pure_def]
  have more : run (machine c) [23,24] (23,{charged r with nextKey := k}) =
      some (if t.contains k then 33 else 25,pending r k) := rfl
  have endStep := join h (join move more)
  exact join (live early a w cur t scratch) endStep

theorem inspect (early : ms c i < c.deadline) (fits : i < maxWord)
    (moved : SliceReplay.original.move c.g c.slots cur a = some k)
    (newKey : t.contains k = false) (w : List Scalar) (scratch : Key) :
    run (machine c) capacity (head (a :: w) cur t i scratch) =
      some (if c.cap ≤ t.size then 27 else 31,sized (polled c a w cur t i scratch) k) := by
  have h := compute early fits moved w t scratch
  rw [ite_eq_right (by simp [newKey] : ¬ t.contains k = true)] at h
  let r := polled c a w cur t i scratch
  have getSize : run (machine c) [25] (25,pending r k) = some (26,sized r k) := rfl
  have check : run (machine c) [26] (26,sized r k) =
      some (if c.cap ≤ t.size then 27 else 31,sized r k) := by
    apply branch (pred := .full) (a := 31) (b := 27) rfl
    simp only [test,sized,r,polled,frame,decide_eq_true_eq]
  exact join h (join getSize check)

theorem repeated (early : ms c i < c.deadline) (fits : i < maxWord)
    (moved : SliceReplay.original.move c.g c.slots cur a = some k)
    (known : t.contains k = true) (w : List Scalar) (scratch : Key) :
    run (machine c) repeatTrace (head (a :: w) cur t i scratch) =
      some (head w k (intern t k) (i+1) []) := by
  have h := compute early fits moved w t scratch
  rw [ite_eq_left known] at h
  have same : intern t k = t := ite_eq_left known
  rw [same]
  exact join h (ys := [33,34]) rfl

theorem fresh (early : ms c i < c.deadline) (fits : i < maxWord)
    (moved : SliceReplay.original.move c.g c.slots cur a = some k)
    (newKey : t.contains k = false) (space : t.size < c.cap)
    (w : List Scalar) (scratch : Key) :
    run (machine c) freshTrace (head (a :: w) cur t i scratch) =
      some (head w k (intern t k) (i+1) []) := by
  have h := inspect early fits moved newKey w scratch
  rw [ite_eq_right (Nat.not_le.mpr space)] at h
  exact join h (ys := [31,32,33,34]) rfl

end RegexRel.MirStep
