module

public import RegexRel.RustLinearForm

@[expose] public section
namespace RegexRel.MatchRelD3MirOrder

open RustResidualAlgebra (Reg)

structure Image where
  nullRank : Nat
  epsRank : Nat
  atomRank : Nat
  concatRank : Nat
  altRank : Nat
  starRank : Nat

def Image.rank (image : Image) : Reg → Nat
  | .null => image.nullRank
  | .eps => image.epsRank
  | .atom _ => image.atomRank
  | .concat _ => image.concatRank
  | .alt _ => image.altRank
  | .star _ => image.starRank

def onEqual (ordered : Ordering) (next : Unit → Ordering) : Ordering :=
  match ordered with
  | .eq => next ()
  | other => other

def endpointCompare (a b : Interval) : Ordering :=
  onEqual (compare a.lo b.lo) fun _ => compare a.hi b.hi

def zippedIntervals : List Interval → List Interval → Ordering
  | a :: as, b :: bs => onEqual (endpointCompare a b) fun _ => zippedIntervals as bs
  | _, _ => .eq

mutual
  /-- Execute the constructor rank test before comparing any payload. -/
  def execute (image : Image) (a b : Reg) : Ordering :=
    onEqual (compare (image.rank a) (image.rank b)) fun _ =>
      match a,b with
      | .atom as, .atom bs =>
        onEqual (compare as.length bs.length) fun _ => zippedIntervals as bs
      | .concat as, .concat bs | .alt as, .alt bs =>
        onEqual (compare as.length bs.length) fun _ => zippedKeys image as bs
      | .star a, .star b => execute image a b
      | _, _ => .eq
  termination_by sizeOf a

  /-- Each child comparison uses the decoded comparator on the pairs
  yielded by the two iterators. Exhausting either iterator exits the loop. -/
  def zippedKeys (image : Image) (as bs : List Reg) : Ordering :=
    match as,bs with
    | a :: as, b :: bs => onEqual (execute image a b) fun _ => zippedKeys image as bs
    | _, _ => .eq
  termination_by sizeOf as
end

theorem different_ranks (image : Image) (a b : Reg)
    (different : image.rank a ≠ image.rank b) :
    execute image a b = compare (image.rank a) (image.rank b) := by
  rw [execute.eq_def]
  cases order : compare (image.rank a) (image.rank b) with
  | lt | gt => rfl
  | eq => exact False.elim (different (Nat.compare_eq_eq.mp order))

/-- The installed comparator is consumed by the sort. The input is the
actual survivor order supplied by the HashSet iterator. -/
def sortSurvivors (image : Image) (seen : List Reg) : List Reg :=
  seen.mergeSort (fun a b => execute image a b != .gt)

theorem sort_membership (image : Image) (seen : List Reg) (key : Reg) :
    key ∈ sortSurvivors image seen ↔ key ∈ seen :=
  (List.mergeSort_perm _ _).mem_iff

end RegexRel.MatchRelD3MirOrder
