module

public import RegexRel.RustResidualFrontier

@[expose] public section
namespace RegexRel.MatchRelD2MirRegLeaves

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable nullableAll nullableAny)

structure StarControl where
  reuseNested : Bool
  deriving DecidableEq

def StarControl.run (control : StarControl) (wrap : Reg → Reg) (epsilon : Reg) (inner : Reg) : Reg :=
  match inner with
  | .null | .eps => epsilon
  | .star _ => if control.reuseNested then inner else wrap (.star inner)
  | _ => wrap (.star inner)

theorem star_exact (control : StarControl) (reuse : control.reuseNested = true)
    (wrap : Reg → Reg) (wrapExact : ∀ r, wrap r = r)
    (epsilon : Reg) (epsilonExact : epsilon = .eps) (inner : Reg) :
    control.run wrap epsilon inner = Reg.mkStar inner := by
  cases inner <;> simp [StarControl.run, Reg.mkStar, reuse, wrapExact, epsilonExact]

structure AtomControl where
  dropWhenEmpty : Bool
  deriving DecidableEq

def AtomControl.run (control : AtomControl) (wrap : Reg → Reg) (nullValue : Reg)
    (empty : List Interval → Bool) (ranges : List Interval) : Reg :=
  if empty ranges = control.dropWhenEmpty then nullValue else wrap (.atom ranges)

theorem atom_exact (control : AtomControl) (dropEmpty : control.dropWhenEmpty = true)
    (wrap : Reg → Reg) (wrapExact : ∀ r, wrap r = r)
    (nullValue : Reg) (nullExact : nullValue = .null) (empty : List Interval → Bool)
    (emptyExact : ∀ ranges, empty ranges = ranges.isEmpty) (ranges : List Interval) :
    control.run wrap nullValue empty ranges = Reg.mkAtom ranges := by
  simp [AtomControl.run, Reg.mkAtom, dropEmpty, wrapExact, nullExact, emptyExact]

structure NullableControl where
  epsilonStarValue : Bool
  concatAll : Bool
  altAll : Bool
  deriving DecidableEq

mutual
  def NullableControl.run (control : NullableControl) : Reg → Bool
    | .null | .atom _ => false
    | .eps | .star _ => control.epsilonStarValue
    | .concat parts => control.scan control.concatAll parts
    | .alt parts => control.scan control.altAll parts
  termination_by key => sizeOf key
  decreasing_by all_goals simp_wf

  def NullableControl.scan (control : NullableControl) (universal : Bool) : List Reg → Bool
    | [] => universal
    | head :: rest =>
      if universal then control.run head && control.scan universal rest
      else control.run head || control.scan universal rest
  termination_by keys => sizeOf keys
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

/-- The iterator-recursive interpreter respects the captured all and any
    branches and their short-circuiting empty-vector conventions. -/
theorem nullable_exact (control : NullableControl)
    (accept : control.epsilonStarValue = true)
    (concat : control.concatAll = true) (alt : control.altAll = false) (key : Reg) :
    control.run key = nullable key := by
  induction key using Reg.rec
      (motive_2 := fun parts => control.scan true parts = nullableAll parts ∧
        control.scan false parts = nullableAny parts) with
  | null | atom => simp [NullableControl.run, nullable]
  | eps | star => simp [NullableControl.run, nullable, accept]
  | concat parts ih => simpa only [NullableControl.run, nullable, concat] using ih.1
  | alt parts ih => simpa only [NullableControl.run, nullable, alt] using ih.2
  | nil => exact ⟨by simp [NullableControl.scan, nullableAll], by simp [NullableControl.scan, nullableAny]⟩
  | cons head rest ihHead ihRest =>
    exact ⟨by simp [NullableControl.scan, nullableAll, ihHead, ihRest.1],
      by simp [NullableControl.scan, nullableAny, ihHead, ihRest.2]⟩

end RegexRel.MatchRelD2MirRegLeaves
