import RegexRel.OneReader.IntersectionCompare
import RegexRel.OneReader.IntersectionAdvance

namespace RegexRel.OneReader.Intersection
open RustCharsetIntersection
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

private theorem view {xs : List Interval} {i : Nat} {a : Interval} {as : List Interval}
    (h : xs.drop i = a :: as) : xs[i]? = some a ∧ xs.drop (i+1) = as := by
  have head := congrArg List.head? h
  have tail := congrArg List.tail h
  constructor
  · simpa using head
  · simpa [List.tail_drop] using tail

private theorem loop (x y : List Interval) (xl : x.length < 2^64) (yl : y.length < 2^64)
    (left right : List Interval) (i j : Nat) (xs : x.drop i = left) (ys : y.drop j = right)
    (acc : List Interval) (s : Store) (f : Fixed x y s)
    (o : s 3 = vector acc) (l : s 4 = .nat i) (r : s 5 = .nat j) :
    Goal 2 s (acc ++ intersect left right) := by
  apply inspect s x y acc _ i j f o l r
  · intro hd
    rw [← xs,List.drop_eq_nil_of_le hd,intersect,List.append_nil]
  · intro hd
    rw [← ys,List.drop_eq_nil_of_le hd]
    cases left <;> simp [intersect]
  intro hi hj t ft ot lt rt
  cases left with
  | nil => have h := congrArg List.length xs; simp at h; omega
  | cons a as =>
    cases right with
    | nil => have h := congrArg List.length ys; simp at h; omega
    | cons b bs =>
      obtain ⟨xa,xa'⟩ := view xs
      obtain ⟨yb,yb'⟩ := view ys
      apply fetch t x y acc _ i j a b ft ot lt rt hi hj xa yb
      intro v fv ov lv rv u w low high
      apply push v x y acc _ i j a b fv ov lv rv u w low high
      intro z fz oz lz rz az bz
      apply advanceOne z x y (acc ++ emitted a b) _ i j a b fz oz lz rz az bz (by omega) (by omega)
      · intro h t' ft' ot' lt' rt'
        have ih := loop x y xl yl as (b::bs) (i+1) j xa' ys (acc ++ emitted a b) t' ft' ot' lt' rt'
        rw [intersect,ite_eq_left h]
        by_cases e : max a.lo b.lo ≤ min a.hi b.hi <;>
          simpa [emitted,emit,common,e] using ih
      · intro h t' ft' ot' lt' rt'
        have ih := loop x y xl yl (a::as) bs i (j+1) xs yb' (acc ++ emitted a b) t' ft' ot' lt' rt'
        rw [intersect,ite_eq_right h]
        by_cases e : max a.lo b.lo ≤ min a.hi b.hi <;>
          simpa [emitted,emit,common,e] using ih
termination_by (x.length - i) + (y.length - j)
decreasing_by all_goals omega

theorem exact (img : Array String) (ok : check img = true) (s : Store) (x y : List Interval)
    (xl : x.length < 2^64) (yl : y.length < 2^64) :
    ∃ n, ∀ k, runChecked img s x y (n+k) = some (charset (intersect x y)) := by
  have h : Goal 0 (frame s x y) (intersect x y) := by
    apply start
    intro t ft ot lt rt
    exact loop x y xl yl x y 0 0 rfl rfl [] t ft ot lt rt
  obtain ⟨n,t,post,exec⟩ := h
  have tests := ok
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at tests
  refine ⟨n, fun k => ?_⟩
  unfold runChecked
  rw [ok,tests.2.1,tests.2.2]
  change (run (world newCode) mainCode (n+k) 0 (frame s x y)).bind (fun t => some (t 0)) = _
  rw [exec k]
  exact congrArg some post

theorem membership (img : Array String) (ok : check img = true) (s : Store) (x y : List Interval)
    (xl : x.length < 2^64) (yl : y.length < 2^64)
    (xb : RustCharsetNormalize.Bounded 0x10ffff x) (yb : RustCharsetNormalize.Bounded 0x10ffff y)
    (xn : RustIntervals.Normalized x) (yn : RustIntervals.Normalized y) :
    ∃ out n, (∀ k, runChecked img s x y (n+k) = some (charset out)) ∧
      RustIntervals.Normalized out ∧ ∀ letter, RustIntervals.test out letter = true ↔
        RustIntervals.test x letter = true ∧ RustIntervals.test y letter = true := by
  obtain ⟨n,h⟩ := exact img ok s x y xl yl
  obtain ⟨_,hn,_,hm⟩ := intersect_contract _ _ _ xb yb xn yn
  exact ⟨_,n,h,hn,hm⟩

theorem constructor_linked (img : Array String) (ok : check img = true) (s : Store) (lo hi : Nat) :
    (compile newCapture.text).bind (fun g => construct g s lo hi) =
      if lo ≤ hi then some (interval ⟨lo,hi⟩) else none := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  change (compile newText).bind _ = _
  rw [ok.2.1]
  exact construct_exact s lo hi

end RegexRel.OneReader.Intersection
