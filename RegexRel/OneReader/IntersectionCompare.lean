import RegexRel.OneReader.IntersectionLoop

namespace RegexRel.OneReader.Intersection
open RustCharsetIntersection
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set, ne]
local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
     simp [advance, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put, End.next,
       truth, binaryValue, binary, world, charset, vector, interval, $h,*]
     <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

theorem fetch (s : Store) (x y acc result : List Interval) (i j : Nat)
    (a b : Interval) (f : Fixed x y s) (o : s 3 = vector acc) (l : s 4 = .nat i) (r : s 5 = .nat j)
    (hi : i < x.length) (hj : j < y.length)
    (xa : x[i]? = some a) (yb : y[j]? = some b)
    (more : ∀ t, Fixed x y t → t 3 = vector acc → t 4 = .nat i → t 5 = .nat j →
      t 14 = interval a → t 18 = interval b →
      t 22 = .nat (max a.lo b.lo) → t 25 = .nat (min a.hi b.hi) → Goal 10 t result) :
    Goal 6 s result := by
  go [f.l,f.xval,l,hi]
  go [f.r,f.yval,r,hj,f.xval,xa]
  go [f.yval,yb]
  go []
  apply more
  · constructor <;> simp [f.l,f.r,f.xval,f.yval]
  · simp [o]
  · simp [l]
  · simp [r]
  · simp [interval]
  · simp [interval]
  · simp
  · simp

def emitted (a b : Interval) : List Interval :=
  if max a.lo b.lo ≤ min a.hi b.hi then [common a b] else []

theorem push (s : Store) (x y acc result : List Interval) (i j : Nat)
    (a b : Interval) (f : Fixed x y s) (o : s 3 = vector acc) (l : s 4 = .nat i) (r : s 5 = .nat j)
    (u : s 14 = interval a) (v : s 18 = interval b)
    (lo : s 22 = .nat (max a.lo b.lo)) (hi : s 25 = .nat (min a.hi b.hi))
    (more : ∀ t, Fixed x y t → t 3 = vector (acc ++ emitted a b) →
      t 4 = .nat i → t 5 = .nat j → t 14 = interval a → t 18 = interval b → Goal 13 t result) :
    Goal 10 s result := by
  by_cases h : max a.lo b.lo ≤ min a.hi b.hi
  · go [lo,hi,h]
    go [lo,hi,construct_exact,h]
    go [o]
    apply more
    · constructor <;> simp [f.l,f.r,f.xval,f.yval]
    · simp [emitted,h,common,vector,interval]
    · simp [l]
    · simp [r]
    · simp [u]
    · simp [v]
  · go [lo,hi,h]
    apply more
    · constructor <;> simp [f.l,f.r,f.xval,f.yval]
    · simp [o,emitted,h]
    · simp [l]
    · simp [r]
    · simp [u]
    · simp [v]
end RegexRel.OneReader.Intersection
