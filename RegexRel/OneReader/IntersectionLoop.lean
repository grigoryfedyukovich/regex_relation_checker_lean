import RegexRel.OneReader.IntersectionSteps

namespace RegexRel.OneReader.Intersection
open RustCharsetIntersection
set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

@[local simp] private theorem setSame (s : Store) (k : Nat) (v : Val) : s.set k v k = v := by simp [Store.set]
@[local simp] private theorem setOther (s : Store) {k j : Nat} (v : Val) (ne : j ≠ k) :
    s.set k v j = s j := by simp [Store.set, ne]

structure Fixed (x y : List Interval) (s : Store) : Prop where
  l : s 1 = .ref 80 []
  r : s 2 = .ref 81 []
  xval : s 80 = charset x
  yval : s 81 = charset y

abbrev Goal (pc : Nat) (s : Store) (out : List Interval) :=
  Returns (world newCode) mainCode pc s fun t => t 0 = charset out

local macro "go" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine Returns.back rfl (by simp) (by
     simp [advance, assignAll, Rhs.eval, Arg.eval, load, store, locate, walk, sub, put, End.next,
       truth, binaryValue, binary, world, charset, vector, interval, $h,*]
     <;> first | exact ⟨rfl,rfl⟩ | rfl) ?_))

private theorem finish (s : Store) (out : List Interval) (v : s 3 = vector out) : Goal 18 s out := by
  refine Returns.done rfl rfl (by simp [assignAll,Rhs.eval,Arg.eval,load,store,locate,sub,put,v]; rfl) ?_
  simp [charset]

theorem start (s : Store) (x y result : List Interval)
    (loop : ∀ t, Fixed x y t → t 3 = vector [] → t 4 = .nat 0 → t 5 = .nat 0 → Goal 2 t result) :
    Goal 0 (frame s x y) result := by
  go []
  go []
  apply loop
  · constructor <;> simp [frame]
  · rfl
  · simp
  · simp

theorem inspect (s : Store) (x y acc result : List Interval) (i j : Nat)
    (f : Fixed x y s) (o : s 3 = vector acc) (l : s 4 = .nat i) (r : s 5 = .nat j)
    (doneL : x.length ≤ i → result = acc) (doneR : y.length ≤ j → result = acc)
    (more : i < x.length → j < y.length →
      ∀ t, Fixed x y t → t 3 = vector acc → t 4 = .nat i → t 5 = .nat j → Goal 6 t result) :
    Goal 2 s result := by
  go [l,f.l,f.xval]
  by_cases hi : i < x.length
  · go [hi]
    go [r,f.r,f.yval]
    by_cases hj : j < y.length
    · go [hj]
      apply more hi hj
      · constructor <;> simp [f.l,f.r,f.xval,f.yval]
      · simp [o]
      · simp [l]
      · simp [r]
    · go [hj]
      rw [doneR (Nat.le_of_not_lt hj)]
      apply finish
      simp [o]
  · go [hi]
    rw [doneL (Nat.le_of_not_lt hi)]
    apply finish
    simp [o]

end RegexRel.OneReader.Intersection
