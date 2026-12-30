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

private theorem add (i : Nat) (room : i + 1 < 2 ^ 64) :
    wordBinary "AddWithOverflow" 64 i 1 = some (.node "" [.nat (i+1), .bool false]) := by
  have fits : i < 2 ^ 64 := by omega
  have reduced := Nat.mod_eq_of_lt room
  simp [wordBinary, fits, reduced, Nat.not_le_of_lt room] at *
  all_goals omega

theorem advanceOne (s : Store) (x y acc result : List Interval) (i j : Nat)
    (a b : Interval) (f : Fixed x y s) (o : s 3 = vector acc) (l : s 4 = .nat i) (r : s 5 = .nat j)
    (u : s 14 = interval a) (v : s 18 = interval b)
    (left : i + 1 < 2^64) (right : j + 1 < 2^64)
    (nextL : a.hi < b.hi → ∀ t, Fixed x y t → t 3 = vector acc →
        t 4 = .nat (i+1) → t 5 = .nat j → Goal 2 t result)
    (nextR : ¬ a.hi < b.hi → ∀ t, Fixed x y t → t 3 = vector acc →
        t 4 = .nat i → t 5 = .nat (j+1) → Goal 2 t result) :
    Goal 13 s result := by
  by_cases h : a.hi < b.hi
  · go [u,v,h]
    go [l,add i left]
    go []
    apply nextL h
    · constructor <;> simp [f.l,f.r,f.xval,f.yval]
    · simp [o]
    · simp
    · simp [r]
  · go [u,v,h]
    go [r,add j right]
    go []
    apply nextR h
    · constructor <;> simp [f.l,f.r,f.xval,f.yval]
    · simp [o]
    · simp [l]
    · simp
end RegexRel.OneReader.Intersection
