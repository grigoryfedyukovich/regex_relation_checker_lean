module

public import RegexRel.RegPrefix

@[expose] public section
namespace RegexRel.RegLookup

open RegFile RegPrefix
open RustNfaMatch (Key)
open MirLocals (Context)

/-- Locals 41 and 42 borrow the table and candidate, respectively.
The first reference is moved into contains. The second is copied. -/
def compared (s : Store) (seen : Finset Key) (k : Key) :=
  let u := write (write s 41 (.ptr false 8)) 42 (.ptr false 37)
  write (clear u 41) 40 (.bit (decide (k ∈ seen)))

def tested (s : Store) (seen : Finset Key) (k : Key) := clear (compared s seen k) 40

def measured (s : Store) (seen : Finset Key) :=
  write (clear (write s 45 (.ptr false 8)) 45) 44 (.word seen.card)

def guarded (s : Store) (cap : Nat) (seen : Finset Key) :=
  let u := write s 46 (.word cap)
  clear (write (clear (clear u 44) 46) 43 (.bit (decide (cap ≤ seen.card)))) 43

variable (c : Context) (cur : Key) (seen : Finset Key) (i : Nat) (a : Scalar) (k : Key)

def input := moved (seed c cur seen i a) i k
def after := tested (input c cur seen i a k) seen k
def sized := measured (after c cur seen i a k) seen
def checked := guarded (sized c cur seen i a k) c.cap seen

theorem contains :
    let u := input c cur seen i a k
    let v := compared u seen k
    tickAt 23 u = some (24,v) ∧ v 41 = none ∧ v 42 = some (.ptr false 37) ∧
    v 37 = some (.key k) ∧ v 8 = some (.keys seen) ∧ v 40 = some (.bit (decide (k ∈ seen))) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem choose :
    tickAt 24 (compared (input c cur seen i a k) seen k) =
      some (if k ∈ seen then 33 else 25,after c cur seen i a k) := by
  change some (if decide (k ∈ seen) then 33 else 25,after c cur seen i a k) = _
  simp only [decide_eq_true_eq]

theorem length :
    tickAt 25 (after c cur seen i a k) = some (26,sized c cur seen i a k) ∧
    sized c cur seen i a k 44 = some (.word seen.card) ∧
    sized c cur seen i a k 45 = none := ⟨rfl,rfl,rfl⟩

theorem compare_cap :
    tickAt 26 (sized c cur seen i a k) =
      some (if c.cap ≤ seen.card then 27 else 31,checked c cur seen i a k) := by
  change some (if decide (c.cap ≤ seen.card) then 27 else 31,checked c cur seen i a k) = _
  simp only [decide_eq_true_eq]

theorem hash_test (t : SliceBackend.Table) :
    decide (k ∈ SliceBackend.view t) = t.contains k ∧
    decide (c.cap ≤ (SliceBackend.view t).card) = decide (c.cap ≤ t.size) := by
  rw [SliceBackend.card_view]
  exact ⟨Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, SliceBackend.mem_view, Std.HashSet.contains_iff_mem]),rfl⟩

end RegexRel.RegLookup
