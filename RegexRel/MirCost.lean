module

public import RegexRel.MirLoop

@[expose] public section
namespace RegexRel.MirCost

open MirTrace MirLocals MirEntry MirDeadline MirStep MirLimit MirLoop
open RustNfaMatch (Stop Report)
open SliceBackend (card_view snapshot)

def lastCost : Stop → Nat
  | .decided true => 13
  | .decided false => 11
  | .timeout => 11
  | .stateLimit _ => 18

def refused : Stop → Nat
  | .stateLimit _ => 1
  | _ => 0

/-- Block visits at the iterator, deadline, step, size and insertion sites.
The final term counts all executed blocks up to arrival at the return. -/
def Work (i n : Nat) (r : Report) (xs : List Nat) : Prop :=
  xs.count 9 + i = r.position.cursor + 1 ∧
  xs.count 12 + i = r.polls ∧
  xs.count 22 + i = r.transitions ∧
  xs.count 25 + n = r.position.seen.card + refused r.stop ∧
  xs.count 32 + n = r.position.seen.card ∧
  xs.length + 12*i + 4*n =
    12*r.position.cursor + 4*r.position.seen.card + lastCost r.stop

theorem costs {i n r xs} (shape : Shape i n r xs) : Work i n r xs := by
  induction shape with
  | done i cur t b =>
    unfold Work RustNfaMatch.finish snapshot
    rw [card_view]
    cases b <;> simp [normal,lastCost,refused] <;> omega
  | late i cur t =>
    unfold Work RustNfaMatch.expired snapshot
    rw [card_view]
    simp [timeoutTrace,poll,lastCost,refused]
    omega
  | limit i cur t k =>
    unfold Work RustNfaMatch.atLimit snapshot
    rw [card_view]
    simp [limitTrace,capacity,lookup,poll,lastCost,refused]
    omega
  | next known tail ih =>
    unfold Work at ih ⊢
    cases known <;>
      simp [advanceTrace,repeatTrace,freshTrace,capacity,lookup,poll] at ih ⊢ <;> omega

def Exact (r : Report) (xs : List Nat) : Prop :=
  xs.count 9 = r.position.cursor + 1 ∧
  xs.count 12 = r.polls ∧
  xs.count 22 = r.transitions ∧
  xs.count 25 + 1 = r.position.seen.card + refused r.stop ∧
  xs.count 32 + 1 = r.position.seen.card ∧
  xs.length = 5 + 12*r.position.cursor + 4*r.position.seen.card + lastCost r.stop ∧
  (∀ pc ∈ xs, pc < 50 ∧ pc ≠ 11)

theorem exact_trace {c : Context} {xs r}
    (path : Ends (machine c) boot (initTrace ++ xs) (halt (expected c r)))
    (shape : Shape 0 1 r xs) : Exact r (initTrace ++ xs) := by
  have work := costs shape
  have valid : boot.1 < 50 ∧ boot.1 ≠ 11 := by decide
  have safe := (in_bounds (m := machine c) rfl valid path.1).1
  unfold Work at work
  unfold Exact
  refine ⟨?_,?_,?_,?_,?_,?_,safe⟩ <;> simp [initTrace] <;> omega

theorem universal {c : Context} {xs r}
    (path : Ends (machine c) boot (initTrace ++ xs) (halt (expected c r)))
    (shape : Shape 0 1 r xs) {ys z}
    (other : Ends (machine c) boot ys z) :
    ys = initTrace ++ xs ∧ z = halt (expected c r) ∧ Exact r ys := by
  obtain ⟨e,h⟩ := MirTrace.unique other path
  subst ys
  exact ⟨rfl,h,exact_trace path shape⟩

end RegexRel.MirCost
