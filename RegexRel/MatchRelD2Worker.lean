module

public import RegexRel.MatchRelD1Reachable

@[expose] public section

namespace RegexRel.MatchRelD2Worker

open RustResidualAlgebra RustResidualFrontier
open RustResidualMatch
open MatchRelD1Store (StoreRep)

theorem fold_brzozowski (start : Reg) (word : List Scalar) :
    word.foldl brzozowski.step start = deriveWord start word := by
  induction word generalizing start with
  | nil => rfl
  | cons c cs ih => exact ih (derive c start)

theorem prefixes_normal (start : Reg) (normal : start.Normal) (word : List Scalar) :
    ∀ r ∈ prefixes brzozowski start word, r.Normal := by
  induction word generalizing start with
  | nil =>
      intro r h
      exact (List.mem_singleton.mp h).symm ▸ normal
  | cons c cs ih =>
      intro r h
      rcases List.mem_cons.mp h with rfl | rest
      · exact normal
      · exact ih (derive c start) (derive_normal _ _ normal) r rest

structure PrefixResult (source : RustAstAdapter.Expr) (word : List Scalar)
    (out : Report Reg) (used : Nat) : Prop where
  within : used ≤ word.length
  current : StoreRep brzozowski (findState out.after.states) out.after
    (deriveWord (Reg.fromExpr source) (word.take used))
  visited : out.after.states.toFinset =
    (prefixes brzozowski (Reg.fromExpr source) (word.take used)).toFinset
  visited_count : out.after.states.length =
    (prefixes brzozowski (Reg.fromExpr source) (word.take used)).toFinset.card
  attempts : out.after.generated = used + out.stop.TriedExtra
  normalized : ∀ r ∈ out.after.states, r.Normal

/-- The model returns the exact normalized prefix key and both counters at
all branches. Every decision refers to the source AST's language. -/
theorem brzozowski_worker_sim (source : RustAstAdapter.Expr) (limits : RustDerivativeSearch.Limits)
    (word : List Scalar) :
    let out := run brzozowski limits (Reg.fromExpr source) word
    out.stop ≠ .invalidStorage ∧
      (∃ used, PrefixResult source word out used) ∧
      (∀ answer, out.stop = .decided answer → (answer = true ↔ word ∈ source.denote)) := by
  let start := Reg.fromExpr source
  let out := run brzozowski limits start word
  obtain ⟨valid, used, within, current, attempts⟩ :=
    MatchRelD1Reachable.residual_store_invariant brzozowski limits start word
  have result := walk_contract brzozowski limits (seed start) start word (start_good _ _) rfl
  obtain ⟨applied, _, seen, count⟩ := result.visits
  have count' : out.after.generated = applied + out.stop.TriedExtra := by
    change out.after.generated = (seed start).generated + applied + out.stop.TriedExtra at count
    simpa only [show (seed start).generated = 0 from rfl, Nat.zero_add] using count
  have same : applied = used := Nat.add_right_cancel (count'.symm.trans attempts)
  subst applied
  have root := List.mem_toFinset.mpr (prefixes_seed brzozowski start (word.take used))
  have visited : out.after.states.toFinset = (prefixes brzozowski start (word.take used)).toFinset := by
    change out.after.states.toFinset = (seed start).states.toFinset ∪
      (prefixes brzozowski start (word.take used)).toFinset at seen
    have seedKeys : (seed start).states.toFinset = {start} := by simp [seed]
    simpa [seedKeys, root] using seen
  refine ⟨valid, ⟨used, within, ?_, visited, ?_, attempts, ?_⟩, source_brzozowski source limits word⟩
  · simpa only [fold_brzozowski] using current
  · rw [← visited, List.toFinset_card_of_nodup current.good.1]
  · intro key mem
    have present := List.mem_toFinset.mpr mem
    rw [visited] at present
    exact prefixes_normal start (Reg.fromExpr_normal source) (word.take used) key
      (List.mem_toFinset.mp present)

end RegexRel.MatchRelD2Worker
