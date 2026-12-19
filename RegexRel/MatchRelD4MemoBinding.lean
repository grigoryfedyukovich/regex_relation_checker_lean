module

public import RegexRel.MatchRelD3MemoWalk
public import RegexRel.MatchArena

@[expose] public section

namespace RegexRel.MatchRelD4MemoBinding

open RustResidualAlgebra (Reg)
open RustResidualMatch (brzozowski antimirov seed)
open RustAntimirovSearch (NormalForm nextForm sourceForm)
open RustNfaArena (Resources Nfa)
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)
open MatchOrient
open MatchRelD2MemoWalk (brzozowskiMemo brzozowski_memo_run_exact walkWith)
open MatchRelD3MemoWalk (antimirovMemo antimirov_memo_run_exact)

/-- NormalForm by itself only constrains member normality. The worker
also installs a canonical sorted, duplicate-free key at every move. -/
theorem antimirov_prefixes_canonical (start : NormalForm) (sorted : RustLinearForm.Canonical start.val)
    (word : List Scalar) :
    ∀ r ∈ RustResidualMatch.prefixes antimirov start word, RustLinearForm.Canonical r.val := by
  induction word generalizing start with
  | nil =>
      intro r h
      exact (List.mem_singleton.mp h).symm ▸ sorted
  | cons c cs ih =>
      intro r h
      rcases List.mem_cons.mp h with rfl | rest
      · exact sorted
      · have step := (MatchRelD3.entry_vector_exact c start)
        have canonical := step.1 ▸ step.2.2
        exact ih (nextForm c start) canonical r rest

theorem antimirov_installed_canonical (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (expr : Expr) (lim : Limits) (word : List Scalar) :
    let cached := walkWith (antimirovMemo hash) lim word (seed (sourceForm expr)) []
    ∀ r ∈ cached.1.after.states, RustLinearForm.Canonical r.val := by
  dsimp only
  rw [(antimirov_memo_run_exact hash expr lim word).1]
  intro r installed
  let start := sourceForm expr
  have result := RustResidualMatch.walk_contract antimirov lim (seed start) start word
    (RustResidualMatch.start_good antimirov start) rfl
  obtain ⟨used, _, selected, _⟩ := result.visits
  have allocated : r ∈ (RustResidualMatch.run antimirov lim start word).after.states.toFinset :=
    List.mem_toFinset.mpr installed
  rw [show (RustResidualMatch.run antimirov lim start word).after.states.toFinset =
      (seed start).states.toFinset ∪ (RustResidualMatch.prefixes antimirov start (word.take used)).toFinset
      from selected] at allocated
  have canonical : RustLinearForm.Canonical start.val := RustLinearForm.canonical_form _
  rcases Finset.mem_union.mp allocated with initial | later
  · have same : r = start := by simpa [seed] using initial
    exact same.symm ▸ canonical
  · exact antimirov_prefixes_canonical start canonical _ r (List.mem_toFinset.mp later)

/-- Actual modeled public invocation binds the oriented Brzozowski result
computed with the threaded private cache. -/
theorem invoke_brzozowski_memo (rs : Resources) (g : Nfa) (expr : Expr) (mode : Mode)
    (lim : Limits) (subject : String) (ms : Nat) (hash : MatchRelD2Steps.MemoKey → UInt64) :
    let cached := walkWith (brzozowskiMemo hash) lim (sourceWord (send mode subject))
      (seed (Reg.fromExpr (orient mode expr))) []
    MatchArena.invoke rs g expr .derivative mode lim subject ms =
      some (receive mode (residualRaw (send mode subject) ms cached.1)) ∧
      (brzozowskiMemo hash).Valid cached.2 := by
  dsimp only
  obtain ⟨same, valid, _⟩ := brzozowski_memo_run_exact hash (orient mode expr) lim
    (sourceWord (send mode subject))
  rw [same]
  exact ⟨rfl, valid⟩

/-- Actual modeled public invocation binds the oriented Antimirov result
computed with both the private plan memo and the entry-marking DAG walk. -/
theorem invoke_antimirov_memo (rs : Resources) (g : Nfa) (expr : Expr) (mode : Mode)
    (lim : Limits) (subject : String) (ms : Nat) (hash : MatchRelD3MemoWalk.TermKey → UInt64) :
    let cached := walkWith (antimirovMemo hash) lim (sourceWord (send mode subject))
      (seed (sourceForm (orient mode expr))) []
    MatchArena.invoke rs g expr .antimirov mode lim subject ms =
      some (receive mode (residualRaw (send mode subject) ms cached.1)) ∧
      (antimirovMemo hash).Valid cached.2 ∧
      ∀ form ∈ cached.1.after.states, RustLinearForm.Canonical form.val := by
  dsimp only
  obtain ⟨same, valid⟩ := antimirov_memo_run_exact hash (orient mode expr) lim
    (sourceWord (send mode subject))
  exact ⟨by rw [same]; rfl, valid, antimirov_installed_canonical hash (orient mode expr) lim _⟩

end RegexRel.MatchRelD4MemoBinding
