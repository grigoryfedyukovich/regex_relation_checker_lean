module

public import RegexRel.MatchRelD3Memo
public import RegexRel.MatchRelD1Reachable
public import RegexRel.MatchSource

@[expose] public section
namespace RegexRel.MatchRelD3

open RustResidualAlgebra RustPartialDag RustAntimirovSearch
open RustResidualMatch MatchSource

/-- Use entry-marking for the lazily constructed partial-derivative DAG and
then sort the collected terms into the exact linear-form key. -/
def entryVector (c : Scalar) (form : NormalForm) : RustLinearForm.LinearForm :=
  let built := compile (formPlan c form) emptyCursor
  RustPartialDag.render (walkAtEntry built.after.graph built.root .eps ⟨∅, ∅⟩).collected

theorem entry_vector_exact (c : Scalar) (form : NormalForm) :
    entryVector c form = (nextForm c form).val ∧
      entryVector c form = RustLinearForm.step c form.val ∧
      RustLinearForm.Canonical (entryVector c form) := by
  have lazyEq : entryVector c form = lazyVector c form := by
    simp only [entryVector, entry_memo_exact]
    rfl
  rw [lazyEq]
  exact ⟨rfl, lazyVector_eq c form, by
    rw [lazyVector_eq]
    exact RustLinearForm.canonical_form _⟩

theorem current_word_form (start : NormalForm) (letters : List Scalar) :
    (letters.foldl antimirov.step start).val = RustLinearForm.wordStep start.val letters := by
  induction letters generalizing start with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, RustLinearForm.wordStep, ih]
    change RustLinearForm.wordStep (lazyVector c start) cs = _
    rw [lazyVector_eq]

/-- The qualified selector's output retains the exact installed linear-form
keys, count of admitted moves, failed-attempt charge, and separately sampled
terminal time, whichever stop the residual worker reaches. -/
theorem antimirov_worker_sim {text : List String} (selected : decodePartial text = some .antimirov)
    (expr : RustAstAdapter.Expr) (cap d : Nat) (samples : Samples) (word : List Scalar) :
    let start := sourceForm expr
    let (report, terminal) := timedResidual antimirov start cap d samples word
    partialFromSource text expr cap d samples word = some (report, terminal) ∧
    report.stop ≠ .invalidStorage ∧
    (∀ b, report.stop = .decided b → (b = true ↔ word ∈ expr.denote)) ∧
    (witness word report = some word ↔ report.stop = .decided true) ∧
    (∃ used ≤ word.length,
      (keyAt report.after report.after.current).map Subtype.val =
        some (RustLinearForm.wordStep start.val (word.take used)) ∧
      report.after.states.length = (prefixes antimirov start (word.take used)).toFinset.card ∧
      report.after.generated = used + report.stop.TriedExtra) ∧
    terminal = clock samples (residualPolls report) := by
  let start := sourceForm expr
  let lim := limits cap d samples
  let report := run antimirov lim start word
  have counts := interner_match_correct antimirov lim start word
  obtain ⟨valid, used, within, stored, steps⟩ :=
    MatchRelD1Reachable.residual_store_invariant antimirov lim start word
  obtain ⟨used', _, keys, steps'⟩ := counts.2.2.1
  have same : used' = used := Nat.add_right_cancel (steps'.symm.trans steps)
  subst used'
  refine ⟨by simp [partialFromSource, selected, timedResidual], valid,
    fun b h => source_antimirov expr lim word b h, counts.2.1, ?_, rfl⟩
  refine ⟨used, within, ?_, keys, steps⟩
  change (keyAt report.after report.after.current).map Subtype.val =
    some (RustLinearForm.wordStep start.val (word.take used))
  rw [stored.current, Option.map_some, current_word_form]

end RegexRel.MatchRelD3
