module
public import RegexRel.SourceMatch.BrzoComplete

/-!
# Stability under changes to later timestamps

The model charges a scalar exactly once unless its poll times out. Thus a
nonempty remaining input always observes the current index. Matching all
such observations preserves the full report. Matching the terminal reading
in milliseconds also preserves every field of the raw result.
-/
@[expose] public section
namespace RegexRel.SourceMatch.Brzo
open RustResidualMatch (Model State walk finish)
open MatchSource (Samples nanos residualPolls limits clock residual_counter)
open MatchRelD4FirstStop (terminalIndex)
open MatchRelG3Measured (Hashes)
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)
open MatchCLI (Request)
open MatchReport (RawResult)

variable {K : Type} [DecidableEq K]

theorem poll_floor (m : Model K) (cap d : Nat) (a : Samples) (word : List Scalar)
    (p : State K) :
    p.generated + (if word = [] then 0 else 1) ≤ residualPolls (walk m (limits cap d a) word p) := by
  induction word generalizing p with
  | nil =>
    simp only [walk,RustResidualMatch.finish,ite_true]
    split <;> simp [residualPolls]
  | cons c cs ih =>
    simp only [List.cons_ne_nil,ite_false]
    rw [walk]
    split
    · simp [residualPolls]
    · dsimp only
      split
      · simp [residualPolls]
      next t moved =>
        have count : t.generated = p.generated + 1 := residual_counter _ _ _ _ _ moved
        split
        · simp [residualPolls,count]
        · split
          · unfold RustResidualMatch.finish
            split <;> simp [residualPolls,count]
          · simpa only [count] using
              (Nat.le_add_right _ _).trans (ih t)

theorem walk_extension (m : Model K) (cap d : Nat) (a b : Samples) (word : List Scalar)
    (p : State K)
    (agree : ∀ i < residualPolls (walk m (limits cap d a) word p), nanos a i = nanos b i) :
    walk m (limits cap d a) word p = walk m (limits cap d b) word p := by
  induction word generalizing p with
  | nil => rfl
  | cons c cs ih =>
    have before := poll_floor m cap d a (c :: cs) p
    simp only [List.cons_ne_nil,ite_false] at before
    have same : (limits cap d b).clock p.generated = (limits cap d a).clock p.generated :=
      congrArg MatchSource.millis (agree _ before).symm
    rw [walk,walk,same]
    rw [walk] at agree
    simp only [limits] at agree ⊢
    by_cases late : d ≤ clock a p.generated
    · simp only [late, ite_true]
    simp only [late, ite_false] at agree ⊢
    cases moved : RustResidualMatch.advance m cap {p with generated := p.generated+1} c with
    | none => rfl
    | some t =>
      rw [moved] at agree
      dsimp only at agree ⊢
      cases found : RustResidualMatch.keyAt t t.current with
      | none => rfl
      | some key =>
        rw [found] at agree
        dsimp only at agree ⊢
        by_cases dead : m.dead key = true
        · simp only [dead, ite_true]
        simp only [dead] at agree ⊢
        exact ih t agree

theorem report_extension (a b : Samples) (e : Expr) (s : String) (q : Request)
    (agree : ∀ i < residualPolls (report a e s q), nanos a i = nanos b i) :
    report a e s q = report b e s q :=
  walk_extension RustResidualMatch.brzozowski q.cap q.deadline a b (sourceWord s)
    (RustResidualMatch.seed (RustResidualAlgebra.Reg.fromExpr e)) agree

theorem run_same (h : Hashes) (a b : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length < 2^64)
    (agree : ∀ i < residualPolls (report a e s q), nanos a i = nanos b i)
    (terminal : clock a (residualPolls (report a e s q)) =
      clock b (residualPolls (report a e s q))) :
    run h a e s q = run h b e s q := by
  rw [result _ _ _ _ _ width,result _ b _ _ _ width,answer,answer,
    ← report_extension a b e s q agree]
  simp only [terminal]

theorem terminal_index (a : Samples) (e : Expr) (s : String) (q : Request) :
    terminalIndex (answer a e s q) = residualPolls (report a e s q) :=
  (MatchRelD4Terminal.invoke_terminal (rs := ⟨0,0,0⟩) (g := ⟨[],0,0⟩) (source := e)
    (impl := .derivative) (mode := .forward) (subject := s)
    (lim := limits q.cap q.deadline a) (ms := clock a (residualPolls (report a e s q)))
    (raw := answer a e s q) (by decide) rfl).1

theorem run_stable_at (h : Hashes) (a b : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length < 2^64)
    (agree : ∀ i ≤ terminalIndex (answer a e s q), nanos a i = nanos b i) :
    run h a e s q = run h b e s q := by
  rw [terminal_index] at agree
  exact run_same h a b e s q width (fun i hi => agree i hi.le)
    (congrArg MatchSource.millis (agree _ le_rfl))

theorem run_stable {h : Hashes} {samples later : Samples} {e : Expr} {s : String}
    {q : Request} {raw : RawResult} (width : (sourceWord s).length < 2^64)
    (ran : run h samples e s q = some raw)
    (same : ∀ i ≤ terminalIndex raw, nanos samples i = nanos later i) :
    run h later e s q = some raw := by
  have value := Option.some.inj ((result h samples e s q width).symm.trans ran)
  rw [← value] at same
  exact (run_stable_at h samples later e s q width same).symm.trans ran

end RegexRel.SourceMatch.Brzo
