module

public import RegexRel.SourceMatch.Anti
public import RegexRel.SourceMatch.BrzoExtension

/-! Only the prefix of elapsed samples up to and including the terminal
event can affect the public worker report. -/

@[expose] public section
namespace RegexRel.SourceMatch.Anti

open MatchRelG3Measured (Hashes)
open MatchRelD4FirstStop (terminalIndex)
open RustAstAdapter (Expr)
open RustResidualMatch (antimirov seed)
open RustAntimirovSearch (sourceForm)
open RustPublicParsedMatch (sourceWord)
open MatchCLI (Request)
open MatchSource (Samples nanos clock residualPolls limits)

theorem report_extension (a b : Samples) (e : Expr) (s : String) (q : Request)
    (agree : ∀ i < residualPolls (report a e s q), nanos a i = nanos b i) :
    report a e s q = report b e s q :=
  Brzo.walk_extension antimirov q.cap q.deadline a b (sourceWord s) (seed (sourceForm e)) agree

theorem terminal_index (a : Samples) (e : Expr) (s : String) (q : Request) :
    terminalIndex (raw a e s q) = residualPolls (report a e s q) :=
  (MatchRelD4Terminal.invoke_terminal (rs := ⟨0,0,0⟩) (g := ⟨[],0,0⟩) (source := e)
    (impl := .antimirov) (mode := .forward) (subject := s)
    (lim := limits q.cap q.deadline a) (ms := clock a (residualPolls (report a e s q)))
    (raw := raw a e s q) (by decide) rfl).1

theorem run_same (h : Hashes) (a b : Samples) (e : Expr) (s : String) (q : Request)
    (width : (sourceWord s).length < 2^64)
    (agree : ∀ i ≤ terminalIndex (raw a e s q), nanos a i = nanos b i) :
    run h a e s q = run h b e s q := by
  have bound : (sourceWord s).length ≤ (config q).wordMax := Nat.le_sub_one_of_lt width
  rw [terminal_index] at agree
  have terminalEq := congrArg MatchSource.millis (agree _ le_rfl)
  rw [run_exact _ _ _ _ _ bound,run_exact _ b _ _ _ bound,raw,raw,
    ← report_extension a b e s q (fun i less => agree i less.le)]
  simp only [clock,terminalEq]

theorem run_stable {h : Hashes} {a b : Samples} {e : Expr} {s : String} {q : Request}
    {out : MatchReport.RawResult} (width : (sourceWord s).length < 2^64)
    (ran : run h a e s q = some out)
    (same : ∀ i ≤ terminalIndex out, nanos a i = nanos b i) :
    run h b e s q = some out := by
  have bound : (sourceWord s).length ≤ (config q).wordMax := Nat.le_sub_one_of_lt width
  have eq := Option.some.inj ((run_exact h a e s q bound).symm.trans ran)
  subst out
  exact (run_same h a b e s q width same).symm.trans ran

end RegexRel.SourceMatch.Anti
