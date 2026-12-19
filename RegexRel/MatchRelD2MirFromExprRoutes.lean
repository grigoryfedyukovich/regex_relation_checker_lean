module

public import RegexRel.MatchRelD2MirFromExprWorkers

@[expose] public section
namespace RegexRel.MatchRelD2MirFromExpr

open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open RustResidualMatch (run brzozowski)
open RustPublicParsedMatch (sourceWord)
open RustNfaArena (Nfa Resources)
open MatchOrient (Mode orient send receive)
open MatchSource (Samples clock nanos limits residualPolls)

theorem derivative_source_invoke (setup : Setup) (hash : MatchRelD2Steps.MemoKey → UInt64)
    (resources : Resources) (graph : Nfa) (expression : Expr) (mode : Mode) (subject : String)
    (cap deadline : Nat) (samples : Samples)
    (reserved : Reserved setup.reserve setup.wordMax (orient mode expression))
    (width : (sourceWord (send mode subject)).length < 2^64) :
    let lim := limits cap deadline samples
    let result := run brzozowski lim (Reg.fromExpr (orient mode expression)) (sourceWord (send mode subject))
    (derivativeFromSource setup hash cap deadline (nanos samples) (orient mode expression)
      (send mode subject) reserved).map (receive mode) =
      MatchArena.invoke resources graph expression .derivative mode lim subject
        (clock samples (residualPolls result)) := by
  rw [derivative_source_exact setup hash cap deadline (nanos samples) _ _ reserved width]
  rfl

theorem antimirov_source_invoke (setup : Setup) (hash : MatchRelD3MemoWalk.TermKey → UInt64)
    (resources : Resources) (graph : Nfa) (expression : Expr) (mode : Mode) (subject : String)
    (cfg : MatchRelD3MirAntimirov.Config) (samples : Samples)
    (reserved : Reserved setup.reserve setup.wordMax (orient mode expression))
    (width : subject.length ≤ cfg.wordMax) :
    let lim := limits cfg.cap cfg.deadline samples
    let terminal := MatchRelD4Terminal.routeTerminal .antimirov (by decide) mode expression subject lim
    (antimirovFromSource setup hash cfg samples (orient mode expression) (send mode subject) reserved).map
      (receive mode) =
      MatchArena.invoke resources graph expression .antimirov mode lim subject (clock samples terminal) := by
  have orientedWidth : (sourceWord (send mode subject)).length ≤ cfg.wordMax := by
    rw [MatchOrient.send_length]
    exact width
  rw [antimirov_source_exact setup hash cfg samples _ _ reserved orientedWidth]
  have original := MatchRelD3MirAntimirov.captured_oriented_invoke hash resources graph expression mode subject
    cfg samples width
  rw [MatchRelD3MirAntimirov.captured_match_input_exact hash _ graph _ cfg samples orientedWidth] at original
  exact original

end RegexRel.MatchRelD2MirFromExpr
