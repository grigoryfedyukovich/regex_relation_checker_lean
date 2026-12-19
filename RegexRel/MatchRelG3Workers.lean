module

public import RegexRel.MatchRelG3Assemble
public import RegexRel.MatchRelG3DispatchRefine
public import RegexRel.MatchRelC3TimedRefinement
public import RegexRel.MatchRelD2MirBackend
public import RegexRel.MatchRelD3MirAntimirovForm

@[expose] public section
namespace RegexRel.MatchRelG3Workers

open RustNfaArena (Resources Nfa)
open RustAstAdapter (Expr)
open RustPublicParsedMatch (sourceWord)
open RustResidualMatch (brzozowski)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MemoWalk (TermKey)
open MatchRelG3Dispatch (WorkerCalls runConfigured captured_method_dispatch captured_match_fields)
open MatchRelG3Orientation (Image forwardCalls)
open MatchRelG3Wrapped (Exact wrapped)
open MatchReport (RawResult)
open MatchCLI (Request)
open MatchSource (Samples)
open MatchRelD3MirAntimirov (matchInputWithForm form_facade_exact captured_match_input_exact)

variable {Table : Type}

/-- The two timed residual entries ignore the graph formal in their
facades. Their returned status, counters and elapsed read are computed
from the oriented expression and input. -/
def workers (rs : Resources) (samples : Samples) (ops : PrivateMemo brzozowski Table)
    (initial : Table) (hash : TermKey → UInt64) : WorkerCalls Request where
  nfa := fun g s q => MatchRelC3Timed.defaultRaw ⟨g,rs.stateSlots,q.cap,q.deadline,s,samples⟩
  brzozowski := fun e s q =>
    MatchRelD2MirBackend.worker ops initial q.cap q.deadline (MatchSource.nanos samples) e s
  antimirov := fun e s q =>
    (MatchRelD3MirAntimirov.runWithForm hash e s ⟨q.cap,q.deadline,2^64-1⟩ samples).toOption.map
      (fun out => MatchRelD3MirAntimirov.packRaw MatchRelD3MirAntimirov.captured s
        (MatchSource.clock samples out.polls) out.report)

theorem facade_ignored_graph (rs : Resources) (samples : Samples) (ops : PrivateMemo brzozowski Table)
    (initial : Table) (hash : TermKey → UInt64) (e : Expr) (g : Nfa) (s : String) (q : Request) :
    (workers rs samples ops initial hash).brzozowski e s q =
      MatchRelD2MirBackend.backend ops initial g e s q.cap q.deadline (MatchSource.nanos samples) ∧
    (workers rs samples ops initial hash).antimirov e s q =
      (matchInputWithForm hash () e g s ⟨q.cap,q.deadline,2^64-1⟩ samples).toOption := by
  refine ⟨rfl,?_⟩
  simp only [workers, matchInputWithForm]
  cases MatchRelD3MirAntimirov.runWithForm hash e s ⟨q.cap,q.deadline,2^64-1⟩ samples <;> rfl

theorem workers_exact (rs : Resources) (samples : Samples) (ops : PrivateMemo brzozowski Table)
    (initial : Table) (valid : ops.Valid initial) (hash : TermKey → UInt64) :
    Exact rs samples (workers rs samples ops initial hash).invoke := by
  intro impl e g s q wf length _ _
  have input : (sourceWord s).length < 2^64 := by
    rw [show (sourceWord s).length = s.length from MatchOrient.send_length .forward s]
    exact length
  cases impl with
  | nfa =>
    exact MatchRelC3Timed.default_raw_exact ⟨g,rs.stateSlots,q.cap,q.deadline,s,samples⟩
      wf wf.stateSlots input
  | derivative =>
    exact (facade_ignored_graph rs samples ops initial hash e g s q).1.trans
      (MatchRelD2MirBackend.backend_exact ops initial g e s q.cap q.deadline
        (MatchSource.nanos samples) valid input)
  | antimirov =>
    let cfg : MatchRelD3MirAntimirov.Config := ⟨q.cap,q.deadline,2^64-1⟩
    have width : (sourceWord s).length ≤ cfg.wordMax := by
      change (sourceWord s).length ≤ 2^64-1
      omega
    refine (facade_ignored_graph rs samples ops initial hash e g s q).2.trans ?_
    rw [form_facade_exact hash e g s cfg samples width,
      captured_match_input_exact hash e g s cfg samples width]
    rfl

/-- Equality holds before graph construction has been proved successful.
Even a failed reversed graph call has the same stopped projection. -/
theorem factory_composition (w : WorkerCalls Request) (sel : RegexConfig.Selection)
    (pattern s : String) (e : Expr) (g : Nfa) (q : Request) :
    (runConfigured w id sel pattern s e g q).map (·.2.1) = wrapped w.invoke sel e g s q := by
  simp only [runConfigured, captured_match_fields, Option.bind_eq_bind, Option.bind_some,
    wrapped, Image.run, forwardCalls, captured_method_dispatch, MatchOrient.selection]

end RegexRel.MatchRelG3Workers
