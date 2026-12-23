module

public import RegexRel.SourceMatch.Trust.ParserFrames
public import RegexRel.SourceMatch.Trust.HintOwnership

/-! The return log comes from the decoded parser exits. The ownership log
also records initialization transfers and vector pops at their own sites,
which can precede a nested call. Both logs have execution order. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedFrames

open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open ParserFrames (raw)
open RecursiveCleanup (Run)

structure Trace where
  returns : List ParserFrames.Event
  events : List RecursiveCleanup.Event
  deriving DecidableEq, Repr

abbrev Answer := Except FrontendError Parsed
abbrev Attempt := Option (Answer × Trace)

def erase (out : Attempt) :=
  out.map fun r => (r.1, r.2.events)

def project (r : Run Parsed) := (raw r.output, r.events)

def Trace.join (first second : Trace) : Trace :=
  ⟨first.returns ++ second.returns, first.events ++ second.events⟩

def before (first : Trace) (out : Attempt) : Attempt :=
  out.map fun r => (r.1, first.join r.2)

theorem erase_before (first : Trace) (out : Attempt) :
    erase (before first out) =
      (erase out).map (fun r => (r.1, first.events ++ r.2)) := by
  cases out <;> rfl

theorem obtain_run (out : Attempt) (r : Run Parsed)
    (ok : erase out = some (project r)) :
    ∃ log, out = some (raw r.output, ⟨log,r.events⟩) := by
  rcases out with _|⟨v,⟨log,events⟩⟩
  · contradiction
  · change some (v, events) = some (raw r.output, r.events) at ok
    cases Option.some.inj ok
    exact ⟨log,rfl⟩

end RegexRel.SourceMatch.Trust.NestedFrames
