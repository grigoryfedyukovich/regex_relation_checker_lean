module

public import RegexRel.MatchRelF2Bytes

@[expose] public section
namespace RegexRel.MatchRelA4CliTiming

open MatchJSON (Text lit dec Phases sum)

structure TimingLine where
  parts : List (String × Nat)
  trailing : String

def TimingLine.render (line : TimingLine) (fields : List Nat) : Text :=
  (line.parts.flatMap fun (text, field) => lit text ++ dec (fields[field]?.getD 0)) ++ lit line.trailing

-- Generated from CLI rustc MIR SHA-256 1b5c6d186679c8a9563f9a7af8f0928491a70c81b6a18c04d73ff64b9bcf1e83
-- Selected body SHA-256 d41142e49054780be7534d58c4ce86a116d62d514e5de5c3ea8602c1057b9623
def pinnedTimingLine : TimingLine := ⟨[
  ("timing: parse=", 0),
  (" ms, build=", 1),
  (" ms, backend=", 2),
  (" ms, extract=", 3),
  (" ms, validate=", 4),
  (" ms, render=", 5),
  (" ms, total=", 6)
], " ms"⟩

def wrongTimingField : TimingLine := ⟨[
  ("timing: parse=", 0),
  (" ms, build=", 1),
  (" ms, backend=", 2),
  (" ms, extract=", 3),
  (" ms, validate=", 4),
  (" ms, render=", 4),
  (" ms, total=", 6)
], " ms"⟩
inductive SearchOrder where
  | first | last

structure Finalizer where
  order : SearchOrder
  marker : String

def pinnedFinalizer : Finalizer := ⟨.last, "__REGEXREL_TIMING_LINE__"⟩

def firstMatchFinalizer : Finalizer := ⟨.first, "__REGEXREL_TIMING_LINE__"⟩


def timingInputs (p : Phases) (rendering total : Nat) : List Nat :=
  [p.parse, p.build, p.backend, p.extract, p.validate, rendering, total]

/-- The pinned formatter uses the supplied total field. Connecting it to
    the timing model requires the earlier refresh to have taken place. -/
theorem pinned_timing_line_exact (p : Phases) (rendering : Nat) :
    pinnedTimingLine.render (timingInputs p rendering (sum p rendering)) =
      MatchText.timing p rendering := by
  simp only [TimingLine.render, pinnedTimingLine, timingInputs, List.flatMap_cons,
    List.flatMap_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    MatchText.timing, List.append_nil, List.append_assoc]

end RegexRel.MatchRelA4CliTiming
