module

public import RegexRel.MatchRelF2Bytes

@[expose] public section
namespace RegexRel.MatchRelG3

open MatchJSON MatchCLI

def markerPhases : Phases := ⟨0, 0, 0, 0, 0⟩

def markerSubject (literal : Bool) : String :=
  if literal then String.ofList MatchText.slot
  else String.ofList (MatchText.timing markerPhases 0)

def markerDecision (positive : Bool) (subject : String) : Decision :=
  if positive then .yes subject else .no subject

def markerVerdict (positive : Bool) : Status :=
  if positive then .yes else .no

theorem marker_subject_spellings :
    markerSubject true = "__REGEXREL_TIMING_LINE__" ∧
    markerSubject false =
      "timing: parse=0 ms, build=0 ms, backend=0 ms, extract=0 ms, validate=0 ms, render=0 ms, total=0 ms" :=
  by
    refine ⟨by decide +kernel, ?_⟩
    have zero : dec 0 = ['0'] := by
      rw [dec, Nat.toDigits_of_lt_base (by decide)]
      simp
    simp only [markerSubject, Bool.false_eq_true, ↓reduceIte, MatchText.timing, markerPhases, sum, Nat.add_zero, zero]
    decide +kernel

theorem marker_subjects_ne : markerSubject true ≠ markerSubject false :=
  (MatchText.unconditional_collision (⟨⟨⟨0, 0, 0⟩, 0, 0⟩, markerPhases, 0⟩)).1

theorem marker_decision_injective (positive : Bool) :
    Function.Injective (markerDecision positive) := by
  intro x y eq
  cases positive
  · exact Decision.no.inj eq
  · exact Decision.yes.inj eq

theorem marker_compact_bytes {positive : Bool} {x y : Document}
    (dx : x.pre.d = markerDecision positive (markerSubject true))
    (dy : y.pre.d = markerDecision positive (markerSubject false))
    (px : x.pre.phases = markerPhases) (py : y.pre.phases = markerPhases)
    (rx : x.renderingMs = 0) (ry : y.renderingMs = 0) :
    MatchText.bytes false (.normal x) = MatchText.bytes false (.normal y) := by
  have collide : MatchText.display markerPhases 0 (markerSubject true) =
      MatchText.display markerPhases 0 (markerSubject false) :=
    (MatchText.unconditional_collision (⟨⟨⟨0, 0, 0⟩, 0, 0⟩, markerPhases, 0⟩)).2
  rw [MatchText.bytes, MatchText.bytes]
  cases positive
  · rw [MatchText.no_text _ _ dx, MatchText.no_text _ _ dy, px, py, rx, ry, collide]
  · rw [MatchText.yes_text _ _ dx, MatchText.yes_text _ _ dy, px, py, rx, ry, collide]

theorem marker_stats_injective {x y : Document}
    (eq : MatchText.bytes true (.normal x) = MatchText.bytes true (.normal y)) :
    x.pre.d = y.pre.d :=
  ((MatchText.normal_eq x y).mp ((utf_inj ..).mp eq)).1

/-- Read the decision on the two stats outputs fixed by the fixture. -/
def markerReadStats (literal displayed : Document) (bytes : ByteArray) : Option Decision :=
  if bytes = MatchText.bytes true (.normal literal) then some literal.pre.d
  else if bytes = MatchText.bytes true (.normal displayed) then some displayed.pre.d
  else none

theorem marker_stats_recovers_decisions (literal displayed : Document)
    (different : literal.pre.d ≠ displayed.pre.d) :
    markerReadStats literal displayed (MatchText.bytes true (.normal literal)) = some literal.pre.d ∧
    markerReadStats literal displayed (MatchText.bytes true (.normal displayed)) = some displayed.pre.d := by
  have bytesNe : MatchText.bytes true (.normal displayed) ≠ MatchText.bytes true (.normal literal) :=
    fun eq => different (marker_stats_injective eq.symm)
  simp [markerReadStats, bytesNe]

def markerReadJson (bytes : ByteArray) : Option Decision :=
  (decode bytes).map (fun doc => doc.pre.d)

end RegexRel.MatchRelG3
