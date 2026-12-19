module

public import RegexRel.MatchCLI

@[expose] public section
namespace RegexRel.MatchRelF2

open MatchJSON MatchCLI

inductive MissingTimingField where
  | renderingMs
  | totalMs
  deriving DecidableEq, Repr

/-- The renderer patches JSON's first matching field in each pass. A
missing field keeps the error from that pass, even if an earlier pass succeeded. -/
def patchTimings (phases : Phases) (previous current : Nat) (draft : Text) :
    Except MissingTimingField Text :=
  match replaceNumber rendering previous current draft with
  | none => .error .renderingMs
  | some rendered =>
    match replaceNumber total (sum phases previous) (sum phases current) rendered with
    | none => .error .totalMs
    | some completed => .ok completed

theorem rendering_field_missing (t : Phases) (old new : Nat) (draft : Text) :
    patchTimings t old new draft = .error .renderingMs ↔
      replaceNumber rendering old new draft = none := by
  cases h : replaceNumber rendering old new draft with
  | none => simp [patchTimings, h]
  | some first =>
    cases next : replaceNumber total (sum t old) (sum t new) first <;>
      simp [patchTimings, h, next]

theorem total_field_missing (t : Phases) (old new : Nat) (draft : Text) :
    patchTimings t old new draft = .error .totalMs ↔
      ∃ first, replaceNumber rendering old new draft = some first ∧
        replaceNumber total (sum t old) (sum t new) first = none := by
  cases h : replaceNumber rendering old new draft with
  | none => simp [patchTimings, h]
  | some first =>
    cases next : replaceNumber total (sum t old) (sum t new) first <;>
      simp [patchTimings, h, next]

theorem serialized_timing_fields (p : Front) (old new : Nat) :
    (patchTimings p.phases old new (beforePrint p old)).map (fun xs => xs ++ ['\n']) =
      .ok (pretty ⟨p, new⟩) := by
  simp only [patchTimings, beforePrint, first_patch, second_patch, Except.map,
    Except.ok.injEq]
  exact newline p new

theorem json_timing_controls :
    patchTimings ⟨1, 2, 3, 0, 0⟩ 0 25 (lit "{\"total_ms\": 6}") = .error .renderingMs ∧
    patchTimings ⟨1, 2, 3, 0, 0⟩ 0 25 (lit "{\"rendering_ms\": 0}") = .error .totalMs ∧
    patchTimings ⟨1, 2, 3, 0, 0⟩ 0 25 (lit "{\"rendering_ms\": 0, \"total_ms\": 6}") =
      .ok (lit "{\"rendering_ms\": 25, \"total_ms\": 31}") := by
  let t : Phases := ⟨1, 2, 3, 0, 0⟩
  have d0 : dec 0 = lit "0" := by rw [dec, Nat.toDigits_zero]; rfl
  have d25 : dec 25 = lit "25" := by
    rw [dec, Nat.toDigits_of_base_le (by decide) (by decide), Nat.toDigits_of_lt_base (by decide)]
    change [Nat.digitChar 2, Nat.digitChar 5] = ['2', '5']
    simp
  have d6 : dec (sum t 0) = lit "6" := by
    rw [dec, Nat.toDigits_of_lt_base (by decide)]
    change [Nat.digitChar 6] = ['6']
    simp
  have d31 : dec (sum t 25) = lit "31" := by
    rw [show sum t 25 = 31 by rfl, dec, Nat.toDigits_of_base_le (by decide) (by decide), Nat.toDigits_of_lt_base (by decide)]
    change [Nat.digitChar 3, Nat.digitChar 1] = ['3', '1']
    simp
  have first (suffix : Text) :
      replaceNumber rendering 0 25 (lit "{\"rendering_ms\": 0" ++ suffix) =
        some (lit "{\"rendering_ms\": 25" ++ suffix) := by
    have patch := substitute rendering 0 25 (lit "{") suffix (by decide +kernel)
    rw [d0, d25, ← List.append_assoc, ← List.append_assoc,
      ← List.append_assoc, ← List.append_assoc] at patch
    exact patch
  have second :
      replaceNumber total (sum t 0) (sum t 25) (lit "{\"rendering_ms\": 25, \"total_ms\": 6}") =
        some (lit "{\"rendering_ms\": 25, \"total_ms\": 31}") := by
    have patch := substitute total (sum t 0) (sum t 25) (lit "{\"rendering_ms\": 25, ") (lit "}")
      (by decide +kernel)
    rw [d6, d31] at patch
    exact patch
  refine ⟨?_, ?_, ?_⟩
  · exact (rendering_field_missing ..).mpr
      (missing (clear_extend (by decide +kernel : clear (marker rendering)
        (lit "{\"total_ms\": 6}") = true) _) _)
  · apply (total_field_missing ..).mpr
    refine ⟨lit "{\"rendering_ms\": 25}", first (lit "}"), ?_⟩
    exact missing (clear_extend (by decide +kernel : clear (marker total)
      (lit "{\"rendering_ms\": 25}") = true) _) _
  · change patchTimings t 0 25 (lit "{\"rendering_ms\": 0" ++ lit ", \"total_ms\": 6}") = _
    rw [patchTimings, first]
    rw [show lit "{\"rendering_ms\": 25" ++ lit ", \"total_ms\": 6}" =
      lit "{\"rendering_ms\": 25, \"total_ms\": 6}" by decide +kernel]
    simp only [second]

end RegexRel.MatchRelF2
