module

public import RegexRel.MatchRelA4ReportLeafImage
public import RegexRel.MatchJSON
public import RegexRel.MatchRelA3Counters

@[expose] public section
namespace RegexRel.MatchRelA4ReportLeaves

open MatchReport (Evidence makeWitness)
open MatchJSON (Phases sum)

def witnessNew (value relation : String) : Evidence :=
  ⟨value, relation, value.length⟩

theorem witness_new_exact (value relation : String) :
    runWitness pinnedWitness standardWitnessCalls value relation = some (witnessNew value relation) := by
  change (some ⟨value, relation, value.toList.length⟩ : Option Evidence) = _
  rw [witnessNew, String.length_toList]

/-- The String dereference and iterator contracts act on the same original
    string. The generic Into conversion supplies the caller's relation. -/
theorem witness_new_from_call_contracts (calls : WitnessCalls) (value relation : String)
    (deref : calls.deref value = value)
    (chars : calls.chars value = value.toList)
    (count : calls.count value.toList = value.toList.length) :
    runWitness pinnedWitness calls value relation = some (witnessNew value (calls.intoString relation)) := by
  change (some ⟨value, calls.intoString relation,
    calls.count (calls.chars (calls.deref value))⟩ : Option Evidence) = _
  rw [deref, chars, count, witnessNew, String.length_toList]

theorem match_witness_new (value : String) :
    witnessNew value "in_language" = makeWitness value := by
  simp only [witnessNew, makeWitness, String.length_toList]

/-- On the pinned 64-bit profile, the external addressable-str bound
    suffices for the count to be stored as a usize without truncation. -/
theorem witness_count_fits_word (value relation : String)
    (bytesFit : value.utf8ByteSize < 2^64) :
    (UInt64.ofNat (witnessNew value relation).codepoints).toNat = value.length := by
  have scalars := MatchRelA3Counters.scalar_count_le_utf8_bytes value
  rw [RustSearchWitness.decode, List.length_map, String.length_toList] at scalars
  change (UInt64.ofNat value.length).toNat = value.length
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (scalars.trans_lt bytesFit)

def timingFields (phases : Phases) (rendering total : Nat) : List Nat :=
  [phases.parse, phases.build, phases.backend, phases.extract, phases.validate, rendering, total]

def refreshTotal (phases : Phases) (rendering oldTotal : Nat) : Option Nat :=
  (runTiming pinnedTiming (timingFields phases rendering oldTotal)).bind (fun fields => fields[6]?)

theorem refresh_total_fields_exact (phases : Phases) (rendering oldTotal : Nat) :
    runTiming pinnedTiming (timingFields phases rendering oldTotal) =
      if sum phases rendering < 2^128 then
        some (timingFields phases rendering (sum phases rendering))
      else none := by
  cases phases with
  | mk parsing build backend extract validate =>
    let first := parsing + build
    let second := first + backend
    let third := second + extract
    let fourth := third + validate
    let full := fourth + rendering
    change (if first < 2^128 then
      if second < 2^128 then
        if third < 2^128 then
          if fourth < 2^128 then
            if full < 2^128 then some (timingFields ⟨parsing, build, backend, extract, validate⟩ rendering full)
            else none
          else none
        else none
      else none
      else none) = (if full < 2^128 then some (timingFields ⟨parsing, build, backend, extract, validate⟩ rendering full)
        else none)
    by_cases accepted : full < 2^128
    · have h₁ : first < 2^128 := by dsimp [full, fourth, third, second] at accepted; omega
      have h₂ : second < 2^128 := by dsimp [full, fourth, third] at accepted; omega
      have h₃ : third < 2^128 := by dsimp [full, fourth] at accepted; omega
      have h₄ : fourth < 2^128 := by dsimp [full] at accepted; omega
      simp only [accepted, h₁, h₂, h₃, h₄, ite_true]
    · simp only [accepted, ite_false, ite_self]

theorem refresh_total_exact (phases : Phases) (rendering oldTotal : Nat) :
    refreshTotal phases rendering oldTotal =
      if sum phases rendering < 2^128 then some (sum phases rendering) else none := by
  rw [refreshTotal, refresh_total_fields_exact]
  split <;> rfl

theorem refresh_overflow (phases : Phases) (rendering oldTotal : Nat) :
    refreshTotal phases rendering oldTotal = none ↔ 2^128 ≤ sum phases rendering := by
  rw [refresh_total_exact]
  split <;> simp_all

theorem witness_mutation_control :
    runWitness pinnedWitness standardWitnessCalls "aé😀" "in_language" =
      some ⟨"aé😀", "in_language", 3⟩ ∧
    runWitness swappedWitness standardWitnessCalls "aé😀" "in_language" =
      some ⟨"in_language", "aé😀", 3⟩ := by
  decide +kernel

theorem timing_mutation_controls :
    runTiming pinnedTiming [1, 2, 3, 4, 5, 6, 100] = some [1, 2, 3, 4, 5, 6, 21] ∧
    runTiming repeatedValidation [1, 2, 3, 4, 5, 6, 100] = some [1, 2, 3, 4, 5, 6, 20] ∧
    runTiming writesRendering [1, 2, 3, 4, 5, 6, 100] = some [1, 2, 3, 4, 5, 21, 100] := by
  decide +kernel

theorem witness_mutation_distinguished :
    runWitness pinnedWitness standardWitnessCalls "aé😀" "in_language" ≠
      runWitness swappedWitness standardWitnessCalls "aé😀" "in_language" := by
  rw [witness_mutation_control.1, witness_mutation_control.2]
  decide +kernel

theorem timing_mutations_distinguished :
    runTiming pinnedTiming [1, 2, 3, 4, 5, 6, 100] ≠
      runTiming repeatedValidation [1, 2, 3, 4, 5, 6, 100] ∧
    runTiming pinnedTiming [1, 2, 3, 4, 5, 6, 100] ≠
      runTiming writesRendering [1, 2, 3, 4, 5, 6, 100] := by
  rw [timing_mutation_controls.1, timing_mutation_controls.2.1, timing_mutation_controls.2.2]
  decide +kernel

end RegexRel.MatchRelA4ReportLeaves
