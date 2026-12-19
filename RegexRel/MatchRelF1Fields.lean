module

public import RegexRel.MatchRelF1Report
public import RegexRel.MatchOrient

@[expose] public section
namespace RegexRel.MatchRelF1

open MatchJSON MatchCLI MatchReport

theorem published_payload {p s r v replay x}
    (published : publish p s r v replay = some (.ok x)) :
    payloadView x = payloadView (fromOutcome p s r) := by
  have h := (public_report_exact p s r v replay _).mpr published
  cases h with
  | skipped => rfl
  | accepted => exact public_preserved p s r v

theorem positive_original {p s r v replay x}
    (published : publish p s r v replay = some (.ok x))
    (faithful : Faithful s r) (found : r.code = .found) :
    x.verdict = .yes ∧ x.witness = some ⟨s, "in_language", s.length⟩ := by
  have h := published_payload published
  have baseWitness := (channels p s r).2.1.trans
    ((chosen_exact r s).mpr ⟨found, faithful found⟩)
  have baseVerdict : (fromOutcome p s r).verdict = .yes := by
    rw [assemble]
    exact (classifies r.code).1.mpr found
  simp only [payloadView, Prod.mk.injEq, baseWitness, baseVerdict, witness_spec] at h
  exact ⟨h.1, h.2.1⟩

/-- Restore the reported witness by scalar reversal before comparing the
worker's polarity to the independent replay on the original subject. -/
theorem positive_reversed {p s r v replay x}
    (published : publish p s {r with witness := r.witness.map MatchOrient.flipText}
      v replay = some (.ok x))
    (faithful : Faithful (MatchOrient.flipText s) r) (found : r.code = .found) :
    x.verdict = .yes ∧ x.witness = some ⟨s, "in_language", s.length⟩ := by
  refine positive_original published (fun _ => ?_) found
  simp [faithful found, MatchOrient.flip_twice]

theorem published_scalar_count {p s r v replay x w}
    (published : publish p s r v replay = some (.ok x)) (witness : x.witness = some w) :
    r.witness = some w.value ∧ w.relation = "in_language" ∧ w.codepoints = w.value.length := by
  have h := published_payload published
  simp only [payloadView, Prod.mk.injEq] at h
  exact chosen_value (((channels p s r).2.1.symm.trans h.2.1.symm).trans witness)

theorem multibyte_positive (p : Parameters) (v steps : Nat) :
    ∃ x, publish p "雪a" (injected (some "雪a")) v (fun _ => some (true, steps)) = some (.ok x) ∧
      x.witness = some ⟨"雪a", "in_language", 2⟩ ∧ "雪a".utf8ByteSize = 4 := by
  refine ⟨afterCheck p "雪a" (injected (some "雪a")) v, rfl, ?_, by decide +kernel⟩
  have h := (kept p "雪a" (injected (some "雪a")) v).1
  rw [h]
  decide +kernel

theorem empty_witness_distinct (p : Parameters) (v : Nat) :
    ∃ present absent,
      publish p "" (injected (some "")) v (fun _ => some (true, 0)) = some (.ok present) ∧
      publish p "" (injected none) v (fun _ => some (true, 0)) = some (.ok absent) ∧
      present.witness = some ⟨"", "in_language", 0⟩ ∧ absent.witness = none ∧ present ≠ absent := by
  let present := afterCheck p "" (injected (some "")) v
  let absent := afterCheck p "" (injected none) v
  have someEmpty : present.witness = some ⟨"", "in_language", 0⟩ := (kept ..).1
  have noWitness : absent.witness = none := (kept ..).1
  refine ⟨present, absent, rfl, rfl, someEmpty, noWitness, fun eq => ?_⟩
  have same := congrArg Record.witness eq
  rw [someEmpty, noWitness] at same
  contradiction

theorem negative_fields {p s r v replay x} (published : publish p s r v replay = some (.ok x))
    (negative : r.code = .exhausted) :
    x.verdict = .no ∧ x.witness = none ∧ x.id = "match.no" ∧ x.input = some s := by
  have h := published_payload published
  rw [assemble] at h
  simpa [payloadView, baseReport, negative, verdictOf, chosen, ident] using
    (show x.verdict = (baseReport p r).verdict ∧ x.witness = chosen r ∧
      x.id = ident r.code ∧ x.input = (if r.code = .exhausted then some s else none) from
      ⟨congrArg Prod.fst h, congrArg (fun a => a.2.1) h, congrArg (fun a => a.2.2.1) h,
        congrArg (fun a => a.2.2.2.2.1) h⟩)

theorem multibyte_negative (p : Parameters) (v steps : Nat) :
    ∃ x, publish p "雪a" ⟨.exhausted, none, none, 1, steps, 0, 0⟩ v
      (fun _ => some (false, steps)) = some (.ok x) ∧
      x.verdict = .no ∧ x.witness = none ∧ x.id = "match.no" ∧ x.input = some "雪a" := by
  let r : RawResult := ⟨.exhausted, none, none, 1, steps, 0, 0⟩
  exact ⟨afterCheck p "雪a" r v, rfl,
    negative_fields (r := r) (v := v) (replay := fun _ => some (false, steps)) rfl rfl⟩

end RegexRel.MatchRelF1
