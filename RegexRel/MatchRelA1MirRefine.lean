module

public import RegexRel.MatchRelA1MirCaptured
public import RegexRel.MatchRelA2Lookup

@[expose] public section
namespace RegexRel.MatchRelA1MirRefine

open MatchRelA1Image MatchRelA1Execute MatchRelA1Lookup MatchRelA1MirDecode MatchRelA1MirCaptured
open RustIntervals RustAstAdapter

theorem checked_lookup_image :
    decode captured.lower = some captured.typed ∧
    calls captured.typed = [.partitionPoint, .checkedIndex] :=
  ⟨lower_decodes captured, rfl⟩

theorem captured_cut (xs : CheckedSet) (ch : Scalar) :
    captured.cut xs.val ch = MatchPartitionCut.insertion xs.val ch.val :=
  MatchRelA2Lookup.model_partition_point_agrees xs ch

/-- At every valid position the closure's true results form precisely the prefix
    required by the library's partition-point contract. -/
theorem captured_predicate_partitioned (xs : CheckedSet) (ch : Scalar) (i : Nat)
    (valid : i < xs.val.length) :
    decide ((xs.val.map Interval.lo).getD i 0 ≤ ch.val) = decide (i < captured.cut xs.val ch) := by
  apply decide_eq_decide.mpr
  have ordered := MatchPartitionCut.starts_ordered xs.property.1 xs.property.2
  have cut := RustBinarySearchOrder.getD_le_iff_lt_boundary (xs.val.map Interval.lo) ch.val i
    ordered (by simpa using valid)
  rw [RustBinarySearchOrder.boundary_map] at cut
  exact cut

theorem captured_safe_predecessor (xs : List Interval) (ch : Scalar)
    (positive : captured.subtracts (captured.cut xs ch) = true) :
    captured.offset ≤ captured.cut xs ch ∧
    ∃ edge, xs[captured.cut xs ch - captured.offset]? = some edge := by
  have guard : 0 < partitionPoint xs ch.val := by
    simpa [captured, Lookup.subtracts, Lookup.cut, partitionPoint, startPrefix, Field.read,
      Comparison.test] using positive
  exact MatchRelA2Lookup.model_predecessor_safe xs ch guard

theorem captured_word_projection (xs : List Interval) (ch : Scalar) (room : xs.length < 2^64) :
    ch.val.toUInt32.toNat = ch.val ∧
    (captured.cut xs ch).toUInt64.toNat = captured.cut xs ch ∧
    (captured.cut xs ch - captured.offset).toUInt64.toNat = captured.cut xs ch - captured.offset :=
  ⟨MatchRelA2Lookup.scalar_cast_exact ch, MatchRelA2Lookup.lookup_width64 room ch⟩

theorem captured_eval (xs : List Interval) (ch : Scalar) :
    captured.eval xs ch = .ok (containsRaw xs ch.val) := by
  rw [← containsByIndex_eq xs ch.val]
  have cut_eq : (xs.takeWhile fun i => decide (i.lo ≤ ch.val)).length =
      partitionPoint xs ch.val := rfl
  by_cases h : 0 < partitionPoint xs ch.val
  · obtain ⟨safe, edge, found⟩ := MatchRelA2Lookup.model_predecessor_safe xs ch h
    simp [Lookup.eval, Lookup.subtracts, Lookup.cut, captured, Comparison.test, Field.read,
      cut_eq, h, safe, found, containsByIndex, Nat.ne_of_gt h]
  · have zero : partitionPoint xs ch.val = 0 := by omega
    simp [Lookup.eval, Lookup.subtracts, Lookup.cut, captured, Comparison.test, Field.read,
      cut_eq, zero, containsByIndex]

/-- Refinement of the generated instruction image against the interval adapter.
    Rust's standard-library and MIR frontend semantics are external contracts. -/
theorem translated_lookup_refines (xs : CheckedSet) (ch : Scalar) :
    run 7 captured.lower xs.val ch = .ok (test xs.val ch) ∧
    (run 7 captured.lower xs.val ch = .ok true ↔ ∃ edge ∈ xs.val, edge.contains ch = true) := by
  rw [lower_executes, captured_eval]
  refine ⟨rfl, ?_⟩
  simpa only [Except.ok.injEq, test] using test_iff xs.val ch xs.property.1 xs.property.2

theorem generated_agrees_with_model (xs : List Interval) (ch : Scalar) :
    run 7 captured.lower xs ch = run 7 lookupImage xs ch := by
  rw [lower_executes, captured_eval, MatchRelA2Lookup.model_run_lookup]

/-- Executions of the typed images generated from the original artifact and the
    five accepted artifact mutations. The two failure tests select different
    paths, the bounds trap after subtraction and the subtraction trap. -/
theorem generated_mutation_controls :
    run 7 captured.lower [⟨97,97⟩] characterA = .ok true ∧
    run 7 predicateChanged.lower [⟨97,97⟩] characterA = .ok false ∧
    run 7 endpointChanged.lower [⟨97,97⟩] characterA = .ok false ∧
    run 7 offsetChanged.lower [⟨97,97⟩] characterA = .error .trap ∧
    run 7 guardChanged.lower [] characterA = .error .trap ∧
    run 7 branchChanged.lower [⟨97,97⟩] characterA = .ok false := by
  repeat' first | apply And.intro | rfl


end RegexRel.MatchRelA1MirRefine
