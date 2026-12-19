module

public import RegexRel.MatchRelA1Lookup
public import RegexRel.MatchGuardedLookup

@[expose] public section
namespace RegexRel.MatchRelA2Lookup

open MatchRelA1Image MatchRelA1Execute MatchRelA1Lookup RustIntervals RustAstAdapter

theorem model_partition_point_agrees (xs : CheckedSet) (ch : Scalar) :
    (xs.val.takeWhile (fun i => Comparison.test .le i.lo ch.val)).length =
      MatchPartitionCut.insertion xs.val ch.val :=
  (MatchPartitionCut.exact_cut xs.val ch.val xs.property.1 xs.property.2).symm

/-- The positive guard ensures checked subtraction succeeds and the read
selects a stored element, even at the right edge of the interval slice. -/
theorem model_predecessor_safe (xs : List Interval) (ch : Scalar)
    (positive : 0 < partitionPoint xs ch.val) :
    1 ≤ partitionPoint xs ch.val ∧
    ∃ edge, xs[partitionPoint xs ch.val - 1]? = some edge := by
  have cut := partitionPoint_le xs ch.val
  have index : partitionPoint xs ch.val - 1 < xs.length := by omega
  exact ⟨positive, xs[partitionPoint xs ch.val - 1], List.getElem?_eq_getElem index⟩

theorem scalar_cast_exact (ch : Scalar) : ch.val.toUInt32.toNat = ch.val := by
  change ch.val % (2^32) = ch.val
  have hex := ch.property.1
  exact Nat.mod_eq_of_lt (by omega)

theorem lookup_width64 {xs : List Interval} (room : xs.length < 2^64) (ch : Scalar) :
    (partitionPoint xs ch.val).toUInt64.toNat = partitionPoint xs ch.val ∧
    (partitionPoint xs ch.val - 1).toUInt64.toNat = partitionPoint xs ch.val - 1 := by
  have cut := partitionPoint_le xs ch.val
  constructor <;> apply Nat.mod_eq_of_lt <;> omega

theorem model_run_lookup (xs : List Interval) (ch : Scalar) :
    run 7 lookupImage xs ch = .ok (containsRaw xs ch.val) := by
  rw [← containsByIndex_eq xs ch.val]
  have cut : (xs.takeWhile (Closure.test ⟨.interval, .value, .start, .le⟩ ch.val)).length =
      partitionPoint xs ch.val := rfl
  by_cases positive : 0 < partitionPoint xs ch.val
  · obtain ⟨safe, edge, found⟩ := model_predecessor_safe xs ch positive
    have nonzero := Nat.ne_of_gt positive
    simp [run, lookupImage, decode, decodeBlock, decodeClosure, closed, nextBlocks, Local.code,
      execute, executeBlock, Frame.require, Frame.read, requireSome, Field.read,
      Comparison.test, Except.bind, Bind.bind, Pure.pure, Except.pure, cut, positive, safe,
      found, containsByIndex, nonzero]
  · have zeroCut : partitionPoint xs ch.val = 0 := by omega
    simp [run, lookupImage, decode, decodeBlock, decodeClosure, closed, nextBlocks, Local.code,
      execute, executeBlock, Frame.require, Frame.read, requireSome,
      Comparison.test, Except.bind, Bind.bind, Pure.pure, Except.pure, cut, zeroCut,
      containsByIndex]

/-- Refinement for every checked interval vector and every Unicode scalar. -/
theorem model_contains_refines (xs : CheckedSet) (ch : Scalar) :
    run 7 lookupImage xs.val ch = .ok (test xs.val ch) ∧
    (run 7 lookupImage xs.val ch = .ok true ↔ ∃ edge ∈ xs.val, edge.contains ch = true) := by
  rw [model_run_lookup]
  refine ⟨rfl, ?_⟩
  simpa only [Except.ok.injEq, test] using test_iff xs.val ch xs.property.1 xs.property.2

theorem endpoint_casts_exact {edge : Interval}
    (ordered : edge.lo ≤ edge.hi) (room : edge.hi < 2^32) :
    edge.lo.toUInt32.toNat = edge.lo ∧ edge.hi.toUInt32.toNat = edge.hi :=
  ⟨Nat.mod_eq_of_lt (ordered.trans_lt room), Nat.mod_eq_of_lt room⟩

theorem model_agrees_with_guarded_lookup (xs : CheckedSet) (ch : Scalar) :
    (run 7 lookupImage xs.val ch).toOption =
      MatchGuardedLookup.eval MatchGuardedLookup.captured xs.val ch.val := by
  rw [model_run_lookup, MatchGuardedLookup.eval_checked]
  rfl

/-- T01 checks exact return values on valid scalars. Faults cannot satisfy
these equalities. -/
theorem lookup_boundary_controls :
    let a : Scalar := ⟨97, by decide⟩
    let b : Scalar := ⟨98, by decide⟩
    let c : Scalar := ⟨99, by decide⟩
    let beforeSurrogates : Scalar := ⟨0xD7FF, by decide⟩
    let afterSurrogates : Scalar := ⟨0xE000, by decide⟩
    let maxScalar : Scalar := ⟨0x10FFFF, by decide⟩
    let boundaries : List Interval := [⟨0xD7FF,0xD7FF⟩, ⟨0xE000,0xE001⟩, ⟨0x10FFFF,0x10FFFF⟩]
    run 7 lookupImage [] a = .ok false ∧
    run 7 lookupImage [⟨97,97⟩] a = .ok true ∧
    run 7 lookupImage [⟨97,97⟩,⟨99,99⟩] b = .ok false ∧
    run 7 lookupImage [⟨97,99⟩] a = .ok true ∧
    run 7 lookupImage [⟨97,99⟩] c = .ok true ∧
    run 7 lookupImage boundaries beforeSurrogates = .ok true ∧
    run 7 lookupImage boundaries afterSurrogates = .ok true ∧
    run 7 lookupImage boundaries maxScalar = .ok true := by
  repeat' first | apply And.intro | rfl

end RegexRel.MatchRelA2Lookup
