module

public import RegexRel.SourceMatch.Storage
public import RegexRel.SourceMatch.Partition

/-!
# Contract for a terminating slice library

The external service sees the slice length and an executable predicate.
The caller must establish that all valid reads succeed and the true bits
precede the false bits. No assumption mentions membership or a particular
cut. A binary search on word-sized indices witnesses the service contract.
-/

@[expose] public section
namespace RegexRel.SourceMatch

open RustAstAdapter MatchRelA1MirCaptured
open Storage (Vec Represents)
open Partition (Probe ReadsCut)

abbrev Service := UInt64 → Probe → Option UInt64

def Boundary (n : UInt64) (probe : Probe) (k : UInt64) : Prop :=
  k ≤ n ∧ ReadsCut probe n.toNat k.toNat

def Service.Valid (f : Service) : Prop :=
  ∀ n probe, (∃ k, Boundary n probe k) →
    ∃ j, f n probe = some j ∧ Boundary n probe j

def binary : Service := fun n probe => (Partition.machine probe n).map Partition.Run.slot

theorem binary_valid : Service.Valid binary := by
  rintro n probe ⟨k, bound, reads⟩
  obtain ⟨r, run, cut, _⟩ :=
    Partition.machine_correct reads n.toNat_lt (UInt64.le_iff_toNat_le.mp bound)
  rw [show n.toNat.toUInt64 = n from UInt64.ofNat_toNat] at run
  refine ⟨k, ?_, bound, reads⟩
  rw [binary, run, Option.map_some, UInt64.toNat_inj.mp cut]

theorem Boundary.unique {n k j : UInt64} {probe : Probe}
    (a : Boundary n probe k) (b : Boundary n probe j) : k = j := by
  have agree (i : UInt64) (hi : i.toNat < n.toNat) : i.toNat < k.toNat ↔ i.toNat < j.toNat :=
    decide_eq_decide.mp (Option.some.inj ((a.2 i hi).symm.trans (b.2 i hi)))
  have hk := UInt64.le_iff_toNat_le.mp a.1
  have hj := UInt64.le_iff_toNat_le.mp b.1
  apply UInt64.toNat_inj.mp
  rcases Nat.lt_trichotomy k.toNat j.toNat with lt | eq | gt
  · exact False.elim ((Nat.lt_irrefl _) ((agree k (lt.trans_le hj)).mpr lt))
  · exact eq
  · exact False.elim ((Nat.lt_irrefl _) ((agree j (gt.trans_le hk)).mp gt))

theorem Service.returns {f : Service} (valid : Service.Valid f)
    {n k : UInt64} {probe : Probe} (h : Boundary n probe k) : f n probe = some k := by
  obtain ⟨j, hj, good⟩ := valid n probe ⟨k, h⟩
  exact hj.trans (congrArg some (good.unique h))

/-- The shared predicate borrows this exact slice and the cast of this character. -/
def closure (v : Vec) (ch : Scalar) : Probe := fun i => v.deref.probe i ch.val.toUInt32

/-- Executable semantics of the admitted source expression on the word store.
The implementation does not have access to a mathematical list of intervals.
A failing service, bad address, overflow or invalid index yields no Boolean. -/
def sourceCall (f : Service) (v : Vec) (ch : Scalar) : Option Bool :=
  (f v.deref.len (closure v ch)).bind fun insertion =>
    Storage.finish v insertion ch.val.toUInt32

variable {v : Vec} {xs : CheckedSet} {f : Service}

theorem callback_partitioned (mem : Represents v xs) (ch : Scalar) :
    Boundary v.deref.len (closure v ch) (captured.cut xs.val ch).toUInt64 := by
  have safe := Storage.lookup_safe mem ch
  refine ⟨safe.bound, ?_⟩
  intro i hi
  rw [safe.cut]
  exact safe.probe i (UInt64.lt_iff_toNat_lt.mpr hi)

theorem partition_point_slice_contract (mem : Represents v xs) (ch : Scalar)
    (valid : Service.Valid f) :
    ∃ k, f v.deref.len (closure v ch) = some k ∧
      Partition.Spec xs ch k.toNat ∧ k ≤ v.len ∧
      (k = 0 ∨ Storage.Positive v xs k) := by
  have safe := Storage.lookup_safe mem ch
  refine ⟨_, Service.returns valid (callback_partitioned mem ch), ?_, safe.bound, ?_⟩
  · exact (Partition.spec_iff _ _ _).mpr safe.cut
  · exact safe.branch.imp And.left And.right

theorem service_agreement (mem : Represents v xs) (ch : Scalar)
    (valid : Service.Valid f) {g : Service} (valid' : Service.Valid g) :
    f v.deref.len (closure v ch) = g v.deref.len (closure v ch) :=
  (Service.returns valid (callback_partitioned mem ch)).trans
    (Service.returns valid' (callback_partitioned mem ch)).symm

theorem sourceCall_total (mem : Represents v xs) (ch : Scalar)
    (valid : Service.Valid f) :
    sourceCall f v ch = some (RustIntervals.test xs.val ch) := by
  rw [sourceCall, Service.returns valid (callback_partitioned mem ch)]
  exact (Storage.lookup_safe mem ch).finish_eq

/-- Witness the service with only valid physical reads. This count is for
the explicit search witness and does not constrain an external library. -/
theorem binary_reads (mem : Represents v xs) (ch : Scalar) :
    ∃ r, Partition.machine (closure v ch) v.len = some r ∧
      r.slot.toNat = captured.cut xs.val ch ∧
      (∀ e ∈ r.reads, Partition.ValidRead (closure v ch) xs.val.length
        (captured.cut xs.val ch) e) ∧
      r.reads.length = RustBinarySearch.comparisonCount xs.val.length := by
  have reads : ReadsCut (closure v ch) xs.val.length (captured.cut xs.val ch) := by
    intro i hi
    rw [← mem.length] at hi
    exact Storage.probe_exact mem ch i (UInt64.lt_iff_toNat_lt.mpr hi)
  have eq := Partition.machine_correct reads mem.room (Partition.cut_spec xs ch).bound
  have len : xs.val.length.toUInt64 = v.len := by rw [← mem.length]; exact UInt64.ofNat_toNat
  rw [len] at eq
  exact eq

end RegexRel.SourceMatch
