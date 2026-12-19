module

public import RegexRel.MatchRelD1MirResidualLayouts
public import RegexRel.MatchRelD1MirResidualCounts
public import RegexRel.MatchRelC1NfaResource

@[expose] public section
namespace RegexRel.MatchRelD1MirResidualLayouts

open MatchRelD1MirInit (Worker initialized_counts)
open RustResidualMatch (Model run)
open RustDerivativeSearch (Limits)
open MatchRelC1NfaResource (FitsLayout requestCeiling request_ceiling_mono layout_mono
  push_request_le_ceiling exact_request_le_ceiling)

def stateStride : Worker → Nat
  | .brzozowski => regStride
  | .antimirov => formStride

def idStride : Worker → Nat
  | .brzozowski => regIdStride
  | .antimirov => formIdStride

def memoStride : Worker → Nat
  | .brzozowski => derivativeMemoStride
  | .antimirov => partialMemoStride

/-- Signed padded allocation size for a hash table request. Bucket
multiplicity and control-byte/alignment overhead are runtime parameters. -/
def FitsTable (stride buckets overhead : Nat) : Prop :=
  stride * buckets + overhead < 2^63

theorem table_request_bound {stride buckets overhead maxBuckets maxOverhead : Nat}
    (safe : FitsTable stride maxBuckets maxOverhead)
    (count : buckets ≤ maxBuckets) (extra : overhead ≤ maxOverhead) :
    FitsTable stride buckets overhead :=
  (Nat.add_le_add (Nat.mul_le_mul_left stride count) extra).trans_lt safe

theorem table_index_word {stride buckets overhead : Nat} (positive : 0 < stride)
    (safe : FitsTable stride buckets overhead) : buckets < 2^64 := by
  have payload := Nat.le_mul_of_pos_left buckets positive
  unfold FitsTable at safe
  omega

def statePeak (cap scalars : Nat) : Nat := min (max 1 cap) (scalars + 1)

structure LayoutPlan (worker : Worker) (cap scalars : Nat) where
  minimum : Nat
  idBuckets : Nat
  idOverhead : Nat
  outerBuckets : Nat
  outerOverhead : Nat
  stateFits : FitsLayout (stateStride worker) (requestCeiling minimum (statePeak cap scalars))
  idsFit : FitsTable (idStride worker) idBuckets idOverhead
  outerFits : FitsTable outerStride outerBuckets outerOverhead

/-- A vector request dominated by the chosen growth policy fits even when
doubling allocates spare positions beyond the actual state cap. -/
theorem capped_vector_request {worker : Worker} {cap scalars old requested : Nat}
    (plan : LayoutPlan worker cap scalars) (growth : old + 1 ≤ statePeak cap scalars)
    (policy : requested ≤ max plan.minimum (max (old + 1) (2 * old))) :
    FitsLayout (stateStride worker) requested :=
  layout_mono (push_request_le_ceiling growth policy) plan.stateFits

/-- The charged and installed counts suffice for logical occupancy
bounds. Native table requests additionally need the supplied bucket and
overhead ceilings, and allocation success is a separate obligation. -/
theorem initialized_payload_layouts [DecidableEq K] (m : Model K) (lim : Limits)
    (start : K) (word : List Scalar) (worker : Worker)
    (plan : LayoutPlan worker lim.maxStates word.length)
    (idsBuckets idsOverhead outerBuckets outerOverhead : Nat)
    (boundedIds : idsBuckets ≤ plan.idBuckets) (boundedIdsExtra : idsOverhead ≤ plan.idOverhead)
    (boundedOuter : outerBuckets ≤ plan.outerBuckets) (boundedOuterExtra : outerOverhead ≤ plan.outerOverhead) :
    let report := run m lim start word
    FitsLayout (stateStride worker) report.after.states.length ∧
      report.after.cache.length ≤ report.after.generated ∧ report.after.generated ≤ word.length ∧
      FitsTable (idStride worker) idsBuckets idsOverhead ∧ FitsTable outerStride outerBuckets outerOverhead := by
  obtain ⟨states,edges,charged⟩ := initialized_counts m lim start word
  exact ⟨layout_mono (states.trans (exact_request_le_ceiling _ _)) plan.stateFits,edges,charged,
    table_request_bound plan.idsFit boundedIds boundedIdsExtra,
    table_request_bound plan.outerFits boundedOuter boundedOuterExtra⟩

theorem actual_trace_layout [DecidableEq K] (m : Model K) (lim : Limits)
    (start : K) (word : List Scalar) (worker : Worker)
    (plan : LayoutPlan worker lim.maxStates word.length)
    (out : MatchRelD1MirInit.TwoResult K M T Memo) (edges : List RustResidualMatch.Edge)
    (modeled : (out.project edges).model.report = run m lim start word) :
    FitsLayout (stateStride worker) out.live.store.states.length ∧
      edges.length ≤ out.live.generated ∧ out.live.generated ≤ word.length := by
  obtain ⟨states,edgeCount,charged,_,_⟩ := initialized_payload_layouts m lim start word worker plan
    plan.idBuckets plan.idOverhead plan.outerBuckets plan.outerOverhead le_rfl le_rfl le_rfl le_rfl
  rw [← modeled] at states edgeCount charged
  exact ⟨states,edgeCount,charged⟩

/-- The arithmetic from a full old allocation can be word-safe while
the selected next allocation is too large for Rust's signed limit. -/
theorem residual_growth_boundary :
    let old := 2^59
    FitsLayout regStride old ∧
      2 * old < 2^64 ∧ old + 1 < 2^64 ∧
      ¬ FitsLayout regStride (2 * old) := by
  simp only [FitsLayout]
  decide

theorem outer_payload_boundary :
    let rows := (2^63 - 1) / outerStride
    FitsTable outerStride rows 0 ∧ ¬ FitsTable outerStride (rows + 1) 0 ∧ rows + 1 < 2^64 := by
  simp only [FitsTable]
  decide

theorem raw_payload_boundary :
    let rows := (2^63 - 1) / rawStride
    FitsLayout rawStride rows ∧ ¬ FitsLayout rawStride (rows + 1) ∧ rows + 1 < 2^64 := by
  simp only [FitsLayout]
  decide

end RegexRel.MatchRelD1MirResidualLayouts
