module

public import RegexRel.MatchRelD1MirResidualResources

@[expose] public section
namespace RegexRel.MatchRelD1MirResidualLayouts

open RustResidualAlgebra (Reg)
open RustAntimirovSearch (Plan NormalReg)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD3MirPartial (RecursiveCalls collect)
open MatchRelD1MirInit (Worker executeTwoMaps constantSamples constantOuter regBuckets
  antimirovInitial)
open MatchRelC1NfaResource (FitsLayout layout_mono)
open RustResidualMatch (brzozowski)

theorem derivative_memo_hit_rows (hash : MemoKey → UInt64) (calls : PrivateMemo brzozowski Memo)
    (rows : Memo) (key : Reg) (c : Scalar) (value : Reg)
    (hit : RustResidualCache.lookup hash (key,c) rows = some value) :
    (MatchRelD2MirDerivative.runWithConstructs MatchRelD2MirDerivativeCaptured.captured
      hash calls rows key c).2.length = rows.length := by
  simp only [MatchRelD2MirDerivative.runWithConstructs,hit,MatchRelD2MirDerivativeCaptured.captured,ite_true]

theorem derivative_memo_miss_rows (hash : MemoKey → UInt64) (calls : PrivateMemo brzozowski Memo)
    (rows : Memo) (key : Reg) (c : Scalar)
    (miss : RustResidualCache.lookup hash (key,c) rows = none) :
    (MatchRelD2MirDerivative.runWithConstructs MatchRelD2MirDerivativeCaptured.captured
      hash calls rows key c).2.length =
    (MatchRelD2MirDerivative.computeWithConstructs MatchRelD2MirDerivativeCaptured.captured
      calls rows key c).2.length + 1 := by
  simp only [MatchRelD2MirDerivative.runWithConstructs,miss,List.length_cons]

theorem partial_memo_hit_rows (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (rows : FormMemo) (key : NormalReg) (c : Scalar) (value : Plan)
    (hit : RustResidualCache.lookup hash (key,c) rows = some value) :
    (MatchRelD3MirRawConstruct.runRaw hash calls rows key c).2.length = rows.length := by
  simp only [MatchRelD3MirRawConstruct.runRaw,hit]

theorem partial_memo_miss_rows (hash : TermKey → UInt64) (calls : RecursiveCalls FormMemo)
    (rows : FormMemo) (key : NormalReg) (c : Scalar)
    (miss : RustResidualCache.lookup hash (key,c) rows = none) :
    (MatchRelD3MirRawConstruct.runRaw hash calls rows key c).2.length =
    (MatchRelD3MirRawConstruct.computeRaw MatchRelD3MirPartial.pinnedControl calls rows key c).2.length + 1 := by
  simp only [MatchRelD3MirRawConstruct.runRaw,miss,List.length_cons]

/-- RawForm collection allocates for one output per input term, including
empty results. Filtering reduces occupancy only after that reservation. -/
theorem raw_collect_count (calls : RecursiveCalls M) (c : Scalar) (keys : List Reg)
    (normal : ∀ r ∈ keys, r.Normal) (rows : M) :
    (collect calls c keys normal rows).1.length = keys.length := by
  induction keys generalizing rows with
  | nil => rfl
  | cons key rest ih => simp only [collect,List.length_cons,ih]

theorem raw_group_reservation (calls : RecursiveCalls M) (c : Scalar) (keys : List Reg)
    (normal : ∀ r ∈ keys, r.Normal) (rows : M) (fits : FitsLayout rawStride keys.length) :
    let children := (collect calls c keys normal rows).1
    FitsLayout rawStride children.length ∧
      (children.filter (fun p => MatchRelD3MirRawConstruct.tag p !=
        MatchRelD3MirRawConstruct.capturedRaw.groupEmpty)).length ≤ children.length := by
  dsimp only
  exact ⟨by rwa [raw_collect_count],List.length_filter_le ..⟩

/-- Both local memo frame writes add one logical row after recursively
computed rows. Numeric safety follows from a bound for the ensuing
bucket request, including load slack and control bytes. -/
theorem memo_request_safe (worker : Worker) (recursiveRows buckets overhead upperBuckets upperOverhead : Nat)
    (allocated : recursiveRows + 1 ≤ buckets) (bounded : buckets ≤ upperBuckets)
    (extra : overhead ≤ upperOverhead) (layout : FitsTable (memoStride worker) upperBuckets upperOverhead) :
    FitsTable (memoStride worker) buckets overhead ∧ recursiveRows + 1 < 2^64 := by
  have safe := table_request_bound layout bounded extra
  have positive : 0 < memoStride worker := by cases worker <;> decide
  exact ⟨safe,allocated.trans_lt (table_index_word positive safe)⟩

def capOneStar : Reg := .star (.atom [⟨97,97⟩])

theorem cap_one_star_normal : capOneStar.Normal := .star (.atom (by simp)) trivial

def derivativeCapOne :=
  executeTwoMaps brzozowski .brzozowski (regBuckets (fun _ => 0) (fun _ => 0)) [] constantOuter []
    (fun k => [k]) (MatchRelD2MirDerivative.recursiveMemoWithConstructs (fun _ => 0))
    ⟨1,1,64⟩ constantSamples "b" capOneStar []

def partialFirstMemo : FormMemo :=
  ((MatchRelD3MirRawConstruct.inspectedMemo (fun _ => 0)).resolve []
    (antimirovInitial capOneStar cap_one_star_normal) ⟨98,by decide⟩).2

/-- The derivative cap-one execution refuses after two private writes.
The analogous captured partial first step also writes two rows before admission. -/
theorem state_cap_does_not_bound_private_rows :
    derivativeCapOne.map (fun out => (out.stop,out.live.store.states.length,out.live.generated,out.memo.length)) =
      .ok (.stateLimit,1,1,2) ∧
    partialFirstMemo.length = 2 := by
  constructor <;> with_unfolding_all rfl

theorem all_empty_group (n : Nat) :
    MatchRelD3MirRawConstruct.many MatchRelD3MirRawConstruct.capturedRaw
      (List.replicate n Plan.empty) = .empty := by
  unfold MatchRelD3MirRawConstruct.many
  rw [List.filter_replicate]
  rfl

/-- Even a group which immediately becomes Empty has already requested
the unfiltered RawForm array. This is a symbolic layout boundary. -/
theorem empty_group_can_exceed_raw_layout :
    let n := (2^63 - 1) / rawStride + 1
    let emptyParts := List.replicate n Plan.empty
    emptyParts.length < 2^64 ∧ ¬ FitsLayout rawStride emptyParts.length := by
  simp only [List.length_replicate,FitsLayout]
  decide

end RegexRel.MatchRelD1MirResidualLayouts
