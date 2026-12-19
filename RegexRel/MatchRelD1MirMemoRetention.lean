module

public import RegexRel.MatchRelD1MirMemoSharingBudget

@[expose] public section
namespace RegexRel.MatchRelD1MirCallKeyBudget

open RustResidualAlgebra (Reg)
open RustResidualFrontier (nullable)
open RustResidualCache (Entry lookup)
open RustResidualMatch (brzozowski)
open RustAntimirovSearch (NormalReg NormalForm norm_concat_children)
open MatchRelD2Steps (Memo MemoKey)
open MatchRelD2MemoWalk (PrivateMemo)
open MatchRelD3MemoWalk (FormMemo TermKey)
open MatchRelD2MirDerivative (callKeys normal_call_smaller Control recursiveMemo recursive_frame_normal
  recursiveMemoWithConstructs recursive_resolution_with_constructs_exact)
open MatchRelD2MirDerivativeCaptured (captured)
open MatchRelD3MirRawConstruct (computeRaw runRaw rawRecursiveCalls raw_recursive_frame_exact inspectedMemo)
open MatchRelD3MirPartial (RecursiveCalls normalizedSuffix concat_suffix_exact pinnedControl)
open MatchRelD2MirRegLeaves (captured_nullable_exact)

/-- Decoded memo calls prepend entries and preserve every successful
older lookup, even when distinct structural keys share a hash word. -/
def Retains [DecidableEq K] (hash : K → UInt64) (old new : List (Entry K V)) : Prop :=
  (∃ added, new = added ++ old) ∧
    ∀ key value, lookup hash key old = some value → lookup hash key new = some value

theorem retains_self [DecidableEq K] (hash : K → UInt64) (table : List (Entry K V)) :
    Retains hash table table := ⟨⟨[],rfl⟩,fun _ _ same => same⟩

theorem retains_trans [DecidableEq K] {hash : K → UInt64} {a b c : List (Entry K V)}
    (ab : Retains hash a b) (bc : Retains hash b c) : Retains hash a c := by
  obtain ⟨⟨added,byPrefix⟩,lookupAB⟩ := ab
  obtain ⟨⟨extra,byExtra⟩,lookupBC⟩ := bc
  exact ⟨⟨extra ++ added,by rw [byExtra,byPrefix,List.append_assoc]⟩,
    fun _ _ present => lookupBC _ _ (lookupAB _ _ present)⟩

theorem retains_insert [DecidableEq K] (hash : K → UInt64) (key : K) (value : V)
    (old updated : List (Entry K V)) (retained : Retains hash old updated)
    (missed : lookup hash key old = none) :
    Retains hash old (⟨hash key,key,value⟩ :: updated) := by
  obtain ⟨⟨added,same⟩,lookups⟩ := retained
  refine ⟨⟨⟨hash key,key,value⟩ :: added,by rw [same,List.cons_append]⟩,?_⟩
  intro query prev found
  have other : key ≠ query := by
    rintro rfl
    rw [missed] at found
    cases found
  simpa [lookup,other] using lookups query prev found

theorem retained_rows_le [DecidableEq K] {hash : K → UInt64} {old new : List (Entry K V)}
    (retained : Retains hash old new) : old.length ≤ new.length := by
  obtain ⟨⟨added,rfl⟩,_⟩ := retained
  simp

theorem derivative_collect_retains (hash : MemoKey → UInt64) (ops : PrivateMemo brzozowski Memo)
    (keys : List Reg) (c : Scalar) (memo : Memo)
    (sub : ∀ child ∈ keys, ∀ rows, Retains hash rows (ops.resolve rows child c).2) :
    Retains hash memo (MatchRelD2MirDerivative.collect ops c keys memo).2 := by
  induction keys generalizing memo with
  | nil => exact retains_self hash memo
  | cons child rest ih =>
    exact retains_trans (sub child List.mem_cons_self memo)
      (ih (ops.resolve memo child c).2 (fun k member => sub k (List.mem_cons_of_mem _ member)))

theorem derivative_miss_retains (hash : MemoKey → UInt64) (ops : PrivateMemo brzozowski Memo)
    (key : Reg) (c : Scalar) (memo : Memo)
    (sub : ∀ child ∈ callKeys key, ∀ rows, Retains hash rows (ops.resolve rows child c).2) :
    Retains hash memo (captured.computeMiss ops memo key c).2 := by
  cases key with
  | null | eps | atom => exact retains_self hash memo
  | star inner => exact sub inner (by simp [callKeys]) memo
  | alt parts => exact derivative_collect_retains hash ops parts c memo sub
  | concat parts =>
    cases parts with
    | nil => exact retains_self hash memo
    | cons head rest =>
      have first := sub head (by simp [callKeys]) memo
      by_cases branch : nullable head = true
      · have next := sub (Reg.mkConcat rest) (by simp [callKeys,branch]) (ops.resolve memo head c).2
        simpa only [Control.computeMiss,branch,ite_true] using retains_trans first next
      · simpa only [Control.computeMiss,ite_eq_right branch] using first

theorem derivative_retains (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    Retains hash memo ((recursiveMemo hash).resolve memo key c).2 := by
  rw [recursive_frame_normal hash memo key c normal]
  cases hit : lookup hash (key,c) memo with
  | some value => simpa only [Control.run,hit,captured,ite_true] using retains_self hash memo
  | none =>
    have below (child : Reg) (present : child ∈ callKeys key) (rows : Memo) :=
      derivative_retains hash child (normal_call_smaller normal present).1 c rows
    simp only [Control.run,hit]
    exact retains_insert hash (key,c) _ memo _ (derivative_miss_retains hash _ key c memo below) hit
termination_by sizeOf key
decreasing_by exact (normal_call_smaller normal present).2

theorem checked_derivative_retains (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    Retains hash memo ((recursiveMemoWithConstructs hash).resolve memo key c).2 := by
  rw [recursive_resolution_with_constructs_exact]
  exact derivative_retains hash key normal c memo

theorem partial_collect_retains (hash : TermKey → UInt64) (ops : RecursiveCalls FormMemo)
    (keys : List Reg) (normal : ∀ k ∈ keys, k.Normal) (c : Scalar) (memo : FormMemo)
    (sub : ∀ child : NormalReg, child.val ∈ keys → ∀ rows, Retains hash rows (ops.call rows child c).2) :
    Retains hash memo (MatchRelD3MirPartial.collect ops c keys normal memo).2 := by
  induction keys generalizing memo with
  | nil => exact retains_self hash memo
  | cons child rest ih =>
    exact retains_trans (sub ⟨child,normal child List.mem_cons_self⟩ List.mem_cons_self memo)
      (ih (fun k member => normal k (List.mem_cons_of_mem _ member)) _
        (fun k member => sub k (List.mem_cons_of_mem _ member)))

theorem partial_miss_retains (hash : TermKey → UInt64) (ops : RecursiveCalls FormMemo)
    (key : NormalReg) (c : Scalar) (memo : FormMemo)
    (sub : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ rows, Retains hash rows (ops.call rows child c).2) :
    Retains hash memo (computeRaw pinnedControl ops memo key c).2 := by
  obtain ⟨key,normal⟩ := key
  cases key with
  | null | eps | atom => exact retains_self hash memo
  | alt parts => exact partial_collect_retains hash ops parts _ c memo sub
  | star inner =>
    exact sub ⟨inner,RustAntimirovSearch.norm_star_body _ normal⟩ (by simp [callKeys]) memo
  | concat parts =>
    cases parts with
    | nil => exact retains_self hash memo
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let firstKey : NormalReg := ⟨head,children head List.mem_cons_self⟩
      let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
      have keyEq : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
      have first := sub firstKey (by simp [callKeys,firstKey]) memo
      by_cases branch : nullable head = true
      · have later := sub tail (by simp [callKeys,branch,keyEq]) (ops.call memo firstKey c).2
        simpa only [computeRaw,captured_nullable_exact,branch,ite_true] using retains_trans first later
      · simpa only [computeRaw,captured_nullable_exact,ite_eq_right branch] using first

theorem partial_retains (hash : TermKey → UInt64) (key : NormalReg) (c : Scalar) (memo : FormMemo) :
    Retains hash memo ((rawRecursiveCalls hash).call memo key c).2 := by
  rw [raw_recursive_frame_exact]
  cases hit : lookup hash (key,c) memo with
  | some value => simpa only [runRaw,hit] using retains_self hash memo
  | none =>
    have sub (child : NormalReg) (present : child.val ∈ callKeys key.val) (rows : FormMemo) :=
      partial_retains hash child c rows
    simp only [runRaw,hit]
    exact retains_insert hash (key,c) _ memo _ (partial_miss_retains hash _ key c memo sub) hit
termination_by sizeOf key.val
decreasing_by exact (normal_call_smaller key.property present).2

theorem checked_partial_retains (hash : TermKey → UInt64) (form : NormalForm) (c : Scalar) (memo : FormMemo) :
    Retains hash memo ((inspectedMemo hash).resolve memo form c).2 :=
  partial_collect_retains hash (rawRecursiveCalls hash) _ form.property c memo
    (fun child _ rows => partial_retains hash child c rows)

end RegexRel.MatchRelD1MirCallKeyBudget
