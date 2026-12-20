module

public import RegexRel.SourceMatch.ResidualStorage

@[expose] public section
namespace RegexRel.SourceMatch.ResidualWrites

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

/-!
A recursive miss tests the memo before evaluating its children, and
writes to the memo returned by those children. To justify a physical
row census, the original miss must still hold at that later write.
Strengthen the M5 retention induction with a strict bound on the size of
every child query. This proves fresh insertion even on a shared DAG.
-/

variable {J V : Type} [DecidableEq J] {hash : J → UInt64} {P Q : J → Prop}
  {a b d : List (Entry J V)}

inductive Adds (hash : J → UInt64) (P : J → Prop) (a : List (Entry J V)) :
    List (Entry J V) → Prop where
  | nil : Adds hash P a a
  | put {b : List (Entry J V)} {key : J} {value : V}
      (prior : Adds hash P a b) (allowed : P key) (miss : lookup hash key b = none) :
      Adds hash P a (⟨hash key,key,value⟩ :: b)

theorem Adds.trans (first : Adds hash P a b) (rest : Adds hash P b d) : Adds hash P a d := by
  induction rest with
  | nil => exact first
  | put _ allowed miss ih => exact .put ih allowed miss

theorem Adds.weaken (h : Adds hash P a b) (sub : ∀ key, P key → Q key) : Adds hash Q a b := by
  induction h with
  | nil => exact .nil
  | put _ allowed miss ih => exact .put ih (sub _ allowed) miss

theorem Adds.still_absent (h : Adds hash P a b) {key : J} (miss : lookup hash key a = none)
    (different : ¬ P key) : lookup hash key b = none := by
  induction h with
  | nil => exact miss
  | @put b next val _ allowed _ ih =>
    have other : next ≠ key := fun eq => different (eq ▸ allowed)
    simpa only [lookup,other,and_false,ite_false] using ih

structure Unique (hash : J → UInt64) (rows : List (Entry J V)) : Prop where
  unique : (rows.map Entry.key).Nodup
  read : ∀ row ∈ rows, row.bucket = hash row.key ∧ lookup hash row.key rows = some row.value

theorem Unique.empty (hash : J → UInt64) : Unique (V := V) hash [] := ⟨List.nodup_nil,by simp⟩

theorem Adds.unique (h : Adds hash P a b) (first : Unique hash a) : Unique hash b := by
  induction h with
  | nil => exact first
  | @put b next val _ _ miss ih =>
    have ne (row : Entry J V) (mem : row ∈ b) : next ≠ row.key := by
      intro same
      rw [same,(ih.read row mem).2] at miss
      cases miss
    constructor
    · refine List.nodup_cons.mpr ⟨?_,ih.unique⟩
      intro member
      obtain ⟨row,mem,eq⟩ := List.mem_map.mp member
      exact ne row mem eq.symm
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [lookup]
      · simpa [lookup,ne row mem] using ih.read row mem

theorem derivative_collect_writes (hash : MemoKey → UInt64) (allow : MemoKey → Prop) (ops : PrivateMemo brzozowski Memo)
    (keys : List Reg) (c : Scalar) (memo : Memo)
    (sub : ∀ child ∈ keys, ∀ rows, Adds hash allow rows (ops.resolve rows child c).2) :
    Adds hash allow memo (MatchRelD2MirDerivative.collect ops c keys memo).2 := by
  induction keys generalizing memo with
  | nil => exact Adds.nil
  | cons child rest ih =>
    exact Adds.trans (sub child List.mem_cons_self memo)
      (ih (ops.resolve memo child c).2 (fun k member => sub k (List.mem_cons_of_mem _ member)))

theorem derivative_miss_writes (hash : MemoKey → UInt64) (allow : MemoKey → Prop) (ops : PrivateMemo brzozowski Memo)
    (key : Reg) (c : Scalar) (memo : Memo)
    (sub : ∀ child ∈ callKeys key, ∀ rows, Adds hash allow rows (ops.resolve rows child c).2) :
    Adds hash allow memo (captured.computeMiss ops memo key c).2 := by
  cases key with
  | null | eps | atom => exact Adds.nil
  | star inner => exact sub inner (by simp [callKeys]) memo
  | alt parts => exact derivative_collect_writes hash allow ops parts c memo sub
  | concat parts =>
    cases parts with
    | nil => exact Adds.nil
    | cons head rest =>
      have first := sub head (by simp [callKeys]) memo
      by_cases branch : nullable head = true
      · have next := sub (Reg.mkConcat rest) (by simp [callKeys,branch]) (ops.resolve memo head c).2
        simpa only [Control.computeMiss,branch,ite_true] using Adds.trans first next
      · simpa only [Control.computeMiss,ite_eq_right branch] using first

theorem partial_collect_writes (hash : TermKey → UInt64) (allow : TermKey → Prop) (ops : RecursiveCalls FormMemo)
    (keys : List Reg) (normal : ∀ k ∈ keys, k.Normal) (c : Scalar) (memo : FormMemo)
    (sub : ∀ child : NormalReg, child.val ∈ keys → ∀ rows, Adds hash allow rows (ops.call rows child c).2) :
    Adds hash allow memo (MatchRelD3MirPartial.collect ops c keys normal memo).2 := by
  induction keys generalizing memo with
  | nil => exact Adds.nil
  | cons child rest ih =>
    exact Adds.trans (sub ⟨child,normal child List.mem_cons_self⟩ List.mem_cons_self memo)
      (ih (fun k member => normal k (List.mem_cons_of_mem _ member)) _
        (fun k member => sub k (List.mem_cons_of_mem _ member)))

theorem partial_miss_writes (hash : TermKey → UInt64) (allow : TermKey → Prop) (ops : RecursiveCalls FormMemo)
    (key : NormalReg) (c : Scalar) (memo : FormMemo)
    (sub : ∀ child : NormalReg, child.val ∈ callKeys key.val → ∀ rows, Adds hash allow rows (ops.call rows child c).2) :
    Adds hash allow memo (computeRaw pinnedControl ops memo key c).2 := by
  obtain ⟨key,normal⟩ := key
  cases key with
  | null | eps | atom => exact Adds.nil
  | alt parts => exact partial_collect_writes hash allow ops parts _ c memo sub
  | star inner =>
    exact sub ⟨inner,RustAntimirovSearch.norm_star_body _ normal⟩ (by simp [callKeys]) memo
  | concat parts =>
    cases parts with
    | nil => exact Adds.nil
    | cons head rest =>
      let children := norm_concat_children (head :: rest) normal
      let firstKey : NormalReg := ⟨head,children head List.mem_cons_self⟩
      let tail := normalizedSuffix rest (fun r present => children r (List.mem_cons_of_mem _ present))
      have keyEq : tail.val = Reg.mkConcat rest := concat_suffix_exact rest
      have first := sub firstKey (by simp [callKeys,firstKey]) memo
      by_cases branch : nullable head = true
      · have later := sub tail (by simp [callKeys,branch,keyEq]) (ops.call memo firstKey c).2
        simpa only [computeRaw,captured_nullable_exact,branch,ite_true] using Adds.trans first later
      · simpa only [computeRaw,captured_nullable_exact,ite_eq_right branch] using first

theorem derivative_writes (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    Adds hash (fun k => sizeOf k.1 ≤ sizeOf key ∧ k.2 = c)
      memo ((recursiveMemo hash).resolve memo key c).2 := by
  rw [recursive_frame_normal hash memo key c normal]
  cases hit : lookup hash (key,c) memo with
  | some value => simp only [Control.run,hit,captured,ite_true]; exact .nil
  | none =>
    let below := fun k : MemoKey => sizeOf k.1 < sizeOf key ∧ k.2 = c
    have sub (child : Reg) (present : child ∈ callKeys key) (rows : Memo) :
        Adds hash below rows ((recursiveMemo hash).resolve rows child c).2 := by
      have less := normal_call_smaller normal present
      exact (derivative_writes hash child less.1 c rows).weaken
        (fun _ h => ⟨Nat.lt_of_le_of_lt h.1 less.2,h.2⟩)
    have children := derivative_miss_writes hash below _ key c memo sub
    simp only [Control.run,hit]
    exact .put (children.weaken (fun _ h => ⟨h.1.le,h.2⟩)) ⟨Nat.le_refl _,rfl⟩
      (children.still_absent hit (fun h => Nat.lt_irrefl _ h.1))
termination_by sizeOf key
decreasing_by exact (normal_call_smaller normal present).2

theorem term_writes (hash : TermKey → UInt64) (key : NormalReg) (c : Scalar) (memo : FormMemo) :
    Adds hash (fun k => sizeOf k.1.val ≤ sizeOf key.val ∧ k.2 = c)
      memo ((rawRecursiveCalls hash).call memo key c).2 := by
  rw [raw_recursive_frame_exact]
  cases hit : lookup hash (key,c) memo with
  | some value => simp only [runRaw,hit]; exact .nil
  | none =>
    let below := fun k : TermKey => sizeOf k.1.val < sizeOf key.val ∧ k.2 = c
    have sub (child : NormalReg) (present : child.val ∈ callKeys key.val) (rows : FormMemo) :
        Adds hash below rows ((rawRecursiveCalls hash).call rows child c).2 := by
      have less := (normal_call_smaller key.property present).2
      exact (term_writes hash child c rows).weaken
        (fun _ h => ⟨Nat.lt_of_le_of_lt h.1 less,h.2⟩)
    have children := partial_miss_writes hash below _ key c memo sub
    simp only [runRaw,hit]
    exact .put (children.weaken (fun _ h => ⟨h.1.le,h.2⟩)) ⟨Nat.le_refl _,rfl⟩
      (children.still_absent hit (fun h => Nat.lt_irrefl _ h.1))
termination_by sizeOf key.val
decreasing_by exact (normal_call_smaller key.property present).2

theorem recursive_writes (hash : MemoKey → UInt64) (key : Reg) (normal : key.Normal)
    (c : Scalar) (memo : Memo) :
    Adds hash (fun k => k.2 = c) memo ((recursiveMemoWithConstructs hash).resolve memo key c).2 := by
  rw [recursive_resolution_with_constructs_exact]
  exact (derivative_writes hash key normal c memo).weaken (fun _ h => h.2)

theorem inspected_writes (hash : TermKey → UInt64) (key : NormalForm) (c : Scalar) (memo : FormMemo) :
    Adds hash (fun k => k.2 = c) memo ((inspectedMemo hash).resolve memo key c).2 :=
  partial_collect_writes hash (fun k => k.2 = c) (rawRecursiveCalls hash) _ key.property c memo
    (fun child _ rows => (term_writes hash child c rows).weaken (fun _ h => h.2))

end RegexRel.SourceMatch.ResidualWrites
