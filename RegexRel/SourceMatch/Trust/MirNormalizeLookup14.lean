module

public import RegexRel.SourceMatch.Trust.TypedRegions14

/-! Execute the complete typed normalizer, transfer its returned actual
interval vector to a new logical owner, and perform the typed captured
lookup on that vector. The membership result is correct for the original
unnormalized ranges. In particular the returned output is bounded and
normalized; neither the search input nor insertion index is supplied
independently of the normalizer result. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirNormalizeLookup14

open MirNormalization14 (WordInterval Vector project pushValue)
open MirNormalizationEntry14 (sorted)
open RustCharsetNormalize (Bounded NumericMember)

theorem push_length (acc : List WordInterval) (item : WordInterval) :
    (pushValue acc item).length ≤ acc.length+1 := by
  cases acc with
  | nil => simp [pushValue]
  | cons last rest => by_cases h : MirNormalization14.adjacent last item = true <;> simp [pushValue,h]

theorem fold_length (xs acc : List WordInterval) :
    (xs.foldl pushValue acc).length ≤ acc.length+xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons item xs ih =>
    have step := push_length acc item
    have rest := ih (pushValue acc item)
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem output_length (xs : List WordInterval) :
    (((sorted xs).foldl pushValue []).reverse).length ≤ xs.length := by
  have h := fold_length (sorted xs) []
  simpa [sorted] using h

/-- Valid u32 intervals imply the model's upper-bound assumption. -/
theorem bounded (xs : List WordInterval) (ordered : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) :
    Bounded RustCharsetPrimitives.u32Max (xs.map project) := by
  intro i mem
  obtain ⟨j,member,rfl⟩ := List.mem_map.mp mem
  have hi := j.hi.isLt
  exact ⟨ordered j member,by change j.hi.val ≤ 2^32-1; omega⟩

def run (input : Vector) (ch : Scalar) : Option Bool := do
  let normalized ← MirNormalizationEntry14.body input
  let returned := MirBorrow14.fresh (input.owner+4) normalized.loop.value
  let (r,owned) ← MirBorrow14.borrow returned .shared
  MirLookup14.body owned r ch

theorem run_exact (input : Vector) (xs : List WordInterval) (ch : Scalar)
    (free : input.loans = []) (contents : input.contents = some xs)
    (width : xs.length < 2^64) :
    run input ch = some (RustIntervals.test (MatchRelA3Charset.pinnedNormalize.run (xs.map project)) ch) := by
  obtain ⟨receipt,ran,_,finished,projected⟩ :=
    MirNormalizationEntry14.body_exact input xs free contents width
  have len : receipt.loop.value.length < 2^64 := by
    rw [finished.1]
    exact Nat.lt_of_le_of_lt (output_length xs) width
  unfold run
  rw [ran]
  change (MirBorrow14.borrow (MirBorrow14.fresh (input.owner+4) receipt.loop.value) .shared).bind
    (fun (r,owned) => MirLookup14.body owned r ch) = _
  rw [MirBorrow14.borrow_fresh]
  change MirLookup14.body
    (MirBorrow14.push (MirBorrow14.fresh (input.owner+4) receipt.loop.value) .shared)
    (MirBorrow14.handle (MirBorrow14.fresh (input.owner+4) receipt.loop.value) .shared) ch = _
  rw [MirLookup14.fresh_exact _ _ _ len,projected]

theorem membership (input : Vector) (xs : List WordInterval) (ch : Scalar)
    (free : input.loans = []) (contents : input.contents = some xs)
    (width : xs.length < 2^64) (ordered : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) :
    run input ch = some true ↔ NumericMember (xs.map project) ch.val := by
  rw [run_exact input xs ch free contents width,Option.some.injEq]
  obtain ⟨_,norm,preserves⟩ := MatchRelA3Charset.pinned_normalizer_represents (xs.map project) (bounded xs ordered)
  rw [RustIntervals.test, RustIntervals.containsRaw_iff _ _ norm.wellFormed norm.separated]
  exact preserves ch.val

theorem Image.execution (im : TypedRegions14.Image rows) (input : Vector) (xs : List WordInterval)
    (ch : Scalar) (free : input.loans = []) (contents : input.contents = some xs)
    (width : xs.length < 2^64) (ordered : ∀ i ∈ xs, i.lo.val ≤ i.hi.val) :
    MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.normalizer ∧
      MirCursorAdmission14.BoundTemplate rows MirNormalizationAdmission14.key ∧
      MirCursorAdmission14.BoundTemplate rows MirLookupAdmission14.lookup ∧
      MirCursorAdmission14.BoundTemplate rows MirLookupAdmission14.callback ∧
      (run input ch = some true ↔ NumericMember (xs.map project) ch.val) :=
  ⟨im.constructors.normalizer.bound _ (by simp [MirNormalizationAdmission14.templates]),
   im.constructors.normalizer.bound _ (by simp [MirNormalizationAdmission14.templates]),
   im.lookup.bound _ (by simp [MirLookupAdmission14.templates]),
   im.lookup.bound _ (by simp [MirLookupAdmission14.templates]),
   membership input xs ch free contents width ordered⟩

end RegexRel.SourceMatch.Trust.MirNormalizeLookup14
