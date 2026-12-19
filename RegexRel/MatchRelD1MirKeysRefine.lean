module

public import RegexRel.MatchRelD1MirKeysCaptured

@[expose] public section
namespace RegexRel.MatchRelD1MirKeys

open RustResidualAlgebra (Reg)
open MatchRelD1MirConstruct (kindTag)

theorem word_filter {word : Reg → UInt64} {a b : Reg} {payload : Bool}
    (checked : payload = true ↔ a = b) :
    (if decide (word a = word b) = true then payload else false) = true ↔ a = b := by
  by_cases same : word a = word b
  · simpa only [same,decide_true,ite_true] using checked
  · simp only [same,decide_false,Bool.false_eq_true,ite_false,false_iff]
    exact fun eq => same (congrArg word eq)

set_option maxHeartbeats 400000 in
/-- The decoded comparison never substitutes equality of cached hashes
for equality of structural terms. This is valid for every supplied hash
function, including a constant one. -/
theorem captured_key_eq_exact (word : Reg → UInt64) (a : Reg) :
    ∀ b, equal capturedKeys word a b = true ↔ a = b := by
  refine Reg.rec
    (motive_1 := fun a => ∀ b, equal capturedKeys word a b = true ↔ a = b)
    (motive_2 := fun as => ∀ bs, equalVector capturedKeys word as bs = true ↔ as = bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro b
    rw [equal.eq_def]
    apply word_filter
    cases b <;> simp [capturedKeys,kindTag]
  · intro b
    rw [equal.eq_def]
    apply word_filter
    cases b <;> simp [capturedKeys,kindTag]
  · intro ranges b
    rw [equal.eq_def]
    apply word_filter
    cases b <;> simp [capturedKeys,kindTag]
  · intro parts compared b
    rw [equal.eq_def]
    apply word_filter
    cases b <;> simp [capturedKeys,kindTag]; exact compared _
  · intro parts compared b
    rw [equal.eq_def]
    apply word_filter
    cases b <;> simp [capturedKeys,kindTag]; exact compared _
  · intro body compared b
    rw [equal.eq_def]
    apply word_filter
    cases b <;> simp [capturedKeys,kindTag]; exact compared _
  · intro bs
    cases bs <;> simp [equalVector]
  · intro a as head tail bs
    cases bs with
    | nil => simp [equalVector]
    | cons b bs => simp [equalVector,head,tail]

theorem captured_form_eq_exact (word : Reg → UInt64) (as bs : List Reg) :
    equalVector capturedKeys word as bs = true ↔ as = bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [equalVector]
  | cons a as ih =>
    cases bs <;> simp [equalVector,captured_key_eq_exact,ih]

/-- The Rust receiver carries its specific stored word. Coherence ties
that field, and the words of child residuals, to the same value contract. -/
def cachedEqual (image : Image) (childWord : Reg → UInt64) (a b : CachedReg) : Bool :=
  if decide (a.cached = b.cached) = image.compareOnHash then
    if decide (kindTag a.kind = kindTag b.kind) = image.compareOnTag then
      match a.kind,b.kind with
      | .atom as,.atom bs => decide (as = bs)
      | .concat as,.concat bs | .alt as,.alt bs => equalVector image childWord as bs
      | .star x,.star y => equal image childWord x y
      | _,_ => image.leafEquality
    else image.tagMismatch
  else image.hashMismatch

theorem cached_eq_under_coherence (word : Reg → UInt64) (a b : CachedReg)
    (aValid : a.cached = word a.kind) (bValid : b.cached = word b.kind) :
    cachedEqual capturedKeys word a b = true ↔ a.kind = b.kind := by
  have checked := captured_key_eq_exact word a.kind b.kind
  unfold cachedEqual
  rw [aValid,bValid,equal.eq_def] at *
  exact checked

theorem colliding_tags_still_test_payload :
    equal capturedKeys (fun _ => 0) (.concat [.eps]) (.concat [.null]) = false := by
  apply Bool.eq_false_iff.mpr
  intro result
  have impossible := (captured_key_eq_exact (fun _ => 0) _ _).mp result
  cases impossible

theorem hash_branch_mutation_observable :
    cachedEqual capturedKeys (fun _ => 0) ⟨.null,0⟩ ⟨.eps,0⟩ = false ∧
    cachedEqual {capturedKeys with compareOnTag := false} (fun _ => 0) ⟨.null,0⟩ ⟨.eps,0⟩ = true := by
  decide +kernel

end RegexRel.MatchRelD1MirKeys
