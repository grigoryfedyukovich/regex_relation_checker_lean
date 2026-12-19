module

public import RegexRel.MatchSource
public import RegexRel.MatchRelD2Steps

@[expose] public section

namespace RegexRel.MatchRelG3ResidualBoundary

open MatchSource
open RustResidualAlgebra RustResidualFrontier

private theorem slice_frame_before (site : Site) (text : List String) (i : Nat) (replacement : String)
    (before : i < site.offset) :
    slice site (text.set i replacement) = slice site text := by
  rw [slice, slice, List.drop_set_of_lt before]

/-- Line 47 of the pinned derivative source is in Reg::derivative, before
the selected override, interner and Match loop text ranges. -/
theorem derivative_helper_unobserved (text : List String) (replacement : String) :
    decodeDerivative (text.set 46 replacement) = decodeDerivative text := by
  unfold decodeDerivative lower checkedSites
  simp only [List.all_cons, List.all_nil, agrees,
    slice_frame_before derivativeOverride text 46 replacement (by decide),
    slice_frame_before derivativeIntern text 46 replacement (by decide),
    slice_frame_before derivativeLoop text 46 replacement (by decide)]
  rfl

/-- Line 452 is the null/epsilon branch of partial_der. The text check
similarly observes none of this helper's body. -/
theorem partial_helper_unobserved (text : List String) (replacement : String) :
    decodePartial (text.set 451 replacement) = decodePartial text := by
  unfold decodePartial lower checkedSites
  simp only [List.all_cons, List.all_nil, agrees,
    slice_frame_before partialOverride text 451 replacement (by decide),
    slice_frame_before partialIntern text 451 replacement (by decide),
    slice_frame_before partialLoop text 451 replacement (by decide)]
  rfl

/-- Replacing the derivative of Eps by Eps at either unobserved call site
would disagree on a one-scalar subject. This asserts the text-check
boundary and the modeled discriminator, without assuming Rust execution. -/
theorem unchanged_model_on_helper_mutations (derivative partialText : List String)
    (expr : RustAstAdapter.Expr) (cap d : Nat) (samples : Samples) (subject : List Scalar) (c : Scalar) :
    derivativeFromSource (derivative.set 46 "            RegKind::Null | RegKind::Eps => Self::eps(),")
      expr cap d samples subject = derivativeFromSource derivative expr cap d samples subject ∧
    partialFromSource (partialText.set 451 "        RegKind::Null | RegKind::Eps => RawForm::singleton(Reg::eps()),")
      expr cap d samples subject = partialFromSource partialText expr cap d samples subject ∧
    nullable (derive c .eps) = false ∧ nullable .eps = true ∧
    (RustLinearForm.step c [.eps]).isEmpty = true ∧
      (RustLinearForm.canonical [.eps]).any nullable = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [derivativeFromSource, derivativeFromSource, derivative_helper_unobserved]
  · rw [partialFromSource, partialFromSource, partial_helper_unobserved]
  · simp [derive, deriveWith, nullable]
  · simp [nullable]
  · simp [RustLinearForm.step, RustLinearForm.rawPartial, RustLinearForm.canonical]
  · simp [RustLinearForm.canonical, nullable]

end RegexRel.MatchRelG3ResidualBoundary
