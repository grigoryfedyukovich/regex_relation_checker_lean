module

public import RegexRel.SourceMatch.BuildOrder
public import RegexRel.MatchRelC1NfaResourceControls
public import RegexRel.MatchRelC2TreePatternControls

/-!
# Builder failure boundaries and shape checks

Control graphs distinguish endpoint order and edge order, including
the disconnected empty union and the reuse of the last required body.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Build.Controls

open RustNfaArena (Resources edgeCount)
open RustAstAdapter (Expr zeroSpan emptySet)
open RustNfaBuilderPrimitives (blank)
open RustNfaBuilderAtoms (literalLabel)
open RustNfaBuilderAtoms.Controls (letter)
open MatchRelC1NfaResource (layout_mono exact_request_le_ceiling)
open MatchRelC1NfaResource.Controls (boundaryJob boundaryExpr boundary_layout_rejected)
open MatchRelC2TreePatternControls (nested nested_counts nested_room)
open MatchRelA3Charset

def pair : Resources := ⟨2, 1, 2⟩
def atom : Expr := .literal letter zeroSpan

theorem disconnected_union :
    fromExpr witness pair (.alt [] zeroSpan) = some ⟨[blank, blank], 0, 1⟩ ∧
    fromExpr witness pair (.concat [] zeroSpan) = some ⟨[⟨[1], []⟩, blank], 0, 1⟩ := by
  constructor <;> decide +kernel

theorem class_paths :
    fromExpr witness pair (.charSet emptySet zeroSpan) = some ⟨[blank, blank], 0, 1⟩ ∧
    fromExpr witness pair (.charSet (literalLabel letter) zeroSpan) =
      some ⟨[⟨[], [⟨literalLabel letter, 1⟩]⟩, blank], 0, 1⟩ := by
  constructor <;> decide +kernel

theorem empty_precedes_index :
    insertTransition #[] 0 1 emptySet = some #[] ∧
    insertTransition #[] 0 1 (literalLabel letter) = none := by
  exact ⟨rfl, rfl⟩

theorem bad_vector_id :
    replay [.state 2, .state 0] = none ∧
    replay [.epsilon 1 0, .state 0] = none := by
  exact ⟨rfl, rfl⟩

theorem bad_box :
    pinnedSingleton.run pinnedInterval intervalBox id none letter letter = .error .allocation ∧
    pinnedSingleton.run pinnedInterval intervalBox id (some 0) letter letter = .error .nullAddress ∧
    pinnedSingleton.run pinnedInterval intervalBox id (some 1) letter letter = .error .misaligned := by
  exact ⟨rfl, rfl, rfl⟩

theorem star_order :
    fromExpr witness ⟨5, 6, 5⟩ (.repeat atom 0 none zeroSpan) =
      some ⟨[⟨[1], []⟩, ⟨[2, 3], []⟩, blank, ⟨[], [⟨literalLabel letter, 4⟩]⟩,
        ⟨[2, 3], []⟩], 0, 2⟩ := by
  decide +kernel

theorem plus_reuses_body :
    fromExpr witness ⟨5, 5, 5⟩ (.repeat atom 1 none zeroSpan) =
      some ⟨[⟨[1], []⟩, ⟨[2], []⟩, ⟨[], [⟨literalLabel letter, 3⟩]⟩,
        ⟨[4, 2], []⟩, blank], 0, 4⟩ := by
  decide +kernel

theorem nested_shape :
    ∃ g, fromExpr witness ⟨60, 120, 60⟩ nested = some g ∧
      g.states.length = 33 ∧ edgeCount g.states = 39 := by
  have accepted : RustNfaCompile.SourceAdmissible 60 nested := by
    simp [RustNfaCompile.SourceAdmissible, nested, RustNfaCompile.Controls.literalA,
      RustNfaCompile.plan, RustNfaCompile.plans]
  obtain ⟨g, built⟩ := (MatchArena.compile_iff _ _).mpr ⟨accepted, nested_room⟩
  obtain ⟨_, states, edges⟩ := MatchArena.built built
  exact ⟨g, (fromExpr_eq ..).trans built, states.trans nested_counts.2.2.1,
    edges.trans nested_counts.2.2.2⟩

/-- A slot check can succeed while the physical plan fails. This
is outside the qualified domain, with no Rust verdict inferred. -/
theorem layout_boundary :
    MatchArena.Room boundaryJob.rs boundaryExpr.expr ∧ ¬ Space boundaryJob.rs boundaryExpr := by
  refine ⟨boundary_layout_rejected.1, fun enough => boundary_layout_rejected.2.2 ?_⟩
  exact layout_mono (exact_request_le_ceiling ..) enough.2.stateGrowth

theorem max_endpoint :
    RangeSafe (2^64 - 2) (2^64 - 1) ∧ ¬ RangeSafe 0 (2^64) := by
  exact ⟨range_safe (by decide) (by decide), fun impossible =>
    (Nat.lt_irrefl _) impossible.2.1⟩

end RegexRel.SourceMatch.Build.Controls
