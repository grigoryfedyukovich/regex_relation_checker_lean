module

public import RegexRel.MatchRelC1NfaResource

@[expose] public section

namespace RegexRel.MatchRelC1NfaResource.Controls

open MatchConfig (Job Checked Sized request)
open MatchRelC1ReverseSeed (stateBytes)
open RustNfaCompile (stateCost edgeCost)

def stateLimit : Nat := 192153584101141162

theorem exact_state_capacity_boundary (count : Nat) :
    FitsLayout stateBytes count ↔ count ≤ stateLimit := by
  change 48 * count < 2^63 ↔ count ≤ 192153584101141162
  omega

def repeatLimit : Nat := 96076792050570581

def boundaryJob : Job :=
  ⟨⟨192153584101141164, 192153584101141163, 2^64 - 1⟩,
    MatchConfig.bare, {maxRepeat := some repeatLimit}, "a{96076792050570581}", "",
    .never, false, false⟩

def boundaryConfig : Checked :=
  ⟨{RegexConfig.defaults with maxRepeat := repeatLimit}, by
    unfold RegexConfig.ValidConfig RegexConfig.defaults repeatLimit
    decide⟩

theorem boundaryConfig_resolves :
    MatchConfig.check boundaryJob.rs.wordMax boundaryJob.files boundaryJob.flags = .ok boundaryConfig := by
  apply (MatchConfig.check_ok ..).mpr
  rfl

theorem boundaryConfig_sized : Sized boundaryJob.rs.wordMax boundaryConfig.val := by
  unfold Sized boundaryJob boundaryConfig RegexConfig.defaults repeatLimit
  decide

def boundaryParse :=
  ParserSites.parse (request boundaryJob boundaryConfig).policy boundaryJob.pattern

def boundaryExpr : RustParserRecursive.Parsed :=
  ⟨.repeat (.literal RustNfaBuilderAtoms.Controls.letter ⟨0, 1⟩)
    repeatLimit (some repeatLimit) ⟨0, 20⟩, 20⟩

theorem boundaryParsed : boundaryParse = .ok boundaryExpr := by
  unfold boundaryParse ParserSites.parse
  have whole : ParserSites.whole (request boundaryJob boundaryConfig).policy boundaryJob.pattern =
      .ok boundaryExpr := by rfl
  rw [whole]
  change ParserSites.anchor boundaryExpr = .ok boundaryExpr
  apply (ParserSites.anchor_good _).mpr
  simp [boundaryExpr, RustParserAnchors.Admitted, RustParserAnchors.AnchorFree,
    RustSourceCandidates.subexprs, RustParserAnchors.isAnchor]

theorem boundaryCosts :
    stateCost boundaryJob.rs.wordMax boundaryExpr.expr = 192153584101141164 ∧
    edgeCost boundaryJob.rs.wordMax boundaryExpr.expr = 192153584101141163 := by
  decide +kernel

/-- This accepted, configured repeat fits the abstract slots exactly. Its
State payload fits unsigned arithmetic, but cannot be a signed Vec layout. -/
theorem boundary_layout_rejected :
    MatchArena.Room boundaryJob.rs boundaryExpr.expr ∧
    FitsWord (stateBytes * stateCost boundaryJob.rs.wordMax boundaryExpr.expr) ∧
    ¬ FitsLayout stateBytes (stateCost boundaryJob.rs.wordMax boundaryExpr.expr) := by
  rcases boundaryCosts with ⟨states, edges⟩
  unfold MatchArena.Room
  rw [states, edges, exact_state_capacity_boundary]
  unfold FitsWord stateBytes boundaryJob stateLimit
  decide

/-- One more State fits an exact request, and doubling stays representable
as usize. The doubled State allocation size exceeds the signed byte limit. -/
theorem geometric_growth_boundary :
    FitsLayout stateBytes (2^57 + 1) ∧ FitsWord (stateBytes * (2 * 2^57)) ∧
    ¬ FitsLayout stateBytes (2 * 2^57) := by
  unfold FitsLayout FitsWord stateBytes
  decide

end RegexRel.MatchRelC1NfaResource.Controls
