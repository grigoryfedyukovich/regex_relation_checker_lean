module

public import RegexRel.RustPublicAutomata
public import RegexRel.RustResidualMatch

@[expose] public section

namespace RegexRel.RustPublicMembership

open RustAstAdapter (Expr)
open RustOrientation (Request Outcome Orientation Sound Budget OrderClaim)
open RustPublicAutomata (Sides language)
open RustPublicRoutes (Backend)
open RustResidualMatch (Stop)
open RustDerivativeSearch (Limits)

def residualOutcome (word : List Scalar) : Stop → Outcome
  | .decided true => .found word
  | .decided false => .exhausted
  | .timeout => .timeout
  | .stateLimit => .stateLimit
  | .invalidStorage => .unsupported

theorem residual_membership_semantics (source : Expr) (word : List Scalar) (stop : Stop)
    (decided : ∀ answer, stop = .decided answer → (answer = true ↔ word ∈ source.denote)) :
    Sound (Request.membership source.denote word).witnesses .originalShortlex (residualOutcome word stop) := by
  cases stop with
  | decided answer =>
    cases answer with
    | false =>
      intro found member
      cases (decided false rfl).mpr member.2
    | true =>
      have assigned : word ∈ (Request.membership source.denote word).witnesses :=
        ⟨rfl,(decided true rfl).mp rfl⟩
      refine ⟨⟨assigned,?_⟩,fun _ => ⟨assigned,?_⟩⟩
      · intro other member
        have same : other = word := member.1
        simp [same]
      · intro other member
        have same : other = word := member.1
        subst other
        exact WordOrder.refl word
  | timeout | stateLimit | invalidStorage => trivial

inductive Implementation where
  | nfa | derivative | antimirov
  deriving DecidableEq

def implementation : Backend → Implementation
  | .native .derivative => .derivative
  | .native .antimirov => .antimirov
  | _ => .nfa

def residualMatch (backend : Implementation) (limits : Limits) (source : Expr) (word : List Scalar) : Outcome :=
  match backend with
  | .nfa => .unsupported
  | .derivative =>
    residualOutcome word (RustResidualMatch.run RustResidualMatch.brzozowski limits
      (RustResidualAlgebra.Reg.fromExpr source) word).stop
  | .antimirov =>
    residualOutcome word (RustResidualMatch.run RustResidualMatch.antimirov limits
      (RustAntimirovSearch.sourceForm source) word).stop

theorem residual_match_sound (backend : Implementation) (limits : Limits) (source : Expr) (word : List Scalar) :
    Sound (Request.membership source.denote word).witnesses .originalShortlex (residualMatch backend limits source word) := by
  cases backend with
  | nfa => trivial
  | derivative => exact residual_membership_semantics _ _ _ (RustResidualMatch.source_brzozowski source limits word)
  | antimirov => exact residual_membership_semantics _ _ _ (RustResidualMatch.source_antimirov source limits word)

def orientedResidualMatch (backend : Implementation) (orientation : Orientation) (limits : Limits)
    (source : Expr) (word : List Scalar) : Outcome :=
  match orientation with
  | .forward | .auto => residualMatch backend limits source word
  | .reversed => RustOrientation.mapReversed
    (residualMatch backend limits (RustOrientation.SourceReversal.reverseExpr source) word.reverse)

theorem oriented_residual_match_sound (backend : Implementation) (orientation : Orientation) (limits : Limits)
    (source : Expr) (word : List Scalar) :
    Sound (Request.membership source.denote word).witnesses .originalShortlex
      (orientedResidualMatch backend orientation limits source word) := by
  cases orientation with
  | forward | auto => exact residual_match_sound backend limits source word
  | reversed =>
    let original := Request.membership source.denote word
    let reversed := RustOrientation.SourceReversal.reverseExpr source
    have captures : (Request.membership reversed.denote word.reverse).witnesses = original.witnesses.reverse := by
      ext candidate
      change (candidate = word.reverse ∧ word.reverse ∈ reversed.denote) ↔
        candidate.reverse = word ∧ word ∈ source.denote
      have wordEq : candidate = word.reverse ↔ candidate.reverse = word := by
        constructor
        · rintro rfl
          exact List.reverse_reverse _
        · intro same
          simpa using congrArg List.reverse same
      rw [wordEq]
      refine and_congr_right fun _ => ?_
      change word.reverse ∈ (RustOrientation.SourceReversal.reverseExpr source).denote ↔ _
      rw [RustOrientation.SourceReversal.denotes_reverse]
      exact Language.reverse_mem_reverse
    have proved := residual_match_sound backend limits reversed word.reverse
    rw [captures] at proved
    exact RustOrientation.match_witness_order source.denote word _
      (RustOrientation.reverse_preserves_shortest original.witnesses _
        (RustOrientation.weaken_order proved (by intro bad; cases bad))) .originalShortlex

def run {nfa : RustNfaArena.Nfa} (backend : Backend) (sides : Sides nfa) (source : Expr) (word : List Scalar)
    (orientation : Orientation) (residualLimits : Limits) (budget : Budget)
    (clock : Bool → Budget → RustSearchExpand.ObservationSupply)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat) (elapsed : Nat) : Outcome :=
  match implementation backend with
  | .nfa =>
    (RustOrientation.dispatch
      (RustOrientationExhaustion.matchEngine nfa sides.forward sides.reversed word clock spent cost)
      orientation budget elapsed).1.outcome
  | chosen => orientedResidualMatch chosen orientation residualLimits source word

theorem public_match_sound {nfa : RustNfaArena.Nfa}
    (backend : Backend) (sides : Sides nfa) (source : Expr) (exactLanguage : language sides = source.denote)
    (word : List Scalar) (orientation : Orientation) (residualLimits : Limits) (budget : Budget)
    (clock : Bool → Budget → RustSearchExpand.ObservationSupply)
    (spent : Bool → Budget → Nat) (cost : Bool → Budget → Nat → Nat → Nat) (elapsed : Nat) :
    Sound (Request.membership source.denote word).witnesses .originalShortlex
      (run backend sides source word orientation residualLimits budget clock spent cost elapsed) := by
  unfold run
  cases chosen : implementation backend with
  | nfa =>
    rw [← exactLanguage]
    exact (RustPublicAutomata.unary_public_contract nfa sides word clock spent cost orientation budget elapsed).2
  | derivative => exact oriented_residual_match_sound .derivative orientation residualLimits source word
  | antimirov => exact oriented_residual_match_sound .antimirov orientation residualLimits source word

theorem abstraction_uses_default_nfa (inner : RustPublicRoutes.Engine) :
    implementation (.abstraction inner) = .nfa := rfl

end RegexRel.RustPublicMembership
