module

public import RegexRel.MatchRelD4Exact
public import RegexRel.MatchRelD1Updates

@[expose] public section

namespace RegexRel.MatchRelD4Controls

open RustResidualAlgebra
open RustAstAdapter (Expr)
open MatchOrient
open MatchRelD4Exact (routeProfile)
open RustPublicMembership (Implementation)

def letterA : Scalar := ⟨97, by decide⟩
def letterB : Scalar := ⟨98, by decide⟩
def letterAtom : Reg := .atom [⟨97, 97⟩]

def nonemptyLeft : Reg := .concat [.star letterAtom, letterAtom]
def nonemptyRight : Reg := .concat [letterAtom, .star letterAtom]

/-- The normal-form interner retains two IDs for A*·A and A·A*, even
though both identify exactly the same language. -/
theorem equal_language_distinct_ids :
    nonemptyLeft.Normal ∧ nonemptyRight.Normal ∧ nonemptyLeft.denote = nonemptyRight.denote ∧
    nonemptyLeft.orderKey ≠ nonemptyRight.orderKey ∧
    RustResidualMatch.intern [nonemptyLeft] nonemptyRight 2 = some (1, [nonemptyLeft, nonemptyRight]) := by
  have atom : letterAtom.Normal := Reg.Normal.atom (by simp)
  have star : (.star letterAtom : Reg).Normal := Reg.Normal.star atom (by trivial)
  have neq : nonemptyLeft ≠ nonemptyRight := by simp [nonemptyLeft, nonemptyRight, letterAtom]
  refine ⟨?_, ?_, ?_, fun same => neq (RustResidualCache.key_injective same), ?_⟩
  · refine .concat (by decide) ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · exact star
      · exact atom
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl <;> trivial
  · refine .concat (by decide) ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · exact atom
      · exact star
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl <;> trivial
  · simpa [nonemptyLeft, nonemptyRight, Reg.denote, PublicAst.concatLanguages] using
      (Language.mul_self_kstar_comm letterAtom.denote)
  · exact MatchRelD1Updates.intern_fresh (by simp [Ne.symm neq]) (by decide)

def ab : Expr := .concat [.literal letterA ⟨0, 1⟩, .literal letterB ⟨1, 2⟩] ⟨0, 2⟩
theorem derivativeSelected : (Implementation.derivative : Implementation) ≠ .nfa := by intro h; cases h
def twoSlots : Limits := ⟨2, 1, fun _ => 0⟩

open RustResidualMatch (brzozowski)
open RustResidualFrontier (derive deriveWith nullable concatDerivative)

def letterC : Scalar := ⟨99, by decide⟩
def secondAtom : Reg := .atom [⟨98, 98⟩]

private theorem run_a : brzozowski.step (.concat [letterAtom, secondAtom]) letterA = secondAtom := by
  simp [brzozowski, derive, deriveWith, concatDerivative, nullable, letterAtom, secondAtom,
    Reg.label, Interval.contains, letterA, Reg.mkConcat, Reg.flattenConcat]

private theorem run_c : brzozowski.step secondAtom letterC = .null := by
  simp [brzozowski, derive, deriveWith, secondAtom, Reg.label, Interval.contains, letterC]

private theorem run_reverse_c : brzozowski.step (.concat [secondAtom, letterAtom]) letterC = .null := by
  simp [brzozowski, derive, deriveWith, concatDerivative, nullable, letterAtom, secondAtom,
    Reg.label, Interval.contains, letterC, Reg.mkConcat, Reg.flattenConcat]

private theorem forward_attempted :
    MatchRelE2.attempted brzozowski (.concat [letterAtom, secondAtom]) [letterA, letterC] =
      [letterA, letterC] := by
  simp only [MatchRelE2.attempted, run_a, run_c]
  simp [brzozowski, secondAtom]

private theorem reverse_attempted :
    MatchRelE2.attempted brzozowski (.concat [secondAtom, letterAtom]) [letterC, letterA] =
      [letterC] := by
  simp only [MatchRelE2.attempted, run_reverse_c]
  simp [brzozowski]

private theorem reverse_input :
    RustPublicParsedMatch.sourceWord (send .reversed "ac") = [letterC, letterA] := by
  rw [show send .reversed "ac" = flipText "ac" from rfl, flip_word]
  rfl

/-- On input ac, ab has route keys ab,b,Null in forward mode but ba,Null
in reversed mode. The same cap of two admits the reversed route only. -/
theorem orientation_changes_capacity :
    let f := routeProfile .derivative derivativeSelected .forward ab "ac"
    let r := routeProfile .derivative derivativeSelected .reversed ab "ac"
    f.need = 3 ∧ f.attempts = 2 ∧ r.need = 2 ∧ r.attempts = 1 ∧
      ¬ MatchRelD4Exact.Fits f twoSlots ∧ MatchRelD4Exact.Fits r twoSlots := by
  have ef : routeProfile .derivative derivativeSelected .forward ab "ac" = ⟨3, 2⟩ := by
    have lower : Reg.fromExpr (orient .forward ab) = .concat [letterAtom, secondAtom] := by
      simp [orient, backwards, ab, Reg.fromExpr, Reg.mkAtom, Reg.mkConcat, Reg.flattenConcat,
        letterA, letterB, letterAtom, secondAtom]
    have input : RustPublicParsedMatch.sourceWord (send .forward "ac") = [letterA, letterC] := rfl
    rw [routeProfile, lower, input]
    simp only [MatchRelE3.residualProfile, MatchRelE2.idealKeys, forward_attempted,
      RustResidualMatch.prefixes, run_a, run_c, MatchRelE3.Profile.mk.injEq, List.length_cons,
      List.length_nil, List.toFinset_cons, List.toFinset_nil]
    simp [secondAtom, Finset.card_insert_of_notMem]
  have er : routeProfile .derivative derivativeSelected .reversed ab "ac" = ⟨2, 1⟩ := by
    have lower : Reg.fromExpr (orient .reversed ab) = .concat [secondAtom, letterAtom] := by
      simp [orient, backwards, ab, RustOrientation.SourceReversal.reverseExpr,
        RustOrientation.SourceReversal.reverseChildren, Reg.fromExpr, Reg.mkAtom,
        Reg.mkConcat, Reg.flattenConcat, letterA, letterB, letterAtom, secondAtom]
    rw [routeProfile, lower, reverse_input]
    simp [MatchRelE3.residualProfile, MatchRelE2.idealKeys, reverse_attempted,
      RustResidualMatch.prefixes, run_reverse_c]
  dsimp only
  rw [ef, er]
  simp [MatchRelD4Exact.Fits, twoSlots]

end RegexRel.MatchRelD4Controls
