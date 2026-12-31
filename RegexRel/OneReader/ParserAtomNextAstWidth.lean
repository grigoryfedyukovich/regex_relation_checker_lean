import RegexRel.OneReader.ParserAtomNextSccClosed

namespace RegexRel.OneReader.ParserGroup
open RustParserStream
open RustParserRecursive (Parsed Sequence atom concatenating alternatives alternating leafNode concatNode altNode)
open RustAstAdapter (Expr Span)
open RegexSourceLanguage (Policy)
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

/-- The only cardinality the top-level anchor validator converts into a
machine word is the root Concat's vector length. This bound records that
vector's number of pieces, independently of byte memory or allocation. -/
def rootConcatWidth (limit : Nat) : Expr → Prop
  | .concat xs _ => xs.length ≤ limit
  | _ => True

theorem rootConcatWidth_span (limit : Nat) (x : Expr) (sp : Span) :
    rootConcatWidth limit (x.withSpan sp) ↔ rootConcatWidth limit x := by
  cases x <;> rfl

theorem leafRootConcatWidth (p : Policy) (input : String) (pos : Nat) (ch : Char) (x : Parsed)
    (parsed : leafNode p input pos ch = .ok x) : rootConcatWidth input.toList.length x.expr := by
  unfold leafNode at parsed
  split at parsed
  · unfold RustParserRecursive.classNode at parsed
    split at parsed
    · contradiction
    · obtain rfl := (Except.ok.inj parsed).symm
      trivial
  · obtain rfl := (Except.ok.inj parsed).symm
    trivial
  · unfold RustParserRecursive.escapeNode at parsed
    split at parsed
    · contradiction
    · obtain rfl := (Except.ok.inj parsed).symm
      trivial
    · obtain rfl := (Except.ok.inj parsed).symm
      trivial
  · obtain rfl := (Except.ok.inj parsed).symm
    trivial
  · obtain rfl := (Except.ok.inj parsed).symm
    trivial
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · split at parsed
    · obtain rfl := (Except.ok.inj parsed).symm
      trivial
    · contradiction

theorem repeatRootConcatWidth (p : Policy) (input : String) (body out : Expr)
    (pos stop : Nat) (prior : rootConcatWidth input.toList.length body)
    (parsed : RustParserRepeat.parseRepeat p input body pos = .ok (out,stop)) :
    rootConcatWidth input.toList.length out ∧ pos ≤ stop := by
  rcases RustParserRepeat.parse_repeat_contract p input body pos out stop parsed with
    ⟨none,rfl,rfl⟩ | ⟨b,bounds,_,rfl,rfl,_,_,_⟩
  · exact ⟨prior,le_rfl⟩
  · have prog := RustParserRepeat.quantifier_progress p input pos b bounds
    exact ⟨by simp [RustParserRepeat.repeated,rootConcatWidth],prog.1.le⟩

theorem concatNodeRootWidth (input : String) (pos stop : Nat) (xs : List Expr)
    (size : xs.length ≤ input.toList.length)
    (children : ∀ x ∈ xs, rootConcatWidth input.toList.length x) :
    rootConcatWidth input.toList.length (concatNode input pos stop xs) := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    cases xs with
    | nil => simpa [concatNode] using children x (by simp)
    | cons y ys => simpa [concatNode,rootConcatWidth] using size

/-- The recursive source parser never creates an over-wide root Concat.
Its sequence collector records at most one expression per consumed scalar,
and grouping and no-quantifier returns preserve existing root widths. -/
theorem phasesRootConcatWidth (p : Policy) (input : String) (fuel : Nat) :
    (∀ pos x, atom p input fuel pos = .ok x → rootConcatWidth input.toList.length x.expr) ∧
    (∀ pos seq, pos ≤ input.toList.length → concatenating p input fuel pos = .ok seq →
      seq.expressions.length ≤ seq.next - pos ∧
        ∀ x ∈ seq.expressions, rootConcatWidth input.toList.length x) ∧
    (∀ pos x, pos ≤ input.toList.length → alternating p input fuel pos = .ok x →
      rootConcatWidth input.toList.length x.expr) := by
  induction fuel with
  | zero => simp [atom,concatenating,alternating]
  | succ fuel ih =>
    obtain ⟨atomWidth,concatWidth,altWidth⟩ := ih
    have progress := RustParserRecursive.phases_progress p input fuel
    refine ⟨?_,?_,?_⟩
    · intro pos x accepted
      rw [atom] at accepted
      split at accepted
      · contradiction
      next found =>
        obtain ⟨entry,read,_⟩ := Option.map_eq_some_iff.mp found
        have inside : pos+1 ≤ input.toList.length := by
          have h := (bump_success input pos entry read).2.1
          omega
        split at accepted
        · contradiction
        · cases grouped : alternating p input fuel (pos+1) with
          | error reason => simp [grouped,bind,Except.bind] at accepted
          | ok inner =>
            simp only [grouped,bind,Except.bind] at accepted
            split at accepted
            · simp only [pure,Except.pure,Except.ok.injEq] at accepted
              subst x
              exact (rootConcatWidth_span _ _ _).mpr (altWidth (pos+1) inner inside grouped)
            · contradiction
      next ch _ seen => exact leafRootConcatWidth p input pos ch x accepted
    · intro pos result room accepted
      rw [concatenating] at accepted
      split at accepted
      · obtain rfl := (Except.ok.inj accepted).symm
        simp
      · cases one : atom p input fuel pos with
        | error reason => simp [one,bind,Except.bind] at accepted
        | ok first =>
          simp only [one,bind,Except.bind] at accepted
          have firstStep := progress.1 pos first one
          have firstWidth := atomWidth pos first one
          cases adjusted : RustParserRepeat.parseRepeat p input first.expr first.next with
          | error reason => simp [adjusted] at accepted
          | ok both =>
            obtain ⟨repeated,next⟩ := both
            simp only [adjusted,bind,Except.bind] at accepted
            have rWidth := repeatRootConcatWidth p input first.expr repeated first.next next firstWidth adjusted
            have nBound : next ≤ input.toList.length := by
              rcases RustParserRepeat.parse_repeat_contract p input first.expr first.next repeated next adjusted with
                ⟨_,_,same⟩ | ⟨b,bounds,_,_,rfl,_,_,_⟩
              · rw [same]; exact firstStep.2
              · exact (RustParserRepeat.quantifier_progress p input first.next b bounds).2
            cases remaining : concatenating p input fuel next with
            | error reason => simp [remaining] at accepted
            | ok later =>
              simp only [remaining,pure,Except.pure,Except.ok.injEq] at accepted
              subst result
              have ⟨laterLen,laterWidth⟩ := concatWidth next later nBound remaining
              have advance := (progress.2.1 next later nBound remaining).1
              refine ⟨?_,?_⟩
              · change later.expressions.length+1 ≤ later.next-pos
                omega
              · intro x mem
                rcases List.mem_cons.mp mem with rfl|m
                · exact rWidth.1
                · exact laterWidth x m
    · intro pos x room accepted
      rw [alternating] at accepted
      cases branch : concatenating p input fuel pos with
      | error reason => simp [branch,bind,Except.bind] at accepted
      | ok first =>
        simp only [branch,bind,Except.bind] at accepted
        have step := progress.2.1 pos first room branch
        have ⟨width,kids⟩ := concatWidth pos first room branch
        have root := concatNodeRootWidth input pos first.next first.expressions (by omega) kids
        cases finishing : alternatives p input fuel first.next with
        | error reason => simp [finishing] at accepted
        | ok later =>
          simp only [finishing,pure,Except.pure,Except.ok.injEq] at accepted
          subst x
          cases ls : later.expressions with
          | nil => simpa [altNode,ls] using root
          | cons y ys => simp [altNode,ls,rootConcatWidth]

theorem layerAltRootWidth (p : Policy) (input : String) (fuel pos : Nat) (inside : pos ≤ input.toList.length)
    (x : Parsed) (parsed : (ParserSites.layer p input fuel).alt pos = .ok x) :
    rootConcatWidth input.toList.length x.expr := by
  have actual : alternating p input fuel pos = .ok x := by
    rw [←(ParserSites.layer_eq p input fuel).2.2.2 pos,parsed]
    rfl
  exact (phasesRootConcatWidth p input fuel).2.2 pos x inside actual

end RegexRel.OneReader.ParserGroup
