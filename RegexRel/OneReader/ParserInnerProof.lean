import RegexRel.OneReader.ParserInnerTrail
import RegexRel.OneReader.ParserInnerAnchor

namespace RegexRel.OneReader.ParserOuter

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

abbrev Observation := Val × Val × Val × Val

/-- The independently stated value result of this wrapper. Only its two
first-party recursive/validation child services remain abstract. The
observed owner and dropped values are part of the result. -/
def expectedInner (img : Array String) (alt : AltCall) (anchor : AnchorCall)
    (text : String) (cfg : Val) : Option Observation :=
  match alt (initialOwner text cfg) with
  | some (.node "Err" [err],next) => some (errVal err,next,.released,.released)
  | some (.node "Ok" [expr],next) =>
      match peekValue img next with
      | some (.node "Some" [.node "" [.nat off,.char ch]]) =>
        if off+ch.utf8Size < 2^64 then
          some (errVal (unexpectedError off ch),next,expr,.released)
        else none
      | some (.node "None" []) =>
        match anchor expr with
        | some (.node "Ok" [_]) => some (okVal expr,next,.released,.released)
        | some (.node "Err" [err]) => some (errVal err,next,expr,.released)
        | _ => none
      | _ => none
  | _ => none

theorem runFromReturns {img : Array String} {alt : AltCall} {anchor : AnchorCall}
    {text : String} {cfg : Val} {answer : Observation}
    (ok : innerGate img = true)
    (proof : Returns (innerWorld img alt anchor) innerCode 0 (frame text cfg)
      (fun t => observed t = answer)) :
    ∃ fuel, ∀ extra, runInner img (fuel+extra) alt anchor text cfg = some answer := by
  obtain ⟨fuel,t,post,ran⟩ := proof
  exact ⟨fuel,fun extra => by simp [runInner,ok,ran extra,post]⟩

/-- A complete branch specification. In the success case the output is
exactly the child expression, and on every refusal the correct owners are
dropped. No callback can determine the wrapper's own trailing-input result. -/
theorem inner_branches {img : Array String} (ok : innerGate img = true)
    (text : String) (cfg : Val) (alt : AltCall) (anchor : AnchorCall)
    (next value : Val) (success : Bool)
    (called : alt (initialOwner text cfg) = some (altResult success value,next)) :
    (success = false → ∃ fuel, ∀ k, runInner img (fuel+k) alt anchor text cfg =
      some (errVal value,next,.released,.released)) ∧
    (success = true → ∀ off ch, peekValue img next =
      some (.node "Some" [.node "" [.nat off,.char ch]]) →
      off+ch.utf8Size < 2^64 → ∃ fuel, ∀ k, runInner img (fuel+k) alt anchor text cfg =
      some (errVal (unexpectedError off ch),next,value,.released)) ∧
    (success = true → peekValue img next = some (.node "None" []) →
      ∀ accepted av, anchor value = some (altResult accepted av) →
      ∃ fuel, ∀ k, runInner img (fuel+k) alt anchor text cfg =
        some (if accepted then okVal value else errVal av,next,
          if accepted then .released else value,.released)) := by
  have gates := ok
  simp only [innerGate,Bool.and_eq_true] at gates
  obtain ⟨⟨⟨⟨⟨_,newOK⟩,_⟩,spanOK⟩,errOK⟩,syntaxOK⟩ := gates
  refine ⟨?_,?_,?_⟩
  · intro denied
    subst success
    exact runFromReturns ok (alt_refused newOK called)
  · intro accepted off ch peek safe
    subst success
    apply runFromReturns ok
    exact alt_success_prefix (hit := some (.node "" [.nat off,.char ch])) newOK called peek
      (trailing_refused spanOK errOK syntaxOK safe)
  · intro accepted peek acceptedAnchor av calledAnchor
    subst success
    apply runFromReturns ok
    exact alt_success_prefix (hit := none) newOK called peek (anchorReturns calledAnchor)

/-- Whole-body theorem for every representable success or diagnostic.
The child services are explicit and must be discharged by their own
compiled-body theorems before a public release link. -/
theorem inner_exact {img : Array String} (ok : innerGate img = true)
    (text : String) (cfg : Val) (alt : AltCall) (anchor : AnchorCall)
    (answer : Observation) (h : expectedInner img alt anchor text cfg = some answer) :
    ∃ fuel, ∀ k, runInner img (fuel+k) alt anchor text cfg = some answer := by
  unfold expectedInner at h
  split at h
  · rename_i err next ha
    have he : (errVal err,next,.released,.released) = answer := Option.some.inj h
    subst answer
    exact (inner_branches ok text cfg alt anchor next err false ha).1 rfl
  · rename_i expr next ha
    split at h
    · rename_i off ch hp
      split at h
      · rename_i safe
        have he : (errVal (unexpectedError off ch),next,expr,.released) = answer := Option.some.inj h
        subst answer
        exact (inner_branches ok text cfg alt anchor next expr true ha).2.1 rfl off ch hp safe
      · contradiction
    · rename_i hp
      split at h
      · rename_i value hc
        have he : (okVal expr,next,.released,.released) = answer := Option.some.inj h
        subst answer
        exact (inner_branches ok text cfg alt anchor next expr true ha).2.2 rfl hp true value hc
      · rename_i err hc
        have he : (errVal err,next,expr,.released) = answer := Option.some.inj h
        subst answer
        exact (inner_branches ok text cfg alt anchor next expr true ha).2.2 rfl hp false err hc
      · contradiction
    · contradiction
  · contradiction

end RegexRel.OneReader.ParserOuter
