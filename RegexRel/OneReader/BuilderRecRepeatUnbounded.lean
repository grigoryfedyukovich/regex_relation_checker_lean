import RegexRel.OneReader.BuilderRecRepeatFinish
import RegexRel.OneReader.BuilderRecRepeatRequiredModel
import RegexRel.OneReader.BuilderRecRepeatPrefix

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderBoundedRepeat
open EscapeLiteral (Within)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem finish_model {img r child build encode eligible body lo prior out s}
    (cap : gate img = true) (fit : WordFit r)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (inv : reqInv s (encode body) (builderVal prior.output.states) lo none lo
      prior.output.start prior.output.accept (trackedVal prior.lastRequired))
    (h : RustNfaBuilderUnboundedRepeat.finish build r body prior = some out) :
    Within (repeatWorld img child) repeatCode 10 7 s (repeatPost (builderVal out.states) out.start out.accept) := by
  cases ha : allocate r prior.output.states with
  | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha] at h
  | some alloc =>
    obtain ⟨joint,fresh⟩ := alloc
    have word := (alloc_result ha).2.2
    have allocated := alloc_success (gateState cap) fit ha
    cases hlast : prior.lastRequired with
    | some last =>
      cases h1 : appendEpsilon r fresh prior.output.accept joint with
      | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,h1] at h
      | some exited =>
        cases h2 : appendEpsilon r exited last.exit last.entry with
        | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,h1,h2] at h
        | some final =>
          have output : (⟨final,prior.output.start,joint⟩ : Nfa) = out := by
            simpa [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,h1,h2] using h
          subst out
          have wire1 := epsilon_success (gateEpsilon cap) fit word h1
          have word1 := (epsilon_effect h1).choose_spec.2.2.2.1.trans_le word
          have wire2 := epsilon_success (gateEpsilon cap) fit word1 h2
          refine finishPrefix inv allocated (fun t ready => Within.widen (by decide : 5 ≤ 8) ?_)
          exact finishSome (by simpa [hlast,trackedVal] using ready) wire1 wire2
    | none =>
      cases hc : build r fresh body with
      | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,hc] at h
      | some frag =>
        obtain ⟨ran,childWord⟩ := link fresh body frag bodyOk hc
        cases h1 : appendEpsilon r frag.states prior.output.accept joint with
        | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,hc,h1] at h
        | some skipped =>
          cases h2 : appendEpsilon r skipped prior.output.accept frag.start with
          | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,hc,h1,h2] at h
          | some entered =>
            cases h3 : appendEpsilon r entered frag.accept joint with
            | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,hc,h1,h2,h3] at h
            | some exited =>
              cases h4 : appendEpsilon r exited frag.accept frag.start with
              | none => simp [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,hc,h1,h2,h3,h4] at h
              | some final =>
                have output : (⟨final,prior.output.start,joint⟩ : Nfa) = out := by
                  simpa [RustNfaBuilderUnboundedRepeat.finish,ha,hlast,hc,h1,h2,h3,h4] using h
                subst out
                have wire1 := epsilon_success (gateEpsilon cap) fit childWord h1
                have word1 := (epsilon_effect h1).choose_spec.2.2.2.1.trans_le childWord
                have wire2 := epsilon_success (gateEpsilon cap) fit word1 h2
                have word2 := (epsilon_effect h2).choose_spec.2.2.2.1.trans_le word1
                have wire3 := epsilon_success (gateEpsilon cap) fit word2 h3
                have word3 := (epsilon_effect h3).choose_spec.2.2.2.1.trans_le word2
                have wire4 := epsilon_success (gateEpsilon cap) fit word3 h4
                refine finishPrefix inv allocated (fun t ready => ?_)
                exact finishNone (by simpa [hlast,trackedVal] using ready) ran wire1 wire2 wire3 wire4

theorem unboundedWithin {img r child build encode eligible arena body lo out}
    (cap : gate img = true) (fit : WordFit r) (loFit : lo < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (h : RustNfaBuilderUnboundedRepeat.unboundedRepeat build r arena body lo = some out) :
    Within (repeatWorld img child) repeatCode (5*lo+15) 0
      (repeatFrame (builderVal arena) (encode body) lo none)
      (repeatPost (builderVal out.states) out.start out.accept) := by
  cases he : RustNfaBuilderAtoms.build r arena .epsilon with
  | none => simp [RustNfaBuilderUnboundedRepeat.unboundedRepeat,he] at h
  | some initial =>
    cases hr : requiredTracked build r body lo initial none with
    | none => simp [RustNfaBuilderUnboundedRepeat.unboundedRepeat,he,hr] at h
    | some mandatory =>
      have tail : RustNfaBuilderUnboundedRepeat.finish build r body mandatory = some out := by
        simpa [RustNfaBuilderUnboundedRepeat.unboundedRepeat,he,hr] using h
      have ini := empty_success (gateEmpty cap) fit he
      rw [show 5*lo+15 = (10+5*lo+2)+3 by omega]
      exact requiredPrefix loFit ini (fun s init =>
        requiredLoop_model cap fit loFit link bodyOk lo 0 s initial none (by omega) init hr
          (fun t inv => finish_model cap fit link bodyOk inv tail))

theorem unbounded_model {img r child build encode eligible arena body lo out fuel}
    (cap : repeatGate img = true) (fit : WordFit r) (loFit : lo < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (h : RustNfaBuilderUnboundedRepeat.unboundedRepeat build r arena body lo = some out)
    (budget : 5*lo+15 ≤ fuel) :
    runRepeat img child fuel (builderVal arena) (encode body) lo none = some (nfaVal out) := by
  obtain ⟨ok,bodyRead⟩ := Bool.and_eq_true_iff.mp cap
  obtain ⟨t,⟨result,owner⟩,ran⟩ := unboundedWithin ok fit loFit link bodyOk h
  have ran' := run_add_fuel ran (fuel-(5*lo+15))
  rw [show 5*lo+15+(fuel-(5*lo+15))=fuel by omega] at ran'
  unfold runRepeat
  rw [cap,repeatLowered bodyRead]
  simp [guard,ran',result,owner,nfaVal]

end RegexRel.OneReader.BuilderRecRepeat
