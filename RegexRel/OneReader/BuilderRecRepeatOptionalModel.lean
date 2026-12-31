import RegexRel.OneReader.BuilderRecRepeatOptional
import RegexRel.OneReader.BuilderRecRepeatRequiredModel

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderBoundedRepeat
open EscapeLiteral (Within)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem optionalLoop_model {img r child build encode eligible body lo hi result}
    (cap : gate img = true) (fit : WordFit r) (hiFit : hi < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (remaining : Nat) (i : Nat) (s : Store) (prior : Nfa)
    (shape : i + remaining = hi)
    (inv : optInv s (encode body) (builderVal prior.states) lo hi i prior.start prior.accept)
    (h : optionalLoop build r body remaining prior = some result) :
    Within (repeatWorld img child) repeatCode (8*remaining+4) 13 s
      (repeatPost (builderVal result.states) result.start result.accept) := by
  induction remaining generalizing i s prior with
  | zero =>
    have same : prior = result := Option.some.inj h
    subst result
    have idx : i = hi := by omega
    subst i
    exact optionalDone inv hiFit
  | succ n ih =>
    cases ha : allocate r prior.states with
    | none => simp [optionalLoop,RustNfaBuilderBoundedRepeat.optionalStep,ha] at h
    | some allocation =>
      obtain ⟨joint,one⟩ := allocation
      cases hc : build r one body with
      | none => simp [optionalLoop,RustNfaBuilderBoundedRepeat.optionalStep,ha,hc] at h
      | some frag =>
        obtain ⟨ran,word⟩ := link one body frag bodyOk hc
        cases h1 : appendEpsilon r frag.states prior.accept joint with
        | none => simp [optionalLoop,RustNfaBuilderBoundedRepeat.optionalStep,ha,hc,h1] at h
        | some skipped =>
          cases h2 : appendEpsilon r skipped prior.accept frag.start with
          | none => simp [optionalLoop,RustNfaBuilderBoundedRepeat.optionalStep,ha,hc,h1,h2] at h
          | some entered =>
            cases h3 : appendEpsilon r entered frag.accept joint with
            | none => simp [optionalLoop,RustNfaBuilderBoundedRepeat.optionalStep,ha,hc,h1,h2,h3] at h
            | some linked =>
              have tail : optionalLoop build r body n ⟨linked,prior.start,joint⟩ = some result := by
                simpa [optionalLoop,RustNfaBuilderBoundedRepeat.optionalStep,ha,hc,h1,h2,h3] using h
              have alloc := alloc_success (gateState cap) fit ha
              have wire1 := epsilon_success (gateEpsilon cap) fit word h1
              have word1 := (epsilon_effect h1).choose_spec.2.2.2.1.trans_le word
              have wire2 := epsilon_success (gateEpsilon cap) fit word1 h2
              have word2 := (epsilon_effect h2).choose_spec.2.2.2.1.trans_le word1
              have wire3 := epsilon_success (gateEpsilon cap) fit word2 h3
              rw [show 8*(n+1)+4 = (8*n+4)+8 by omega]
              exact BuilderRecRepeat.optionalStep inv (by omega) hiFit alloc ran wire1 wire2 wire3
                (fun t inv' => ih (i+1) t ⟨linked,prior.start,joint⟩ (by omega) inv' tail)

end RegexRel.OneReader.BuilderRecRepeat
