import RegexRel.OneReader.BuilderRecRepeatRequired

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderBoundedRepeat
open RustAstAdapter (Expr)
open RustNfaBuilderLists (Builder)
open EscapeLiteral (Within)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def trackedVal (last : Option RustNfaBuilderBoundedRepeat.Fragment) : Option (Nat × Nat) := last.map fun f => (f.entry,f.exit)

/-- Required copies of arbitrary count, with cursor and last-required fragment
linked directly to the old tracked repetition model. -/
theorem requiredLoop_model {img r child build encode eligible body lo hi result fuel P}
    (cap : gate img = true) (fit : WordFit r) (loFit : lo < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (remaining : Nat) (i : Nat) (s : Store) (prior : Nfa) (last : Option RustNfaBuilderBoundedRepeat.Fragment)
    (shape : i + remaining = lo)
    (inv : reqInv s (encode body) (builderVal prior.states) lo hi i prior.start prior.accept (trackedVal last))
    (h : requiredTracked build r body remaining prior last = some result)
    (rest : ∀ t, reqInv t (encode body) (builderVal result.output.states) lo hi lo
      result.output.start result.output.accept (trackedVal result.lastRequired) →
      Within (repeatWorld img child) repeatCode fuel 7 t P) :
    Within (repeatWorld img child) repeatCode (fuel+5*remaining+2) 3 s P := by
  induction remaining generalizing i s prior last with
  | zero =>
    have same : (⟨prior,last⟩ : RepeatOutput) = result := Option.some.inj h
    subst result
    have idx : i = lo := by omega
    subst i
    exact requiredDone inv loFit rest
  | succ n ih =>
    cases hc : build r prior.states body with
    | none => simp [requiredTracked,hc] at h
    | some frag =>
      obtain ⟨ran,word⟩ := link prior.states body frag bodyOk hc
      cases he : appendEpsilon r frag.states prior.accept frag.start with
      | none => simp [requiredTracked,hc,he] at h
      | some linked =>
        have tail : requiredTracked build r body n ⟨linked,prior.start,frag.accept⟩
            (some ⟨frag.start,frag.accept⟩) = some result := by simpa [requiredTracked,hc,he] using h
        have wired := epsilon_success (gateEpsilon cap) fit word he
        rw [show fuel+5*(n+1)+2 = (fuel+5*n+2)+5 by omega]
        exact requiredStep inv (by omega) loFit ran wired
          (fun t inv' => ih (i+1) t ⟨linked,prior.start,frag.accept⟩ (some ⟨frag.start,frag.accept⟩)
             (by omega) inv' tail)

end RegexRel.OneReader.BuilderRecRepeat
