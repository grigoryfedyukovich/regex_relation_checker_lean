import RegexRel.OneReader.BuilderRecRepeatOptionalModel
import RegexRel.OneReader.BuilderRecRepeatPrefix

namespace RegexRel.OneReader.BuilderRecRepeat
open BuilderRec BuilderBuildLeaf BuilderLeaves BuilderRecRepeatCapture
open RustNfaArena RustNfaBuilderPrimitives RustNfaBuilderBoundedRepeat
open EscapeLiteral (Within)
open Decimal (bound)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem optionalPrefix {img child s tree owner lo hi entry exit last fuel P}
    (inv : reqInv s tree owner lo (some hi) lo entry exit last)
    (loFit : lo < bound) (hiFit : hi < bound)
    (rest : ∀ t, optInv t tree owner lo hi lo entry exit →
      Within (repeatWorld img child) repeatCode fuel 13 t P) :
    Within (repeatWorld img child) repeatCode (fuel+3) 7 s P := by
  rcases inv with ⟨held,tr,self,eref,minv,maxv,frag,prev,iter⟩
  change s 180 = owner at held
  change s 181 = tree at tr
  let a := s.set 19 (.nat 1)
  let aa := (a.set 20 (.nat hi)).set 22 (range lo hi)
  let b := aa.set 21 (range lo hi)
  let c := b.set 23 (range lo hi)
  have h7 : advance (repeatWorld img child) repeatCode[7] s = some (11,a) := by
    simp [advance,repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
      End.next,a,maxv,optWord,repeatWorld,recWorld,tagNumber,truth]
  have h11 : advance (repeatWorld img child) repeatCode[11] a = some (12,b) := by
    have hass : assignAll (repeatWorld img child) a repeatCode[11].body = some aa := by
      simp [repeatCode,assignAll,Rhs.eval,Arg.eval,load,store,locate,walk,sub,put,Store.set,
        aa,a,minv,maxv,range,optWord]
    unfold advance; rw [hass]
    change ((repeatWorld img child).call "<std::ops::Range<usize> as IntoIterator>::into_iter"
      [range lo hi] aa).bind (fun (v,t) => some (12,t.set 21 v)) = _
    simp [repeatWorld,range,guard,loFit,hiFit,b]
  have h12 : advance (repeatWorld img child) repeatCode[12] b = some (13,c) := rfl
  have inv' : optInv c tree owner lo hi lo entry exit := by
    simp [optInv,c,b,aa,a,Store.set,builderOwner,exprOwner,held,tr,self,eref,minv,maxv,frag]
  exact Within.back rfl (by decide) h7 (Within.back rfl (by decide) h11
    (Within.back rfl (by decide) h12 (rest c inv')))

theorem boundedWithin {img r child build encode eligible arena body lo hi out}
    (cap : gate img = true) (fit : WordFit r) (loFit : lo < bound) (hiFit : hi < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (h : boundedRepeat build r arena body lo hi = some out) :
    Within (repeatWorld img child) repeatCode (5*lo+8*(hi-lo)+12) 0
      (repeatFrame (builderVal arena) (encode body) lo (some hi))
      (repeatPost (builderVal out.output.states) out.output.start out.output.accept) := by
  by_cases ok : lo ≤ hi
  · cases he : RustNfaBuilderAtoms.build r arena .epsilon with
    | none => simp [boundedRepeat,ok,he] at h
    | some initial =>
      cases hr : requiredTracked build r body lo initial none with
      | none => simp [boundedRepeat,ok,he,hr] at h
      | some mandatory =>
        cases hp : optionalLoop build r body (hi-lo) mandatory.output with
        | none => simp [boundedRepeat,ok,he,hr,hp] at h
        | some final =>
          have same : (⟨final,mandatory.lastRequired⟩ : RepeatOutput) = out := by
            simpa [boundedRepeat,ok,he,hr,hp] using h
          subst out
          have ini := empty_success (gateEmpty cap) fit he
          rw [show 5*lo+8*(hi-lo)+12 = ((8*(hi-lo)+4+3)+5*lo+2)+3 by omega]
          exact requiredPrefix loFit ini (fun s init =>
            requiredLoop_model cap fit loFit link bodyOk lo 0 s initial none (by omega) init hr
              (fun t inv => optionalPrefix inv loFit hiFit (fun q inv' =>
                optionalLoop_model cap fit hiFit link bodyOk (hi-lo) lo q mandatory.output
                  (by omega) inv' hp)))
  · simp [boundedRepeat,ok] at h

theorem bounded_model {img r child build encode eligible arena body lo hi out fuel}
    (cap : repeatGate img = true) (fit : WordFit r) (loFit : lo < bound) (hiFit : hi < bound)
    (link : ChildLink r child build encode eligible) (bodyOk : eligible body)
    (h : boundedRepeat build r arena body lo hi = some out)
    (budget : 5*lo+8*(hi-lo)+12 ≤ fuel) :
    runRepeat img child fuel (builderVal arena) (encode body) lo (some hi) = some (nfaVal out.output) := by
  obtain ⟨ok,bodyRead⟩ := Bool.and_eq_true_iff.mp cap
  obtain ⟨t,⟨result,owner⟩,ran⟩ := boundedWithin ok fit loFit hiFit link bodyOk h
  have ran' := run_add_fuel ran (fuel-(5*lo+8*(hi-lo)+12))
  rw [show 5*lo+8*(hi-lo)+12+(fuel-(5*lo+8*(hi-lo)+12))=fuel by omega] at ran'
  unfold runRepeat
  rw [cap,repeatLowered bodyRead]
  simp [guard,ran',result,owner,nfaVal]

end RegexRel.OneReader.BuilderRecRepeat
