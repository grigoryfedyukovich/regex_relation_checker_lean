import RegexRel.OneReader.RefusalFitPackets
import RegexRel.OneReader.MatchMetadataRefusalCalls

namespace RegexRel.OneReader.RefusalFit

open ClosedRegistry ValueMemory MatchSizeBuilderCalls ParserOuter
open MatchRelA4BaseReport (Runtime Value)
open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem guarded {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  by_contra off
  simp [guard,off] at h

theorem decode_error_sound {x : Val} {e : FrontendError}
    (decoded : decodeFrontendError x = some e) : x = UnsupportedReport.failureValue e := by
  unfold decodeFrontendError at decoded
  split at decoded
  · rename_i kind msg first last hint hit
    simp only [Bind.bind,Option.bind_eq_some_iff] at decoded
    obtain ⟨k,kRead,h,hRead,result⟩ := decoded
    cases Option.some.inj result
    unfold decodeErrorKind at kRead
    split at kRead <;> try contradiction
    all_goals
      cases Option.some.inj kRead
      unfold decodeErrorHint at hRead
      split at hRead <;> try contradiction
      all_goals cases Option.some.inj hRead; rfl
  · contradiction

theorem decode_kind_sound {x : Val} {k : BuilderErrorMessage.Kind}
    (decoded : MatchSizeRefusal.decodeKind x = some k) : x = BuilderErrorMessage.tag k := by
  unfold MatchSizeRefusal.decodeKind at decoded
  split at decoded <;> try contradiction
  all_goals cases Option.some.inj decoded; rfl

theorem read_text {α : Type} {v : Val} {f : String → Option α} {out : α}
    (h : (match v with | .str s => f s | _ => none) = some out) :
    ∃ s, v = .str s ∧ f s = some out := by
  split at h <;> try contradiction
  exact ⟨_,rfl,h⟩

theorem read_nat {α : Type} {v : Val} {f : Nat → Option α} {out : α}
    (h : (match v with | .nat n => f n | _ => none) = some out) :
    ∃ n, v = .nat n ∧ f n = some out := by
  split at h <;> try contradiction
  exact ⟨_,rfl,h⟩

theorem read_times {α : Type} {v : Val} {f : Nat → Nat → Option α} {out : α}
    (h : (match v with | .node "" [.nat p,.nat t] => f p t | _ => none) = some out) :
    ∃ p t, v = .node "" [.nat p,.nat t] ∧ f p t = some out := by
  split at h <;> try contradiction
  exact ⟨_,_,rfl,h⟩

private theorem read_left {α : Type} {v : Val} {f : Nat → Option α} {out : α}
    (h : (match v with | .node "" [.nat n,.node "None" []] => f n | _ => none) = some out) :
    ∃ n, v = .node "" [.nat n,.node "None" []] ∧ f n = some out := by
  split at h <;> try contradiction
  exact ⟨_,rfl,h⟩

structure UnsupportedSourceGates (img : Array String) : Prop where
  report : UnsupportedReport.check img = true
  assumptions : ReportAssumptions.gate img = true
  metadata : ReportBackendMetadata.Gates img

theorem matched_unsupported {img : Array String} {c : NativeConfig} {f : ConfigForm}
    {r : Runtime} {enc : Value → Val} {base : World} {args : List Val} {s t : Store} {v : Val}
    (gate : UnsupportedSourceGates img) (metadataFit : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc c.settings)
    (ran : (MatchMetadataRefusalCalls.installUnsupported base img r enc c f).call "unsupported_report" args s =
      some (v,t)) :
    ∃ e parse,
      args = unsupportedArgs "Match" "regex" e 70 matchReceiver parse ∧
      s 70 = f.packet c ∧ parse < 2^128 ∧
      (v,t) = (UnsupportedReport.expected r enc (.node "Match" []) "regex" e c.settings parse,s) := by
  have original := ran
  simp only [MatchMetadataRefusalCalls.installUnsupported,↓reduceIte] at ran
  split at ran
  · rename_i _ query input err elapsed recv
    obtain ⟨out,returned,eq⟩ := Option.bind_eq_some_iff.mp ran
    unfold MatchMetadataRefusalCalls.checkedUnsupportedCall at returned
    obtain ⟨_,qok,returned⟩ := Option.bind_eq_some_iff.mp returned
    have qEq := (ValueEquality.same_iff _ _).mp (guarded qok)
    obtain ⟨text,rfl,returned⟩ := read_text returned
    obtain ⟨_,labelok,returned⟩ := Option.bind_eq_some_iff.mp returned
    have textEq := beq_iff_eq.mp (guarded labelok)
    obtain ⟨e,decoded,returned⟩ := Option.bind_eq_some_iff.mp returned
    have errEq := decode_error_sound decoded
    obtain ⟨_,configured,returned⟩ := Option.bind_eq_some_iff.mp returned
    have confEq := (ValueEquality.same_iff _ _).mp (guarded configured)
    obtain ⟨parse,rfl,returned⟩ := read_nat returned
    obtain ⟨_,width,returned⟩ := Option.bind_eq_some_iff.mp returned
    have fit : parse < 2^128 := of_decide_eq_true (guarded width)
    obtain ⟨_,receiverOK,_⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨rv,own⟩ := Bool.and_eq_true_iff.mp (guarded receiverOK)
    have recvEq := (ValueEquality.same_iff _ _).mp rv
    have ownerEq := (ValueEquality.same_iff _ _).mp own
    subst query text err recv
    have exactSource := MatchNestedRefusalCalls.installedNestedUnsupported_exact gate.report gate.assumptions
      runtime base f e parse fit s confEq ownerEq
    rw [← MatchMetadataRefusalCalls.installUnsupported_same gate.metadata metadataFit] at exactSource
    rw [reportError_full] at exactSource
    rw [exactSource] at original
    exact ⟨e,parse,rfl,confEq,fit,Option.some.inj original.symm⟩
  · contradiction

theorem matched_build {img : Array String} {c : NativeConfig} {f : ConfigForm}
    {r : Runtime} {enc : Value → Val} {base : World} {args : List Val} {s t : Store} {v : Val}
    (body : BuildRefusal.gate img = true) (assumptions : ReportAssumptions.gate img = true)
    (metadataGate : ReportBackendMetadata.Gates img)
    (metadataFit : ReportBackendMetadata.Fits r enc)
    (runtime : ReportAssumptionsAdapter.RuntimeFits r enc c.settings)
    (ran : (MatchMetadataRefusalCalls.installRefusal base img r enc c f).call "build_refusal_report" args s =
      some (v,t)) :
    ∃ a : BuildRefusal.Input, a.config = c.settings ∧
      args = buildArgs "Match" a 70 matchReceiver ∧ s 70 = f.packet c ∧ a.parseElapsed+a.buildElapsed < 2^128 ∧
      (v,t) = (refusalReportValue r enc (.node "Match" []) a (.node "Some" [.str a.label]) (.node "None" []),
        s.set 74 (BuildRefusal.expectedLog r enc)) := by
  have original := ran
  simp only [MatchMetadataRefusalCalls.installRefusal,↓reduceIte] at ran
  split at ran
  · rename_i _ query label kind count times recv
    obtain ⟨out,returned,eq⟩ := Option.bind_eq_some_iff.mp ran
    unfold MatchMetadataRefusalCalls.checkedBuildRefusal at returned
    obtain ⟨_,qok,returned⟩ := Option.bind_eq_some_iff.mp returned
    have qEq := (ValueEquality.same_iff _ _).mp (guarded qok)
    obtain ⟨_,labelOK,returned⟩ := Option.bind_eq_some_iff.mp returned
    have labelEq := (ValueEquality.same_iff _ _).mp (guarded labelOK)
    obtain ⟨k,decoded,returned⟩ := Option.bind_eq_some_iff.mp returned
    have kindEq := decode_kind_sound decoded
    obtain ⟨left,rfl,returned⟩ := read_left returned
    obtain ⟨parse,build,rfl,returned⟩ := read_times returned
    obtain ⟨_,configured,returned⟩ := Option.bind_eq_some_iff.mp returned
    have confEq := (ValueEquality.same_iff _ _).mp (guarded configured)
    obtain ⟨_,receiverOK,returned⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨rv,own⟩ := Bool.and_eq_true_iff.mp (guarded receiverOK)
    have recvEq := (ValueEquality.same_iff _ _).mp rv
    have ownerEq := (ValueEquality.same_iff _ _).mp own
    obtain ⟨_,width,_⟩ := Option.bind_eq_some_iff.mp returned
    have fit : parse+build < 2^128 := of_decide_eq_true (guarded width)
    subst query label kind recv
    have exactSource := MatchNestedRefusalCalls.installedNestedRefusal_exact body assumptions runtime
      base f k left parse build fit s confEq ownerEq
    rw [← MatchMetadataRefusalCalls.installRefusal_same metadataGate metadataFit] at exactSource
    change (MatchMetadataRefusalCalls.installRefusal base img r enc c f).call "build_refusal_report"
      [.node "Match" [],.str "regex",BuilderErrorMessage.tag k,MatchSizeRefusal.counts left,.ref 70 [],
        MatchSizeRefusal.times parse build,matchReceiver] s = _ at original
    rw [exactSource] at original
    exact ⟨MatchSizeRefusal.input c k left parse build,rfl,rfl,confEq,fit,Option.some.inj original.symm⟩
  · contradiction

end RegexRel.OneReader.RefusalFit
