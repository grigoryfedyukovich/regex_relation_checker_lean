module

public import RegexRel.SourceMatch.BuiltinStable
public import RegexRel.SourceMatch.AntiBinding

/-! # Joint analysis theorem

One return carries the ordered cleanup, the method selected by the
frontend, storage and independent validator evidence, the earliest
stopping event and the public answer on the original strings. -/

@[expose] public section
namespace RegexRel.SourceMatch

open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}

open Builtin (Detail Realization configured Fit)

theorem builtin_analysis_source_qualified (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList) :
    let j := input.job fs states edges
    let sel := input.options.selection
    ∃! r : MatchRelG3Domain.Receipt,
      Detail files (input.errorText fs fmt) j t cfg sel r ∧
      Realization files j t cfg sel r ∧
      configured files states edges t input fs fmt = .ok (header,Builtin.result r) ∧
      Answer (Fit j.rs t cfg sel j.pattern j.subject) (Public.Member cfg j.pattern j.subject)
        r.analysis.observation.data ∧
      ∀ u : Time, (∀ i ≤ r.analysis.terminal, MatchSource.nanos t.worker i = MatchSource.nanos u.worker i) →
        u.measured = t.measured → configured files states edges u input fs fmt = .ok (header,Builtin.result r) := by
  obtain ⟨r,d,got⟩ := (Builtin.selected_result pin start domain).accepted.mp admitted
  let j := input.job fs states edges
  have platform : 100000 ≤ j.rs.wordMax := MatchRelG3CliEndpoint.platform states edges
  have typed := input.job_typed fs states edges
  have admitted' : MatchRelG3Domain.Admissible (input.errorText fs fmt) j :=
    ⟨_,_,d.model.1,MatchRelG3Domain.receipt_implies_admission platform typed d.model.1 d.model.2.1⟩
  obtain ⟨_,_,one⟩ := (MatchRelG3Domain.certified_domain platform typed _ input.options.selection
    (Builtin.session t input.options.selection) t.worker).mp admitted'
  refine ⟨r,⟨d,d.realization pin domain,?_,Builtin.answer d.model d.args,?_⟩,?_⟩
  · rw [Builtin.selected _ _ _ _ start,got]
  · intro u same other
    erw [Builtin.selected _ _ _ _ start,d.same_wire pin domain u same other,got]
  · intro a h
    exact (one a h.1.model).trans (one r d.model).symm

theorem builtin_analysis_sufficient (pin : BuiltinPin.load files = some p)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (room : input.subject.length + 1 ≤ cfg.cap.toNat)
    (early : ∀ i < input.subject.length, MatchSource.clock t.worker i < cfg.deadline.toNat) :
    ∃ y : MatchReport.Record,
      configured files states edges t input fs fmt = .ok (header,some (.ok (.inl y),[.graph,.expression])) ∧
      Builtin.Definite y ∧
      (y.verdict = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
      (y.verdict = .no ↔ ¬ Public.Member cfg input.pattern input.subject) := by
  obtain ⟨r,⟨d,_,out,v,_⟩,_⟩ := builtin_analysis_source_qualified pin start domain admitted
  have fit := Builtin.sufficient d.model d.args room early
  exact ⟨_,out,v.definite.mpr fit,v.yes.trans (and_iff_right fit),v.no.trans (and_iff_right fit)⟩

end RegexRel.SourceMatch
