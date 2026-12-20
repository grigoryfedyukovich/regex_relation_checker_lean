module
public import RegexRel.SourceMatch.PublishReplay
public import RegexRel.SourceMatch.BuiltinQualified

/-! A single derived receipt fixes the analysis record, public verdict,
status-dependent exit and all visible bytes. It is independent of any
unread suffix of the worker clock supply. -/

@[expose] public section
namespace RegexRel.SourceMatch
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3CliEndpoint (Input Format)
open MatchRelG3ConfigFile (Services)
open MatchRelG3Lift (Wire)
open MatchRelG3Domain (Receipt Certified)
open MatchRelG3CliControl (AnalysisError RunError)
open MatchCLI (Reply)
open MatchConfig (Job Checked request)
open RegexConfig (Selection)
open Public (Time Domain Member Answer)

variable {files : BuiltinPin.Files} {p : MatchRelA1MirDecode.Lookup}
  {cfg : NativeConfig} {header : ByteArray} {t : Time} {states edges ns : Nat}
  {input : Input} {fs : Services I S} {fmt : Format I S}
  {j : Job} {r : Receipt} {sel : Selection} {ext : RegexConfig.Error → String}

namespace Publish
variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

def Fit (input : Input) (fs : Services I S) (states edges : Nat) (t : Time) (cfg : NativeConfig) : Prop :=
  Builtin.Fit (input.job fs states edges).rs t cfg input.options.selection input.pattern input.subject

def answer (input : Input) (fs : Services I S) (states edges : Nat) (t : Time) (ns : Nat)
    (r : Receipt) : Reply :=
  reply (input.job fs states edges) r t input.options.selection ns

def Decision (fit member : Prop) (ans : Reply) : Prop :=
  ((MatchCLI.status ans = .yes ∨ MatchCLI.status ans = .no) ↔ fit) ∧
  (MatchCLI.status ans = .yes ↔ fit ∧ member) ∧
  (MatchCLI.status ans = .no ↔ fit ∧ ¬member) ∧
  (MatchCLI.status ans = .unknown ↔ ¬fit)

theorem correct {fit member : Prop} {y : MatchReport.Record}
    (v : Answer fit member y) (h : MatchCLI.status ans = y.verdict) :
    Decision fit member ans := by
  unfold Decision
  rw [h]
  exact ⟨v.definite,v.yes,v.no,v.unknown⟩

structure Published (f : ProcessPin.Files) (states edges : Nat) (t : Time) (ns : Nat)
    (svc : Argv.Services) (args : List String) (input : Input) (fs : Services I S) (fmt : Format I S)
    (cfg : NativeConfig) (header : ByteArray) (r : Receipt) : Prop where
  detail : Builtin.Detail f.builtin (input.errorText fs fmt) (input.job fs states edges)
    t cfg input.options.selection r
  source : Builtin.Realization f.builtin (input.job fs states edges) t cfg input.options.selection r
  analyzed : Builtin.configured f.builtin states edges t input fs fmt = .ok (header,Builtin.result r)
  identified : analysis f.builtin input fs states edges t ns cfg =
    some (.ok (answer input fs states edges t ns r))
  fits : MatchCLI.FitsTime (.result (answer input fs states edges t ns r))
  statusEq : MatchCLI.status (answer input fs states edges t ns r) = r.analysis.observation.data.verdict
  decision : Decision (Fit input fs states edges t cfg) (Public.Member cfg input.pattern input.subject)
    (answer input fs states edges t ns r)
  delivered : process f states edges t ns svc args fs fmt =
    some (output input cfg header (answer input fs states edges t ns r))
  stable : ∀ u : Time, (∀ i ≤ r.analysis.terminal,
      MatchSource.nanos t.worker i = MatchSource.nanos u.worker i) → u.measured = t.measured →
    process f states edges u ns svc args fs fmt = process f states edges t ns svc args fs fmt

theorem from_configured (start : Config.startup input fs fmt = .ok (cfg,header))
    (ran : Builtin.configured files states edges t input fs fmt = .ok (header,Builtin.result r))
    (doc : attach ns (Builtin.result r) = some (.ok ans)) :
    analysis files input fs states edges t ns cfg = some (.ok ans) := by
  rw [Builtin.selected _ _ _ _ start] at ran
  rw [analysis,(Prod.mk.inj (Except.ok.inj ran)).2,doc]

end Publish

variable {pinFiles : ProcessPin.Files} {svc : Argv.Services} {args : List String}
  {io : Emit.Service} {ans : Reply}
open MatchRelG3MeterWidths (DurationReading)

open Publish (Published Fit answer output process)

theorem match_process_source_qualified (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) :
    ∃! r, Published pinFiles states edges t ns svc args input fs fmt cfg header r := by
  have b := ProcessPin.builtin_bound pin
  have platform := MatchRelG3CliEndpoint.platform states edges
  have typed := input.job_typed fs states edges
  obtain ⟨r,⟨d,source,ran,v,same⟩,_⟩ := builtin_analysis_source_qualified b start domain admitted
  have doc := Publish.document platform typed d.model ns
  have fits := Publish.width d.model domain.time rendered
  have status := Publish.status platform typed d.model ns
  have ha := Publish.from_configured start ran doc
  have delivered := Publish.publish pin ordinary start ha fits
  refine ⟨r,⟨d,source,ran,ha,fits,status,Publish.correct v status,delivered,?_⟩,?_⟩
  · intro u agree clock
    exact (Publish.publish pin ordinary start
      (Publish.from_configured start (same u agree clock) doc) fits).trans delivered.symm
  · intro a h
    have adm : MatchRelG3Domain.Admissible (input.errorText fs fmt) (input.job fs states edges) :=
      ⟨_,_,d.model.1,MatchRelG3Domain.receipt_implies_admission platform typed d.model.1 d.model.2.1⟩
    obtain ⟨_,_,one⟩ := (MatchRelG3Domain.certified_domain platform typed _ input.options.selection
      (Builtin.session t input.options.selection) t.worker).mp adm
    exact (one a h.detail.model).trans (one r d.model).symm

theorem match_process_source_iff (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns) :
    let fit := Fit input fs states edges t cfg
    let member := Public.Member cfg input.pattern input.subject
    ∃ a : Reply, process pinFiles states edges t ns svc args fs fmt = some (output input cfg header a) ∧
      ((MatchCLI.status a = .yes ∨ MatchCLI.status a = .no) ↔ fit) ∧
      (MatchCLI.status a = .yes ↔ fit ∧ member) ∧
      (MatchCLI.status a = .no ↔ fit ∧ ¬member) ∧
      (MatchCLI.status a = .unknown ↔ ¬fit) := by
  obtain ⟨_,h,_⟩ := match_process_source_qualified pin ordinary start domain admitted rendered
  exact ⟨_,h.delivered,h.decision⟩

theorem match_source_decides (pin : ProcessPin.load pinFiles = some p)
    (ordinary : Argv.Ordinary svc args input)
    (start : Config.startup input fs fmt = .ok (cfg,header))
    (domain : Domain (input.job fs states edges).rs t cfg input.pattern input.subject)
    (admitted : RegexSourceLanguage.TextAdmission cfg.policy input.pattern.toList)
    (rendered : DurationReading ns)
    (room : input.subject.length + 1 ≤ cfg.cap.toNat)
    (early : ∀ i < input.subject.length, MatchSource.clock t.worker i < cfg.deadline.toNat) :
    ∃ a : Reply, process pinFiles states edges t ns svc args fs fmt =
      some ⟨Emit.status cfg input.options.rule (MatchCLI.status a),
        header ++ Publish.bytes input a,ByteArray.empty⟩ ∧
      (MatchCLI.status a = .yes ∨ MatchCLI.status a = .no) ∧
      (MatchCLI.status a = .yes ↔ Public.Member cfg input.pattern input.subject) ∧
      (MatchCLI.status a = .no ↔ ¬ Public.Member cfg input.pattern input.subject) := by
  obtain ⟨_,h,_⟩ := match_process_source_qualified pin ordinary start domain admitted rendered
  have enough := Builtin.sufficient h.detail.model h.detail.args room early
  exact ⟨_,h.delivered,h.decision.1.mpr enough,
    h.decision.2.1.trans (and_iff_right enough),h.decision.2.2.1.trans (and_iff_right enough)⟩

end RegexRel.SourceMatch
