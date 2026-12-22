module

public import RegexRel.SourceRelation.Checked.RecordCommand
public import RegexRel.SourceRelation.Checked.RenderDerive

/-! Join the raw clock file and native output policy to the RR1 reader.
The same accepted observation determines both memory thresholds. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.RecordCommand

open SourceMatch SourceMatch.Trust SourceMatch.Resource RelationEvidence
open DeviceProfile (Profile Failure)
open BudgetedHeaders (Limit)
open PairedReceipt (Pair)
open ClockSites (Reading)
open CommandBudget (fits resize quote)
open CommandDispatch (Result service)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}
    (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    {x : Input} {a : Limit} {dev : Profile} {es : List Reading} {r : Result Unit}
    {obs : Delivery.Seen} {ans : Pair}

/-- An invalid document in this profile cannot enter the relation checker,
including when a valid receipt from another command has been attached. -/
theorem document_iff {msg : String}
    (issueAt : issue x.config (selected program.base.base.route x) = some msg)
    (kind : DeviceProfile.classify x.native = some dev) (active : dev ≠ .silent) :
    check program help x a = some r ↔
    x.clock = ByteArray.empty ∧ x.wire = none ∧
    CommandDispatch.run program help x.target a x.lim projection x.probe x.files x.args
      x.config.files (fun _ => msg) (dev.service .pipe) [] none = some r ∧
    early r = true ∧ FileCommand.observe dev.hook dev.thread r = some x.native := by
  have blocked := issue_disjoint issueAt
  constructor
  · intro h
    obtain ⟨d,rows,mode,clock,runOk,_⟩ := (check_iff program help).mp h
    obtain rfl := Option.some.inj (kind.symm.trans mode)
    rw [run,blocked] at runOk
    obtain ⟨message,same,rfl,no,reach,stop,seen⟩ := (stop_iff program help).mp runOk
    obtain rfl := Option.some.inj (issueAt.symm.trans same)
    rw [no] at reach
    exact ⟨(ClockWire.empty_iff _).mp clock,no,reach,stop,seen⟩
  · rintro ⟨empty,no,reach,stop,seen⟩
    apply (check_iff program help).mpr
    refine ⟨dev,[],kind,(ClockWire.empty_iff _).mpr empty,?_,fun h => (active h).elim⟩
    rw [run,blocked]
    apply (stop_iff program help).mpr
    exact ⟨msg,issueAt,rfl,no,by rw [no]; exact reach,stop,seen⟩

theorem document_stop {msg : String}
    (issueAt : issue x.config (selected program.base.base.route x) = some msg)
    (ok : check program help x a = some r) :
    x.clock = ByteArray.empty ∧ x.wire = none ∧ early r = true ∧
    ∃ path bs argv parsed, x.config = .file path bs ∧
      selected program.base.base.route x = .ok argv ∧
      StartupVectors.recognize argv = some parsed ∧ TomlFailure.body bs = some msg ∧
      Config.load x.config.files.service parsed.options.explicit =
        ⟨ConfigSnapshot.probeCalls parsed.options.explicit ++ [.read path,.parse],
          .error (.parse path (.document ()))⟩ := by
  obtain ⟨d,rows,_,clock,runOk,_⟩ := (check_iff program help).mp ok
  rw [run,issue_disjoint issueAt] at runOk
  obtain ⟨_,_,rfl,no,_,stop,_⟩ := (stop_iff program help).mp runOk
  exact ⟨(ClockWire.empty_iff _).mp clock,no,stop,issue_stops issueAt⟩

theorem ordinary_path
    (kind : DeviceProfile.classify x.native = some dev) (active : dev ≠ .silent)
    (clock : ClockWire.read x.clock = some es)
    (accepted : FileCommand.preflight x.config (selected program.base.base.route x) = true) :
    check program help x a = ordinary program help x a dev es .pipe := by
  simp [check,kind,clock,pairCheck,run,accepted,active]

theorem report_exact :
    check program help x a = some (.main obs (.report ans)) ↔
    ∃ d rows, DeviceProfile.classify x.native = some d ∧ d ≠ .silent ∧
      ClockWire.read x.clock = some rows ∧
      ordinary program help x a d rows .pipe = some (.main obs (.report ans)) := by
  constructor
  · intro ok
    obtain ⟨d,rows,kind,clock,yes,more⟩ := (check_iff program help).mp ok
    have active : d ≠ .silent := by
      intro h
      have bad := (more h).1
      contradiction
    exact ⟨d,rows,kind,active,clock,(report_iff program help).mp yes⟩
  · rintro ⟨d,rows,kind,active,clock,yes⟩
    exact (check_iff program help).mpr ⟨d,rows,kind,clock,
      (report_iff program help).mpr yes,fun h => (active h).elim⟩

theorem report
    (ok : check program help x a = some (.main obs (.report ans))) :
    FileCommand.Started program.base.base.route x.probe x.files x.args x.config ∧
    ∃ d rows file l p s req,
      DeviceProfile.classify x.native = some d ∧ d ≠ .silent ∧
      ClockWire.read x.clock = some rows ∧ ClockSites.Backed [] rows ∧
      x.wire = some file ∧ PinTransport.replay pg x.lim l p rows file = some s ∧
      ReportLanguages.Returned program.base x.lim ans l p s ∧
      x.clock = ClockWire.encode (ClockSites.readings s.timed.trace) ∧
      s.timed.trace.valid = true ∧ MatchJSON.Fits128 s.timed.trace.phases s.timed.trace.rendering ∧
      s.timed.worker.after.observations = s.timed.trace.polls.length ∧
      CommandWitness.Exact program.base.base.path s ∧
      quote program x.target a (service x.probe projection) x.files x.args x.config.files.service
        (x.config.files.format ConfigSnapshot.display) (d.service .pipe) = some req ∧
      fits req req.heap req.stack = true ∧
      ∀ heap stack, check program help x (resize a heap stack) =
        if fits req heap stack then some (.main obs (.report ans)) else none := by
  obtain ⟨d,rows,kind,active,clock,accepted⟩ := (report_exact program help).mp ok
  obtain ⟨started,backed,file,l,p,s,req,present,replayed,lang,raw,valid,fit,polls,exactBytes,
    plan,paid,all⟩ := FileCommand.report program help accepted
  have bytes := ((ClockWire.read_iff ..).mp clock).2.1
  rw [raw] at bytes
  have gate := ((FileCommand.check_iff program help).mp accepted).1
  refine ⟨started,d,rows,file,l,p,s,req,kind,active,clock,backed,present,replayed,lang,bytes,
    valid,fit,polls,exactBytes,plan,paid,fun heap stack => ?_⟩
  rw [ordinary_path program help kind active clock gate]
  exact all heap stack

open Decisions (Claim classify Meaning)
open RegexSourceLanguage (Policy)
open RelationModel (Request)
open RustSearchWitness (encode)

/-- The request and policy are read from the same launch that replays the file.
This predicate records the caller's validation on the original graphs, including
the case in which a resource stop has no claim. -/
structure Validated (x : Input) (ans : Pair) (policy : RegexSourceLanguage.Policy) (request : RelationModel.Request) : Prop where
  checked : ∃ file rows l p s,
    x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
    PinTransport.replay pg x.lim l p rows file = some s ∧
    l.route.val.cfg.policy = policy ∧ l.route.val.fields.request = request ∧
    ReportLanguages.Returned program.base x.lim ans l p s

/-- Connect acceptance to the original operand validation behind
the returned string. A classified phase must
have a meaning on the original operands. -/
theorem validated (ok : check program help x a = some (.main obs (.report ans))) :
    ∃ policy request, Validated program x ans policy request := by
  obtain ⟨_,_,rows,file,l,p,s,_,_,_,read,_,wire,ran,lang,_⟩ := report program help ok
  exact ⟨_,_,⟨file,rows,l,p,s,((ClockWire.read_iff ..).mp read).2.1,wire,ran,rfl,rfl,lang⟩⟩

theorem validated_bytes {policy : RegexSourceLanguage.Policy} {request : RelationModel.Request}
    (v : Validated program x ans policy request) :
    ∃ file rows l p s,
      x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      l.route.val.cfg.policy = policy ∧ l.route.val.fields.request = request ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      WitnessBytes.validate program.base.base.original program.base.base.path p.graphs
          l.route.val.cfg.cap.toNat s.timed.worker = some (.ok pk.result.reply) ∧
      ∀ w t, (pk.result.reply.witness = some (encode w) ∧ pk.result.reply.relation = some t) ↔
        ans.detail.phase = .found w (some t) := by
  obtain ⟨file,rows,l,p,s,clock,wire,ran,pol,req,lang⟩ := v.checked
  refine ⟨file,rows,l,p,s,clock,wire,ran,pol,req,lang.witnessBytes.2,fun w t => ?_⟩
  exact (lang.findings.witness w t).trans
    (((lang.findings.decision (.found w t)).symm).trans Decisions.classify_iff)

/-- The serialized draft at the original operands is derived from the same
replayed report that passed the validation call. This is the pre-patch JSON
draft. A failed stdout device need not expose those bytes. -/
theorem validated_draft {policy : RegexSourceLanguage.Policy} {request : RelationModel.Request}
    (image : RenderDerive.Image pin.mir pg.guarded.image.cli)
    (v : Validated program x ans policy request) :
    ∃ file rows l p s,
      x.clock = ClockWire.encode rows ∧ x.wire = some file ∧
      PinTransport.replay pg x.lim l p rows file = some s ∧
      l.route.val.cfg.policy = policy ∧ l.route.val.fields.request = request ∧
      let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
      let cfg := l.route.val.cfg.settings
      let fields := ReportReturn.measuredFields request cfg p.graphs pk.result.reply pk.clock.phases
      let text := AnalysisRender.serializerDraft request cfg p.graphs pk.result.reply pk.clock.phases
      WitnessBytes.validate program.base.base.original program.base.base.path p.graphs
          l.route.val.cfg.cap.toNat s.timed.worker = some (.ok pk.result.reply) ∧
      RenderDerive.serialize image JsonOut.collect fields = .ok text ∧
      ∃ chunks, RenderDerive.chunks image fields = some chunks ∧
        ∀ (write : JsonOut.Write) done part pending mid msg,
          chunks = done ++ part :: pending →
          MatchRelA4PrettyFormatter.writeChunks write ByteArray.empty done = .ok mid →
          write mid part = .error msg →
          RenderDerive.serialize image write fields = .error msg := by
  obtain ⟨file,rows,l,p,s,clock,wire,ran,pol,req,lang⟩ := v.checked
  subst request
  let pk := ReceiptDetail.packet pin (PinTransport.extend x.lim) l p s
  have known := AnalysisRender.verdict_exact _ _ lang.findings.verdict.witnesses
  have draft := RenderDerive.draft_exact image _ l.route.val.cfg.settings p.graphs _
    pk.clock.phases known
  obtain ⟨parts,computed,_⟩ := RenderDerive.chunks_of_draft image _ _ draft
  refine ⟨file,rows,l,p,s,clock,wire,ran,pol,rfl,lang.witnessBytes.2,
    RenderDerive.serializer_collect image _ _ draft,parts,computed,?_⟩
  intro write done part pending mid msg splitAt before failed
  rw [splitAt] at computed
  exact RenderDerive.serializer_write_residual image _ write done pending part mid msg
    computed before failed

theorem claim_meaning {policy : RegexSourceLanguage.Policy} {request : RelationModel.Request}
    {c : Claim} (v : Validated program x ans policy request)
    (reported : classify ans.detail.phase = some c) : Meaning policy request c := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,lang⟩ := v.checked
  exact ((lang.findings.decision c).mp reported).2


/-- Clock samples, budgets, file paths, output devices and producer images
may differ. Two decisions on the same original operands under the same
policy agree on the entire scalar word and its direction or on exhaustion. -/
theorem independent_agreement {policy : RegexSourceLanguage.Policy} {request : RelationModel.Request}
    {pin' : Canonical.Capture} {pg' : CheckedReceipts.Program pin'}
    {other : CharsetRelation.Program pg'} {y : Input} {b : Pair} {c d : Claim}
    (v : Validated program x ans policy request) (w : Validated other y b policy request)
    (left : classify ans.detail.phase = some c) (right : classify b.detail.phase = some d) :
    c = d := Decisions.meaning_unique (claim_meaning _ v left) (claim_meaning _ w right)



end RegexRel.SourceRelation.Checked.RecordCommand
