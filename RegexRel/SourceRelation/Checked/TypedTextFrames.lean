module

public import RegexRel.SourceRelation.Checked.TypedText
public import RegexRel.SourceRelation.Checked.StreamEmission

/-! The two typed text bodies can be passed directly to the stream
profile's write projection. The same execution is reached from a
complete accepted record, using its replayed clock and report. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.TypedTextFrames

open SourceMatch SourceMatch.Trust RelationEvidence
open HeaderRoute (Launch)
open MeteredRoute (Price)
open MatchCLI (utf)
open RecordCommand (Input)
open BudgetedHeaders (Limit)
open StreamEmission (before after view full)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {pin : Canonical.Capture} {pg : CheckedReceipts.Program pin}

def Uses (image : TypedText.Image pin.mir pg.guarded.image.cli pg.guarded.candidate.cli)
    (early : Bool) (limits : Schema.Limits) (l : Launch) (p : Price) (r : Observed.Run p.graphs)
    (old new : TypedText.Trace) : Prop :=
  let d := RouteEnvelope.erase (PinTransport.oldPacket pin limits l p r)
  let opts := (GuardedProcess.config pin l.route d).options
  let hdr := PairedOutput.prefixBytes early l
  let fields := ReportReturn.measuredFields d.request l.route.val.cfg.settings
    p.graphs d.reply opts.phases
  TypedText.execute image false TypedText.quote hdr opts fields = some old ∧
  TypedText.execute image true TypedText.quote hdr opts fields = some new ∧
  old.seen = before Emit.good pin limits early l p r ∧
  new.seen = (after Emit.good pin limits early l p r).guardedSeen ∧
  (∀ io,
    before io pin limits early l p r = view io early l opts.json (Publication.code opts d.reply) old.marker.body ∧
    (after io pin limits early l p r).guardedSeen =
      view io early l opts.json (Publication.code opts d.reply) new.marker.body) ∧
  (old.marker.body ≠ new.marker.body ↔ PairedOutput.Collision pin l d)

theorem frames (image : TypedText.Image pin.mir pg.guarded.image.cli pg.guarded.candidate.cli)
    (early : Bool) (limits : Schema.Limits) (l : Launch) (p : Price) (r : Observed.Run p.graphs)
    (plain : (RouteEnvelope.env pin l.route).options.json = false)
    (v : OutcomeReport.verdict l.route.val.fields.request (RustNfaBackend.project p.graphs.profile r.timed.worker) =
      Publication.status (RustNfaBackend.project p.graphs.profile r.timed.worker).verdict)
    (fits : MatchJSON.Fits128 r.timed.trace.phases r.timed.trace.rendering) :
    ∃ old new, Uses image early limits l p r old new := by
  let d := RouteEnvelope.erase (PinTransport.oldPacket pin limits l p r)
  let opts := (GuardedProcess.config pin l.route d).options
  let hdr := PairedOutput.prefixBytes early l
  let cfg := l.route.val.cfg.settings
  let settings : Rendering.settings l.route.val.cfg.policy l.route.val.cfg.cap.toNat
      l.route.val.cfg.deadline.toNat = cfg := by
    unfold cfg Rendering.settings MatchRelG3RawNfa.NativeConfig.settings MatchJSON.settings
    cases l.route.val.cfg.policy.alphabet <;> rfl
  have text : opts.json = false := plain
  have f₀ := TypedText.execute_exact image false hdr opts d.request cfg p.graphs d.reply text v fits
  have f₁ := TypedText.execute_exact image true hdr opts d.request cfg p.graphs d.reply text v fits
  have oldBody : PairedOutput.oldFrame pin l d = utf (TypedText.processed false opts d.request cfg p.graphs d.reply) := by
    change Publication.frame l.route.val.cfg.policy l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat
      opts d.request p.graphs d.reply = _
    rw [Publication.frame,settings,text]
    rfl
  have newBody : GuardedProcess.render pin l.route d = utf (TypedText.processed true opts d.request cfg p.graphs d.reply) := by
    change CommandTrace.Guard.frame l.route.val.cfg.policy l.route.val.cfg.cap.toNat l.route.val.cfg.deadline.toNat
      opts d.request p.graphs d.reply = _
    rw [CommandTrace.Guard.frame,Publication.frame,settings,text,Bool.false_or]
    unfold TypedText.processed
    by_cases showStats : (opts.stats || d.reply.verdict.isNone) = true
    · rw [ite_eq_left showStats,ite_eq_left (show (!true || opts.stats || d.reply.verdict.isNone) = true from showStats)]
      rfl
    · rw [ite_eq_right showStats,ite_eq_right (show ¬ (!true || opts.stats || d.reply.verdict.isNone) = true from showStats)]
      rfl
  have outputs (io : Emit.Service) :
      before io pin limits early l p r = view io early l opts.json (Publication.code opts d.reply)
        (utf (TypedText.processed false opts d.request cfg p.graphs d.reply)) ∧
      (after io pin limits early l p r).guardedSeen = view io early l opts.json (Publication.code opts d.reply)
        (utf (TypedText.processed true opts d.request cfg p.graphs d.reply)) := by
    have h := StreamEmission.frames pin limits early l p r io
    change before io pin limits early l p r = view io early l opts.json (Publication.code opts d.reply)
        (PairedOutput.oldFrame pin l d) ∧
      (after io pin limits early l p r).guardedSeen = view io early l opts.json (Publication.code opts d.reply)
        (GuardedProcess.render pin l.route d) at h
    rw [oldBody,newBody] at h
    exact h
  dsimp only at f₀ f₁
  refine ⟨_,_,f₀,f₁,?_,?_,outputs,?_⟩
  · rw [(outputs Emit.good).1,StreamEmission.uninterrupted]
    rfl
  · rw [(outputs Emit.good).2,StreamEmission.uninterrupted]
    rfl
  · change utf (TypedText.processed false opts d.request cfg p.graphs d.reply) ≠
      utf (TypedText.processed true opts d.request cfg p.graphs d.reply) ↔ _
    rw [← oldBody,← newBody]
    exact (not_congr (PairedOutput.seen_iff early l opts d.reply ..)).symm.trans
      (PairedOutput.changed_iff pg.guarded early l d)

variable {σ : Type} [BEq σ] [LawfulBEq σ]
  {input : Input} {a : Limit} {obs : Delivery.Seen} {ans : PairedReceipt.Pair}

theorem accepted (program : CharsetRelation.Program pg)
    (help : SyntaxStartup.Program pg.guarded.image.cli pin.mir)
    (image : TypedText.Image pin.mir pg.guarded.image.cli pg.guarded.candidate.cli)
    (digest : KeyRoute.Feed → σ) (ok : full program help input a = some (obs,ans)) :
    ∃ (early : Bool) (l : Launch) (p : Price) (r : Observed.Run p.graphs),
      StreamRecord.header program input = PairedOutput.prefixBytes early l ∧
      ReportLanguages.Returned program.base input.lim ans l p r ∧
      ((RouteEnvelope.env pin l.route).options.json = false →
        ∃ old new, Uses image early input.lim l p r old new ∧
          old.seen = obs ∧ new.seen = ans.guardedSeen ∧ input.native.out = old.seen.out) := by
  obtain ⟨_,complete,_⟩ := (StreamEmission.full_iff program help).mp ok
  obtain ⟨_,_,accepted⟩ := (StreamEmission.healthy_iff program).mp complete
  obtain ⟨_,_,early,_,started,_,checked⟩ := (CommandReceipt.report_iff program).mp accepted
  obtain ⟨l,p,r,src,_,seen,guarded,_,_,bound,returned⟩ :=
    InterruptedProcess.device_sound program digest checked
  have preflight := bound.agreement.start
  have header := StreamEmission.launch_header program started
    ((CharsetRelation.preflight_exact program).trans preflight)
  refine ⟨early,l,p,r,header,returned,?_⟩
  intro plain
  have v := AnalysisRender.verdict_exact _ _ returned.findings.verdict.witnesses
  have price := ((IntegratedRoute.preflight_iff program.base.base.route).mp
    ((VerifiedRoute.preflight_iff program.base).mp preflight)).2.2
  obtain ⟨_,reviewed,_⟩ := PinTransport.forward price src
  obtain ⟨_,_,recovered⟩ := Option.bind_eq_some_iff.mp reviewed
  have observed := (RouteEnvelope.recover_sound pg.guarded.image recovered).1
  obtain ⟨_,_,_,_,valid⟩ := Clock.run_exact (ReportReturn.observed_clock_run observed)
  obtain ⟨old,new,typed⟩ := frames image early input.lim l p r plain v (Clock.valid_clock _ valid).2
  have oldSeen : old.seen = obs := typed.2.2.1.trans seen
  have newSeen : new.seen = ans.guardedSeen := typed.2.2.2.1.trans guarded
  exact ⟨old,new,typed,oldSeen,newSeen,(StreamEmission.original program help ok).1.trans
    (congrArg Delivery.Seen.out oldSeen).symm⟩

end RegexRel.SourceRelation.Checked.TypedTextFrames
