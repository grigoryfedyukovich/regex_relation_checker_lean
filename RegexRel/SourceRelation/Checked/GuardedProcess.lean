module

public import RegexRel.SourceRelation.Checked.RouteEnvelope
public import RegexRel.SourceRelation.Checked.GuardSites

/-! Corrected ordinary CLI. No production step invokes the old formatter.
The separate verifier reads a local FIFO certificate and compares both
channels, exit and the receipt of the actual attempted write. -/
@[expose] public section
namespace RegexRel.SourceRelation.Checked.GuardedProcess

open SourceMatch RelationEvidence
open SourceDelivery (Launch)
open RouteEnvelope (Draft env generate)
open Resource.LiveStorage (Policy)
open CommandTrace (Packet)

structure Program (pin : Canonical.Capture) where
  image : CommandTrace.Program pin
  candidate : PinDelta.Candidate pin
  render : GuardSites.Program
  decoded : GuardSites.decode image.cli candidate.cli = some render

def load {pin : Canonical.Capture} (image : CommandTrace.Program pin)
    (before main cli library : String) : Option (Program pin) := do
  let candidate ← PinDelta.load pin before main cli library
  match h : GuardSites.decode image.cli candidate.cli with
  | none => none
  | some render => return ⟨image,candidate,render,h⟩

theorem linked {pin : Canonical.Capture} (pg : Program pin) :
    pg.candidate.cli = GuardSites.transform pg.image.cli ∧
    PinDelta.edit pg.candidate.before = some pg.candidate.main ∧
    pg.render.source = pg.image.render ∧
    (PinDelta.update pin.files pg.candidate.main pg.candidate.cli).builtin.publicFiles.nfa.mir =
      pin.mir.toUTF8 :=
  ⟨GuardSites.delta_exact pg.decoded,pg.candidate.amended,
    ((RenderSites.decode_iff.mp (GuardSites.source_exact pg.decoded)).2.1).trans pg.image.text.symm,pin.same⟩

def config (pin : Canonical.Capture) (l : Launch) (d : Draft) :=
  Observed.configure (env pin l) d.clock

def render (pin : Canonical.Capture) (l : Launch) (d : Draft) :=
  let ctx := config pin l d
  CommandTrace.Guard.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat
    ctx.options d.request d.built d.reply

def proposal (pin : Canonical.Capture) (l : Launch) (d : Draft) : MatchCLI.Process :=
  ⟨Publication.code (config pin l d).options d.reply,render pin l d,ByteArray.empty⟩

def packet (pin : Canonical.Capture) (l : Launch) (d : Draft) (io : Emit.Service) : Packet :=
  let body := render pin l d
  let script := Publication.script (config pin l d).options d.reply body
  ⟨d.file,d.clock,body,⟨d.request,d.built,d.reply,Emit.play io script⟩⟩

def issue {pin : Canonical.Capture} (pg : Program pin) (l : Launch) (d : Draft)
    (io : Emit.Service) : Option Packet := do
  let base := env pin l
  let ctx ← ClockSites.configure pg.image.clock base d.request d.clock
  let frame ← GuardSites.checkedFrame pg.render ctx.cfg.policy ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply 0 (MatchJSON.sum ctx.options.phases 0)
  let script := GuardSites.script pg.render ctx.options d.reply frame
  return ⟨d.file,d.clock,frame,⟨d.request,d.built,d.reply,Emit.play io script⟩⟩

def run {pin : Canonical.Capture} (pg : Program pin) (p : Policy) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) : Option (Launch × Packet) := do
  let (l,d) ← generate pg.image p (PinDelta.authority limits) svc argv fs raw
  let pk ← issue pg l d io
  return (l,pk)

def check {pin : Canonical.Capture} (pg : Program pin) (p : Policy) (limits : Schema.Limits)
    (svc : Startup.Services) (argv : List String) (fs : MatchRelG3ConfigFile.Services I S)
    (io : Emit.Service) (raw : List ClockSites.Reading) (file : ByteArray)
    (claim : MatchCLI.Process) : Bool :=
  match RouteEnvelope.read pg.image p (PinDelta.authority limits) svc argv fs raw file with
  | none => false
  | some (l,d) =>
    ProcessClaim.receipt io l.val.fields.options.json (proposal pin l d) claim

variable {pin : Canonical.Capture} {pg : Program pin} {p : Policy}
    {limits : Schema.Limits} {svc : Startup.Services} {argv : List String}
    {fs : MatchRelG3ConfigFile.Services I S} {io : Emit.Service} {raw : List ClockSites.Reading}
    {file : ByteArray} {claim : MatchCLI.Process} {l : Launch} {d : Draft} {pk : Packet}

theorem issue_exact (pg : Program pin) (l : Launch) (d : Draft) (io : Emit.Service)
    (valid : d.clock.valid = true) :
    issue pg l d io = some (packet pin l d io) := by
  have clk := ClockSites.configure_exact pg.image.sites (env pin l) d.request d.clock valid
  let ctx := config pin l d
  have bytes := GuardSites.checked_frame_exact pg.decoded ctx.cfg.policy ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply 0 (MatchJSON.sum ctx.options.phases 0)
    (Clock.valid_clock _ valid).2
  dsimp only [ctx,config] at bytes
  simp only [issue,clk,Bind.bind,Option.bind_some,bytes,GuardSites.script_exact pg.decoded]
  rfl

theorem run_iff :
    run pg p limits svc argv fs io raw = some (l,pk) ↔
      ∃ draft, generate pg.image p (PinDelta.authority limits) svc argv fs raw = some (l,draft) ∧
        pk = packet pin l draft io := by
  constructor
  · intro ok
    obtain ⟨⟨start,data⟩,made,last⟩ := Option.bind_eq_some_iff.mp ok
    have sound := issue_exact pg start data io (RouteEnvelope.valid made).2.1
    simp only [sound,Bind.bind,Option.bind_some] at last
    change some (start,packet pin start data io) = some (l,pk) at last
    cases last
    exact ⟨data,made,rfl⟩
  · rintro ⟨data,made,rfl⟩
    simp only [run,made,Bind.bind,Option.bind_some,issue_exact pg l data io
      (RouteEnvelope.valid made).2.1]
    rfl

theorem observed (pg : Program pin) (l : Launch) (d : Draft) (io : Emit.Service) :
    Emit.observe (packet pin l d io).result.trace = some (proposal pin l d) ↔
      (io (Emit.body l.val.fields.options.json) (proposal pin l d).out).fault = none ∧
      (io (Emit.body l.val.fields.options.json) (proposal pin l d).out).bytes
        (proposal pin l d).out = (proposal pin l d).out := by
  have eq := Delivery.delivered_iff pg.image.delivery (config pin l d).options d.reply
    (render pin l d) io
  rw [Delivery.script_exact] at eq
  exact eq

theorem check_iff :
    check pg p limits svc argv fs io raw file claim = true ↔
      ∃ start data, generate pg.image p (PinDelta.authority limits) svc argv fs raw =
        some (start,data) ∧ file = data.file ∧ claim = proposal pin start data ∧
        Emit.observe (packet pin start data io).result.trace = some claim := by
  unfold check
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i start data h
      obtain ⟨made,bytes⟩ := RouteEnvelope.read_iff.mp h
      obtain ⟨rfl,receipt⟩ := (ProcessClaim.receipt_iff _ _ _ _).mp ok
      exact ⟨start,data,made,bytes,rfl,(observed pg _ _ _).mpr receipt⟩
  · rintro ⟨start,data,made,bytes,rfl,sent⟩
    rw [RouteEnvelope.read_iff.mpr ⟨made,bytes⟩]
    exact (ProcessClaim.receipt_iff _ _ _ _).mpr ⟨rfl,(observed pg _ _ _).mp sent⟩

theorem delivered_iff :
    check pg p limits svc argv fs io raw file claim = true ↔
      ∃ start result, run pg p limits svc argv fs io raw = some (start,result) ∧
        file = result.file ∧ claim = result.proposed (env pin start).options ∧
        Emit.observe result.result.trace = some claim := by
  rw [check_iff]
  constructor
  · rintro ⟨start,data,made,bytes,equal,sent⟩
    exact ⟨start,packet pin start data io,run_iff.mpr ⟨data,made,rfl⟩,bytes,equal,sent⟩
  · rintro ⟨start,result,run,bytes,equal,sent⟩
    obtain ⟨data,made,rfl⟩ := run_iff.mp run
    exact ⟨start,data,made,bytes,equal,sent⟩

theorem unique {other : ByteArray} {second : MatchCLI.Process}
    (one : check pg p limits svc argv fs io raw file claim = true)
    (two : check pg p limits svc argv fs io raw other second = true) :
    file = other ∧ claim = second := by
  obtain ⟨_,_,made,bytes,out,_⟩ := check_iff.mp one
  obtain ⟨_,_,again,raw',out',_⟩ := check_iff.mp two
  cases made.symm.trans again
  exact ⟨bytes.trans raw'.symm,out.trans out'.symm⟩

open MatchCLI (utf)
open MatchJSON (Text lit quoted)
open RouteEnvelope (erase)

def Formats (pin : Canonical.Capture) (l : Launch) (d : Draft) (out : MatchCLI.Process) : Prop :=
  let ctx := config pin l d
  let opts := ctx.options
  let r := d.reply
  out.code = Publication.code opts r ∧ out.err = ByteArray.empty ∧
  (opts.json = false → opts.stats = false → r.verdict.isSome = true →
    out.out = utf (Rendering.heading d.request r) ∧
      ∀ word, out.out = utf (RenderSites.witnessHeading d.request r word) ↔ r.witness = some word) ∧
  (opts.json = false → (opts.stats || r.verdict.isNone) = true →
    out.out = utf ((Rendering.heading d.request r ++
      Rendering.statistics (Rendering.settings ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat)
        d.built r) ++ (MatchText.timing opts.phases opts.rendering ++ ['\n']))) ∧
  (opts.json = true → ∀ word, r.witness = some word → ∃ pre post : Text,
    out.out = utf (pre ++ (lit "\n  \"witness\": {\n    \"value\": " ++ (quoted word ++ post))))

theorem formats (pg : Program pin) (l : Launch) (d : Draft) :
    Formats pin l d (proposal pin l d) := by
  let ctx := config pin l d
  have guarded := GuardSites.frame_exact pg.decoded ctx.cfg.policy ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply
  have original := RenderSites.frame_exact pg.image.text ctx.cfg.policy ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro text plain done
    refine ⟨CommandTrace.Guard.compact text plain done,?_⟩
    intro word
    have iff := GuardSites.witness_iff pg.decoded ctx.cfg.policy ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply word text plain done
    rw [guarded,Option.some.injEq] at iff
    exact iff
  · intro text more
    have eq := RenderSites.detailed_frame pg.image.text ctx.cfg.policy ctx.cfg.cap.toNat
      ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply text more
    have showAll : (ctx.options.json || ctx.options.stats || d.reply.verdict.isNone) = true := by
      change ctx.options.json = false at text
      simp only [text,Bool.false_or]
      exact more
    exact (CommandTrace.Guard.preserved showAll).trans (Option.some.inj (original.symm.trans eq))
  · intro js word found
    obtain ⟨pre,post,eq⟩ := RenderSites.json_witness_bytes pg.image.text ctx.cfg.policy
      ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply word js found
    have showAll : (ctx.options.json || ctx.options.stats || d.reply.verdict.isNone) = true := by
      change ctx.options.json = true at js
      simp [js]
    exact ⟨pre,post,(CommandTrace.Guard.preserved showAll).trans (Option.some.inj (original.symm.trans eq))⟩

theorem changed_iff (pg : Program pin) (l : Launch) (d : Draft) :
    let ctx := config pin l d
    Publication.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.options
      d.request d.built d.reply ≠ (proposal pin l d).out ↔
    ctx.options.json = false ∧ ctx.options.stats = false ∧ d.reply.verdict.isSome = true ∧
      ∃ word, d.reply.witness = some word ∧ ¬ MatchText.Absent MatchText.slot word.toList := by
  let ctx := config pin l d
  have h := GuardSites.changes_iff pg.decoded ctx.cfg.policy ctx.cfg.cap.toNat
    ctx.cfg.deadline.toNat ctx.options d.request d.built d.reply
  rw [(linked pg).2.2.1,RenderSites.frame_exact pg.image.text,GuardSites.frame_exact pg.decoded,
    ne_eq,Option.some.injEq] at h
  exact h

/-- The old packet appears as a proof witness for the existing analysis
contract. None of its output bytes are accepted on that basis. -/
theorem original_language
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S) :
    check pg p limits svc argv fs io raw file claim = true ↔
      ∃ start, ∃ result : Packet, SourceDelivery.Account pg.image p (PinDelta.authority limits)
        svc argv fs fmt Emit.good raw file (result.proposed (env pin start).options) start result ∧
      Explains (PinDelta.authority limits) start result file ∧
      claim = proposal pin start (erase result) ∧ Formats pin start (erase result) claim ∧
      Emit.observe (packet pin start (erase result) io).result.trace = some claim := by
  rw [check_iff]
  constructor
  · rintro ⟨start,data,made,rfl,rfl,sent⟩
    obtain ⟨result,rfl,acc⟩ := RouteEnvelope.account clap fmt made
    exact ⟨start,result,acc,explains acc,rfl,formats pg _ _,sent⟩
  · rintro ⟨start,result,acc,_,eq,_,sent⟩
    exact ⟨start,erase result,RouteEnvelope.generate_iff.mpr ⟨acc.1,result,acc.2.1,rfl⟩,
      acc.2.2.1,eq,sent⟩

theorem stale {a : SourceDelivery.Authority}
    (clap : ∀ fields, Flags.recognize argv = some fields → svc.parseFrom argv = some fields)
    (fmt : MatchRelG3CliEndpoint.Format I S) (old : Explains a l pk file)
    (binding : a.pins = PinDelta.previous) :
    check pg p limits svc argv fs io raw file claim = false := by
  by_contra h
  obtain ⟨_,_,_,fresh,_⟩ := (original_language clap fmt).mp (Bool.eq_true_of_not_eq_false h)
  exact PinDelta.distinct (binding.symm.trans (same_problem old fresh).2.2.2.2.1)

end RegexRel.SourceRelation.Checked.GuardedProcess
