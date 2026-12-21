module

public import RegexRel.SourceRelation.Checked.CheckedExecution

/-! Compare complete observations for two command images at a single
checked draft. The condition for disagreement is a compact decided
witness containing the reserved placeholder. Both streams and the exit
are kept, including any configuration line. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.PairedOutput

open SourceMatch RelationEvidence
open HeaderRoute (Launch)
open RouteEnvelope (Draft env)
open CommandTrace (Packet)
open RustNfaBackend (BackendReport)

set_option maxHeartbeats 360000
set_option maxRecDepth 12000

def prefixBytes (early : Bool) (l : Launch) : ByteArray := if early then l.header else ByteArray.empty

def seen (early : Bool) (l : Launch) (opts : Publication.Options) (out : BackendReport)
    (bytes : ByteArray) : Delivery.Seen :=
  ⟨.exit (Publication.code opts out),prefixBytes early l ++ bytes,ByteArray.empty⟩

theorem seen_iff (early : Bool) (l : Launch) (opts : Publication.Options)
    (out : BackendReport) (a b : ByteArray) :
    seen early l opts out a = seen early l opts out b ↔ a = b := by
  constructor
  · intro h
    exact (ByteArray.append_right_inj (prefixBytes early l)).mp (congrArg Delivery.Seen.out h)
  · exact congrArg (seen early l opts out)

theorem writes (early : Bool) (l : Launch) (opts : Publication.Options)
    (r : BackendReport) (body : ByteArray) (d : Draft) :
    IntegratedRoute.result early l Emit.good
      ⟨d.file,d.clock,body,⟨d.request,d.built,r,Emit.play Emit.good (Publication.script opts r body)⟩⟩ =
    seen early l opts r body := by
  cases early <;> simp [IntegratedRoute.result,seen,prefixBytes,HeaderRoute.continued,
    Delivery.seen,Publication.script,Emit.play,Emit.response,Emit.good,Emit.Trace.push,
    Emit.stream,Emit.Receipt.fault,Emit.body_stdout,Emit.Receipt.bytes,ByteArray.empty_append]
  simp [Emit.Site.channel]

def oldFrame (pin : Canonical.Capture) (l : Launch) (d : Draft) :=
  let ctx := GuardedProcess.config pin l.route d
  Publication.frame ctx.cfg.policy ctx.cfg.cap.toNat ctx.cfg.deadline.toNat ctx.options
    d.request d.built d.reply

def original (pin : Canonical.Capture) (early : Bool) (l : Launch) (d : Draft) :=
  seen early l (GuardedProcess.config pin l.route d).options d.reply (oldFrame pin l d)

def guarded (pin : Canonical.Capture) (early : Bool) (l : Launch) (d : Draft) :=
  seen early l (GuardedProcess.config pin l.route d).options d.reply
    (GuardedProcess.render pin l.route d)

def Collision (pin : Canonical.Capture) (l : Launch) (d : Draft) : Prop :=
  let ctx := GuardedProcess.config pin l.route d
  ctx.options.json = false ∧ ctx.options.stats = false ∧ d.reply.verdict.isSome = true ∧
    ∃ word, d.reply.witness = some word ∧ ¬ MatchText.Absent MatchText.slot word.toList

variable {pin : Canonical.Capture}

theorem changed_iff (pg : GuardedProcess.Program pin) (early : Bool) (l : Launch) (d : Draft) :
    original pin early l d ≠ guarded pin early l d ↔ Collision pin l d := by
  rw [original,guarded,ne_eq,seen_iff]
  exact GuardedProcess.changed_iff pg l.route d

theorem agrees_iff (pg : GuardedProcess.Program pin) (early : Bool) (l : Launch) (d : Draft) :
    original pin early l d = guarded pin early l d ↔ ¬ Collision pin l d := by
  rw [← changed_iff pg early,not_not]

theorem same_exit (early : Bool) (l : Launch) (d : Draft) :
    (original pin early l d).stop = (guarded pin early l d).stop ∧
    (original pin early l d).err = (guarded pin early l d).err := ⟨rfl,rfl⟩

theorem old_packet (early : Bool) (l : Launch) (p : MeteredRoute.Price)
    (s : Observed.Run p.graphs) (c : Context) :
    let pk := CommandTrace.packet (env pin l.route) c p.graphs s
    IntegratedRoute.result early l Emit.good pk = original pin early l (RouteEnvelope.erase pk) := by
  let pk := CommandTrace.packet (env pin l.route) c p.graphs s
  exact writes early l (Observed.configure (env pin l.route) s.timed.trace).options
    pk.result.reply pk.frame (RouteEnvelope.erase pk)

theorem guarded_packet (early : Bool) (l : Launch) (pk : Packet) :
    IntegratedRoute.delivered pin early l Emit.good pk =
      guarded pin early l (RouteEnvelope.erase pk) :=
  writes early l (GuardedProcess.config pin l.route (RouteEnvelope.erase pk)).options
    pk.result.reply (GuardedProcess.render pin l.route (RouteEnvelope.erase pk)) (RouteEnvelope.erase pk)

end RegexRel.SourceRelation.Checked.PairedOutput
