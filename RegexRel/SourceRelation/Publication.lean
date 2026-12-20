module

public import RegexRel.SourceRelation.Dispatch
public import RegexRel.SourceRelation.Rendering
public import RegexRel.RelationModel.Release

@[expose] public section

/-!
The command, status, reply, policy and observed streams refer to the very
same search result. The service is applied only to the calls that occur.
This module starts after ordinary option handling and successful startup,
with configuration printing disabled. The pin theorem covers selected
dispatch and print sites. No claim about native formatter execution is made.
-/
namespace RegexRel.SourceRelation.Publication

open RegexAbsenceCertificate (Prepared prepare)
open RelationModel (Request evaluate Fit)
open SourceMatch
open SourceMatch.Emit (Trace Script Service Receipt Fault play observe body Complete)
open RustNfaBackend (BackendReport)

structure Options where
  json : Bool
  stats : Bool
  ci : MatchCLI.CI
  phases : MatchJSON.Phases
  rendering : Nat

def status : Option Bool → MatchCLI.Status
  | none => .unknown
  | some true => .yes
  | some false => .no

def code (opts : Options) (out : BackendReport) : UInt8 :=
  MatchCLI.exitCode opts.ci (status out.verdict)

def script (opts : Options) (out : BackendReport) (frame : ByteArray) : Script :=
  .step .analyze fun _ =>
    .step (.render opts.json) fun _ =>
      .step (.write (body opts.json) frame) fun _ =>
        .step (.policy opts.ci.rule (status out.verdict)) fun _ =>
          .exit (code opts out)

theorem returned {opts : Options} {out : BackendReport} {frame : ByteArray} {io : Service}
    (ok : (io (body opts.json) frame).fault = none) :
    observe (play io (script opts out frame)) =
      some ⟨code opts out, (io (body opts.json) frame).bytes frame, ByteArray.empty⟩ := by
  cases h : io (body opts.json) frame <;>
    simp [script, play, Emit.response, h, Emit.Trace.push, observe, Emit.stream,
      Emit.body_stdout, Emit.Receipt.fault] at ok ⊢

theorem delivered {opts : Options} {out : BackendReport} {frame : ByteArray} {io : Service}
    (ok : io (body opts.json) frame = .delivered) :
    observe (play io (script opts out frame)) = some ⟨code opts out, frame, ByteArray.empty⟩ := by
  rw [returned (by rw [ok]; rfl), ok]
  rfl

theorem short {opts : Options} {out : BackendReport} {frame : ByteArray} {io : Service} {n : Nat}
    (ok : io (body opts.json) frame = .short n) (lt : n < frame.size) :
    observe (play io (script opts out frame)) =
      some ⟨code opts out, frame.extract 0 n, ByteArray.empty⟩ ∧
    frame.extract 0 n ≠ frame := by
  rw [returned (by rw [ok]; rfl), ok]
  exact ⟨rfl, (Emit.short_size frame lt).2⟩

theorem aborted {opts : Options} {out : BackendReport} {frame : ByteArray} {io : Service}
    {f : Fault} {n : Nat} (bad : io (body opts.json) frame = .abort f n) :
    let trace := play io (script opts out frame)
    trace.stop = .abort f ∧ observe trace = none ∧
      Emit.stream .stdout trace.events = frame.extract 0 n ∧
      Emit.stream .stderr trace.events = ByteArray.empty ∧
      trace.events.length = 3 := by
  simp [script, play, Emit.response, bad, Emit.Trace.push, observe, Emit.stream,
    Emit.body_stdout, Emit.Receipt.fault, Emit.Receipt.bytes]

def frame (p : RegexSourceLanguage.Policy) (cap deadline : Nat) (opts : Options)
    (x : Request) (b : Prepared) (out : BackendReport) : ByteArray :=
  Rendering.bytes x (Rendering.settings p cap deadline) b out opts.json opts.stats opts.phases opts.rendering

structure Result where
  request : Request
  built : Prepared
  reply : BackendReport
  trace : Trace

/-- None means the ordinary admitted route did not apply. Short writes and
aborts remain visible in the trace, even when there is no ordinary exit. -/
def process (p : RegexSourceLanguage.Policy) (resources : RustNfaArena.Resources)
    (args : List String) (cap deadline : Nat) (clock : RustSearchExpand.ObservationSupply)
    (opts : Options) (io : Service) : Option Result := do
  let x ← Dispatch.read args
  let q ← (RelationModel.parse p x).toOption
  let b ← prepare resources q
  let out := evaluate b cap deadline clock
  let bytes := frame p cap deadline opts x b out
  pure ⟨x,b,out,play io (script opts out bytes)⟩

theorem process_exact {p : RegexSourceLanguage.Policy} {rs : RustNfaArena.Resources}
    {args : List String} {cap deadline : Nat} {clock : RustSearchExpand.ObservationSupply}
    {opts : Options} {io : Service} {r : Result}
    (ran : process p rs args cap deadline clock opts io = some r) :
    args = Dispatch.tokens r.request ∧
    (∃ q, RelationModel.parse p r.request = .ok q ∧ prepare rs q = some r.built) ∧
    r.reply = evaluate r.built cap deadline clock ∧
    r.trace = play io (script opts r.reply (frame p cap deadline opts r.request r.built r.reply)) := by
  unfold process at ran
  obtain ⟨x,decode,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨q,hq,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨b,prep,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases read : RelationModel.parse p x with
  | error e => simp [read, Except.toOption] at hq
  | ok y =>
    have eq : y = q := by simpa [read, Except.toOption] using hq
    subst y
    cases Option.some.inj ran
    exact ⟨(Dispatch.read_exact ..).mp decode, ⟨q,read,prep⟩,rfl,rfl⟩

theorem publishes {p : RegexSourceLanguage.Policy} {rs : RustNfaArena.Resources}
    {args : List String} {cap deadline : Nat} {clock : RustSearchExpand.ObservationSupply}
    {opts : Options} {io : Service} {r : Result}
    (wide : 1 ≤ p.wordMax) (bounded : p.maxRepeat ≤ p.wordMax)
    (ran : process p rs args cap deadline clock opts io = some r)
    (sent : io (body opts.json) (frame p cap deadline opts r.request r.built r.reply) = .delivered) :
    args = Dispatch.tokens r.request ∧
    RelationModel.Complete p r.request r.built cap deadline clock r.reply ∧
    observe r.trace = some ⟨code opts r.reply,
      frame p cap deadline opts r.request r.built r.reply, ByteArray.empty⟩ ∧
    (code opts r.reply ≠ 0 ↔ MatchCLI.fails opts.ci.rule (status r.reply.verdict) = true) := by
  obtain ⟨tokens,⟨q,read,prep⟩,same,trace⟩ := process_exact ran
  have call : RelationModel.release p rs r.request cap deadline clock = .ok r.reply :=
    RelationModel.release_ok_iff.mpr ⟨q,r.built,read,prep,same.symm⟩
  obtain ⟨q',b',read',prep',correct⟩ := RelationModel.release_complete wide bounded call
  have eq := Except.ok.inj (read'.symm.trans read)
  subst q'
  have eq := Option.some.inj (prep'.symm.trans prep)
  subst b'
  exact ⟨tokens,correct,trace.symm ▸ delivered sent, MatchCLI.exit_failure ..⟩

theorem rejected_tokens {p : RegexSourceLanguage.Policy} {rs : RustNfaArena.Resources}
    {args : List String} (unrecognized : ∀ x, args ≠ Dispatch.tokens x)
    (cap deadline : Nat) (clock : RustSearchExpand.ObservationSupply) (opts : Options) (io : Service) :
    process p rs args cap deadline clock opts io = none := by
  cases h : process p rs args cap deadline clock opts io with
  | none => rfl
  | some r => exact False.elim (unrecognized _ (process_exact h).1)

theorem non_yes_exit {p : RegexSourceLanguage.Policy} {x : Request} {b : Prepared}
    {cap deadline : Nat} {clock : RustSearchExpand.ObservationSupply} {out : BackendReport}
    (spec : RelationModel.Complete p x b cap deadline clock out)
    (opts : Options) (rule : opts.ci.rule = .nonYes) :
    code opts out = 0 ↔ Fit b.profile cap deadline clock ∧ Request.holds p x := by
  rw [← spec.yes]
  have h := MatchCLI.exit_failure opts.ci (status out.verdict)
  rw [rule] at h
  unfold code
  cases v : out.verdict with
  | none => simp [v, status, MatchCLI.fails] at h; simpa [status] using h
  | some bit => cases bit <;> simp [v, status, MatchCLI.fails] at h ⊢ <;> exact h

end RegexRel.SourceRelation.Publication
