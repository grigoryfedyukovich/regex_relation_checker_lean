module

public import RegexRel.SourceRelation.Checked.VerifiedRoute

/-! A record for the configuration write and a record for the report.
Both command images use the same write schedule. The attempted frames can
differ. A count refers to bytes and can end in the middle of a scalar.
The exact visibility boundary is the shortest unequal pair of prefixes. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.WritePair

open SourceMatch RelationEvidence
open HeaderRoute (Launch)
open RouteEnvelope (Draft erase)
open MeteredRoute (Price)
open PinTransport (earlier oldPacket extend)
open RustNfaBackend (BackendReport)
open Emit (Receipt Fault)

set_option maxHeartbeats 500000
set_option maxRecDepth 16000

structure Writes where
  header : Receipt
  report : Receipt
  deriving DecidableEq

def serve (w : Writes) : Emit.Service
  | .header, _ => w.header
  | _, _ => w.report

def full : Writes := ⟨.delivered,.delivered⟩

theorem full_service : serve full = Emit.good := by
  funext site frame
  cases site <;> rfl

theorem report_service (w : Writes) (json : Bool) (frame : ByteArray) :
    serve w (Emit.body json) frame = w.report := by
  cases json <;> rfl

def outcome (r : Receipt) (code : UInt8) : Emit.Stop :=
  match r.fault with
  | some f => .abort f
  | none => .exit code

def visible (w : Writes) (early : Bool) (l : Launch) (code : UInt8)
    (frame : ByteArray) : Delivery.Seen :=
  ⟨outcome w.report code,
    (if early then w.header.bytes l.header else ByteArray.empty) ++ w.report.bytes frame,
    ByteArray.empty⟩

theorem visible_iff (w : Writes) (early : Bool) (l : Launch) (code : UInt8) (x y : ByteArray) :
    visible w early l code x = visible w early l code y ↔
      w.report.bytes x = w.report.bytes y := by
  simp [visible, ByteArray.append_right_inj]

theorem play (w : Writes) (early : Bool) (l : Launch) (opts : Publication.Options)
    (r : BackendReport) (frame : ByteArray) (d : Draft) :
    IntegratedRoute.result early l (serve w)
      ⟨d.file,d.clock,frame,⟨d.request,d.built,r,Emit.play (serve w) (Publication.script opts r frame)⟩⟩ =
    visible w early l (Publication.code opts r) frame := by
  cases early <;> cases hr : w.report <;>
    simp [IntegratedRoute.result,visible,outcome,HeaderRoute.continued,
      Delivery.seen,Publication.script,Emit.play,Emit.response,report_service,hr,Emit.Trace.push,
      Emit.stream,Receipt.fault,Emit.body_stdout,ByteArray.empty_append]
  all_goals simp [Emit.Site.channel,serve]

theorem aborted (w : Writes) (opts : Publication.Options) (r : BackendReport)
    (frame : ByteArray) (f : Fault) (n : Nat) (h : w.report = .abort f n) :
    Emit.play (serve w) (Publication.script opts r frame) =
      ⟨[(.analyze,.delivered),(.render opts.json,.delivered),
        (.write (Emit.body opts.json) frame,.abort f n)],.abort f⟩ := by
  simp [Publication.script,Emit.play,Emit.response,report_service,h,Emit.Trace.push,Receipt.fault]

theorem prefix_mono {x y : ByteArray} {n m : Nat} (le : n ≤ m)
    (h : x.extract 0 n ≠ y.extract 0 n) : x.extract 0 m ≠ y.extract 0 m := by
  intro same
  have cut := congrArg (fun b : ByteArray => b.extract 0 n) same
  simp only [ByteArray.extract_extract,Nat.zero_add,min_eq_left le] at cut
  exact h cut

theorem extract_full {x : ByteArray} {n : Nat} (le : x.size ≤ n) : x.extract 0 n = x := by
  have h := congrArg (fun b : ByteArray => b.extract 0 n) (ByteArray.extract_zero_size (b := x))
  simp only [ByteArray.extract_extract,Nat.zero_add,min_eq_right le] at h
  exact h.symm.trans ByteArray.extract_zero_size

def First (x y : ByteArray) (n : Nat) : Prop :=
  0 < n ∧ n ≤ max x.size y.size ∧
    ∀ m, x.extract 0 m ≠ y.extract 0 m ↔ n ≤ m

theorem first_iff (x y : ByteArray) : x ≠ y ↔ ∃ n, First x y n := by
  constructor
  · intro diff
    have boundary : x.extract 0 (max x.size y.size) ≠ y.extract 0 (max x.size y.size) := by
      rw [extract_full (le_max_left ..),extract_full (le_max_right ..)]
      exact diff
    have existsCut : ∃ n, x.extract 0 n ≠ y.extract 0 n := ⟨_,boundary⟩
    have changed := Nat.find_spec existsCut
    refine ⟨Nat.find existsCut,?_,Nat.find_min' existsCut boundary,
      fun _ => ⟨Nat.find_min' existsCut,fun le => prefix_mono le changed⟩⟩
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero] at changed
    simp at changed
  · rintro ⟨n,_,_,h⟩ rfl
    exact (h n).mpr le_rfl rfl

theorem first_unique {x y : ByteArray} {n m : Nat} (a : First x y n) (b : First x y m) : n = m :=
  Nat.le_antisymm ((a.2.2 m).mp ((b.2.2 m).mpr le_rfl)) ((b.2.2 n).mp ((a.2.2 n).mpr le_rfl))

def exposed (n : Nat) : Receipt → Prop
  | .delivered => True
  | .short m | .abort _ m => n ≤ m

theorem visible_change (w : Writes) (early : Bool) (l : Launch) (code : UInt8) (x y : ByteArray) :
    visible w early l code x ≠ visible w early l code y ↔
    ∃ n, First x y n ∧ exposed n w.report := by
  rw [ne_eq,visible_iff]
  constructor
  · intro diff
    obtain ⟨n,h⟩ := (first_iff x y).mp (fun eq => diff (congrArg (fun b => w.report.bytes b) eq))
    refine ⟨n,h,?_⟩
    cases r : w.report <;> rw [r] at diff
    · trivial
    · exact (h.2.2 _).mp diff
    · exact (h.2.2 _).mp diff
  · rintro ⟨n,h,cut⟩
    cases r : w.report <;> rw [r] at cut
    · exact (first_iff x y).mpr ⟨n,h⟩
    · exact (h.2.2 _).mpr cut
    · exact (h.2.2 _).mpr cut

variable {pin : Canonical.Capture}

def before (w : Writes) (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch)
    (p : Price) (s : Observed.Run p.graphs) :=
  CommandTrace.packet (SourceDelivery.base pin (serve w) l.route) (earlier lim l) p.graphs s

def afterWrite (w : Writes) (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch)
    (p : Price) (s : Observed.Run p.graphs) :=
  GuardedProcess.packet pin l.route (erase (ReceiptDetail.packet pin (extend lim) l p s)) (serve w)

theorem compare (pg : GuardedProcess.Program pin) (w : Writes) (early : Bool) (lim : Schema.Limits)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) :
    let d := erase (oldPacket pin lim l p s)
    let prev := IntegratedRoute.result early l (serve w) (before w pin lim l p s)
    let next := IntegratedRoute.result early l (serve w) (afterWrite w pin lim l p s)
    prev.stop = next.stop ∧ prev.err = next.err ∧
    (prev ≠ next ↔ PairedOutput.Collision pin l d ∧
      ∃ n, First (PairedOutput.oldFrame pin l d) (GuardedProcess.render pin l.route d) n ∧
        exposed n w.report) := by
  let d := erase (oldPacket pin lim l p s)
  let opts := (GuardedProcess.config pin l.route d).options
  let x := PairedOutput.oldFrame pin l d
  let y := GuardedProcess.render pin l.route d
  let obs := visible w early l (Publication.code opts d.reply)
  have a : IntegratedRoute.result early l (serve w) (before w pin lim l p s) = obs x :=
    play w early l opts d.reply x d
  have b : IntegratedRoute.result early l (serve w) (afterWrite w pin lim l p s) = obs y :=
    play w early l opts d.reply y (erase (ReceiptDetail.packet pin (extend lim) l p s))
  dsimp only
  rw [a,b]
  refine ⟨rfl,rfl,?_⟩
  have h := visible_change w early l (Publication.code opts d.reply) x y
  exact ⟨fun changed => ⟨(GuardedProcess.changed_iff pg l.route d).mp
    (fun eq => changed (congrArg obs eq)),h.mp changed⟩,fun t => h.mpr t.2⟩

/-- Specialize a frame-dependent device to the observations actually used
at the header and one body. The body site is never the header site. -/
def sample (io : Emit.Service) (l : Launch) (json : Bool) (frame : ByteArray) : Writes :=
  ⟨io .header l.header,io (Emit.body json) frame⟩

theorem locality (io : Emit.Service) (l : Launch) (opts : Publication.Options)
    (reply : BackendReport) (frame : ByteArray) :
    Emit.play io (Publication.script opts reply frame) =
    Emit.play (serve (sample io l opts.json frame)) (Publication.script opts reply frame) := by
  simp only [Publication.script,Emit.play,Emit.response,report_service,sample]

def previousIO (io : Emit.Service) (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch)
    (p : Price) (s : Observed.Run p.graphs) :=
  CommandTrace.packet (SourceDelivery.base pin io l.route) (earlier lim l) p.graphs s

def guardedIO (io : Emit.Service) (pin : Canonical.Capture) (lim : Schema.Limits) (l : Launch)
    (p : Price) (s : Observed.Run p.graphs) :=
  GuardedProcess.packet pin l.route (erase (ReceiptDetail.packet pin (extend lim) l p s)) io

def oldWrites (io : Emit.Service) (pin : Canonical.Capture) (l : Launch) (d : Draft) :=
  sample io l (GuardedProcess.config pin l.route d).options.json (PairedOutput.oldFrame pin l d)

def newWrites (io : Emit.Service) (pin : Canonical.Capture) (l : Launch) (d : Draft) :=
  sample io l (GuardedProcess.config pin l.route d).options.json (GuardedProcess.render pin l.route d)

theorem local_result (io : Emit.Service) (early : Bool) (l : Launch) (opts : Publication.Options)
    (reply : BackendReport) (frame : ByteArray) (d : Draft) :
    let w := sample io l opts.json frame
    let pkt := fun device =>
      (⟨d.file,d.clock,frame,⟨d.request,d.built,reply,
        Emit.play device (Publication.script opts reply frame)⟩⟩ : CommandTrace.Packet)
    IntegratedRoute.result early l io (pkt io) =
      IntegratedRoute.result early l (serve w) (pkt (serve w)) := by
  dsimp only
  rw [locality io l]
  cases early <;> rfl

theorem previous_local (io : Emit.Service) (early : Bool) (lim : Schema.Limits) (l : Launch)
    (p : Price) (s : Observed.Run p.graphs) :
    let d := erase (oldPacket pin lim l p s)
    let w := oldWrites io pin l d
    IntegratedRoute.result early l io (previousIO io pin lim l p s) =
      IntegratedRoute.result early l (serve w) (before w pin lim l p s) := by
  let d := erase (oldPacket pin lim l p s)
  exact local_result io early l (GuardedProcess.config pin l.route d).options d.reply
    (PairedOutput.oldFrame pin l d) d

theorem guarded_local (io : Emit.Service) (early : Bool) (lim : Schema.Limits) (l : Launch)
    (p : Price) (s : Observed.Run p.graphs) :
    let d := erase (oldPacket pin lim l p s)
    let w := newWrites io pin l d
    IntegratedRoute.result early l io (guardedIO io pin lim l p s) =
      IntegratedRoute.result early l (serve w) (afterWrite w pin lim l p s) := by
  let d := erase (oldPacket pin lim l p s)
  exact local_result io early l (GuardedProcess.config pin l.route d).options d.reply
    (GuardedProcess.render pin l.route d) (erase (ReceiptDetail.packet pin (extend lim) l p s))

/-- A deterministic device can turn the renderer defect into different
termination behavior. Equal frames cannot trigger different responses. -/
def rejectFrame (bad : ByteArray) : Emit.Service
  | .header, _ => .delivered
  | _, frame => if frame = bad then .abort .brokenPipe 0 else .delivered

theorem reject_body (json : Bool) (bad frame : ByteArray) :
    rejectFrame bad (Emit.body json) frame =
      if frame = bad then .abort .brokenPipe 0 else .delivered := by
  cases json <;> rfl

theorem stops_iff (pg : GuardedProcess.Program pin) (early : Bool) (lim : Schema.Limits)
    (l : Launch) (p : Price) (s : Observed.Run p.graphs) :
    let d := erase (oldPacket pin lim l p s)
    PairedOutput.Collision pin l d ↔
      ∃ io : Emit.Service, (io .header l.header).fault = none ∧
        (IntegratedRoute.result early l io (previousIO io pin lim l p s)).stop ≠
          (IntegratedRoute.result early l io (guardedIO io pin lim l p s)).stop := by
  let d := erase (oldPacket pin lim l p s)
  let opts := (GuardedProcess.config pin l.route d).options
  let x := PairedOutput.oldFrame pin l d
  let y := GuardedProcess.render pin l.route d
  have a (io : Emit.Service) :
      (IntegratedRoute.result early l io (previousIO io pin lim l p s)).stop =
        outcome (io (Emit.body opts.json) x) (Publication.code opts d.reply) := by
    rw [previous_local]
    exact congrArg Delivery.Seen.stop (play (oldWrites io pin l d) early l opts d.reply x d)
  have b (io : Emit.Service) :
      (IntegratedRoute.result early l io (guardedIO io pin lim l p s)).stop =
        outcome (io (Emit.body opts.json) y) (Publication.code opts d.reply) := by
    rw [guarded_local]
    exact congrArg Delivery.Seen.stop (play (newWrites io pin l d) early l opts d.reply y
      (erase (ReceiptDetail.packet pin (extend lim) l p s)))
  constructor
  · intro h
    have ne : y ≠ x := Ne.symm ((GuardedProcess.changed_iff pg l.route d).mpr h)
    refine ⟨rejectFrame x,rfl,?_⟩
    rw [a,b,reject_body,reject_body,ite_eq_left rfl,ite_eq_right ne]
    simp [outcome,Receipt.fault]
  · rintro ⟨io,_,different⟩
    rw [a,b] at different
    apply (GuardedProcess.changed_iff pg l.route d).mp
    intro eq
    change x = y at eq
    exact different (congrArg (fun z => outcome (io (Emit.body opts.json) z)
      (Publication.code opts d.reply)) eq)

end RegexRel.SourceRelation.Checked.WritePair
