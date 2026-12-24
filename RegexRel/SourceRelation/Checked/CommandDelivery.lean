module

public import RegexRel.SourceRelation.Checked.InterruptedProcess

@[expose] public section
namespace RegexRel.SourceRelation.Checked.Command42

open SourceMatch
open Emit (Fault Receipt Site Stop)

/-- At the aggregate `_print` boundary the configuration header either
returns after accepting the whole frame or aborts after accepting a prefix.
The final write also records short visibility when the call returns. -/
inductive HeaderReceipt where
  | delivered
  | abort (fault : Fault) (count : Nat)

def HeaderReceipt.receipt : HeaderReceipt → Receipt
  | .delivered => .delivered
  | .abort f n => .abort f n

structure Writes where
  header : ByteArray → HeaderReceipt
  body : Emit.Service

def Writes.service (io : Writes) : Emit.Service
  | .header, frame => (io.header frame).receipt
  | site, frame => io.body site frame

def outputSite (stdout json : Bool) : Site :=
  if stdout then Emit.body json else .diagnostic

def writeScript (header : Option ByteArray) (frame : ByteArray) (stdout json : Bool)
    (code : UInt8) : Emit.Script :=
  Emit.before header.isSome (header.getD .empty) fun _ =>
    .step (.write (outputSite stdout json) frame) fun _ => .exit code

structure Delivered where
  seen : Delivery.Seen
  complete : Bool

abbrev Delivered.stdout (r : Delivered) : ByteArray := r.seen.out
abbrev Delivered.stderr (r : Delivered) : ByteArray := r.seen.err
abbrev Delivered.stop (r : Delivered) : Stop := r.seen.stop

/-- Signed subprocess status. A generic panic has no recorded native status
in `InterruptedProcess`. Hook output is separate from command writes. -/
def Delivered.exit (r : Delivered) : Option Int :=
  match r.stop with
  | .exit code => some code.toNat
  | .abort .brokenPipe | .abort .otherWrite => some (-6)
  | _ => none

theorem Delivered.exit_recorded (r : Delivered) (thread : Nat) :
    r.exit = (InterruptedProcess.observe thread r.seen).map (·.status) := by
  obtain ⟨⟨stop, out, err⟩, complete⟩ := r
  cases stop with
  | exit | unavailable => rfl
  | abort f => cases f <;> rfl

def Delivered.process (r : Delivered) : Option MatchCLI.Process :=
  if r.complete then r.seen.process else none

def writeBody (io : Writes) (frame : ByteArray) (stdout json : Bool) (code : UInt8) : Delivered :=
  let r := io.body (outputSite stdout json) frame
  ⟨Delivery.commit stdout code frame r,
    r.fault.isNone && decide (Delivery.count frame.size r = frame.size)⟩

def deliver (io : Writes) (header : Option ByteArray) (frame : ByteArray) (stdout json : Bool)
    (code : UInt8) : Delivered :=
  match header with
  | none => writeBody io frame stdout json code
  | some bytes =>
    match io.header bytes with
    | .delivered =>
      let rest := writeBody io frame stdout json code
      {rest with seen := Delivery.prepend bytes rest.seen}
    | .abort f n => ⟨⟨.abort f, bytes.extract 0 n, .empty⟩, false⟩

def stdoutFrame (header : Option ByteArray) (frame : ByteArray) (stdout : Bool) : ByteArray :=
  header.getD .empty ++ (if stdout then frame else .empty)

def stderrFrame (frame : ByteArray) (stdout : Bool) : ByteArray :=
  if stdout then .empty else frame

def BytePrefix (initial whole : ByteArray) : Prop := ∃ tail, initial ++ tail = whole

def HeaderAccepted (io : Writes) (header : Option ByteArray) : Prop :=
  ∀ bytes, header = some bytes → io.header bytes = .delivered

theorem deliver_trace (io : Writes) (header : Option ByteArray) (frame : ByteArray)
    (stdout json : Bool) (code : UInt8) :
    (deliver io header frame stdout json code).seen =
      Delivery.seen (Emit.play io.service (writeScript header frame stdout json code)) := by
  have bodyTrace : (writeBody io frame stdout json code).seen = Delivery.seen
      (Emit.play io.service (.step (.write (outputSite stdout json) frame) fun _ => .exit code)) := by
    cases h : io.body (outputSite stdout json) frame <;> cases stdout <;> cases json <;>
      simp [outputSite, Emit.body] at h <;>
      simp [writeBody, outputSite, Emit.body, Emit.play, Emit.response, Delivery.seen,
        Delivery.commit, Writes.service, Emit.Trace.push, Emit.stream, Receipt.fault,
        Site.channel, h, ByteArray.append_empty]
  cases header with
  | none => exact bodyTrace
  | some bytes =>
    cases head : io.header bytes with
    | delivered =>
      simp [deliver, writeScript, Emit.before, Emit.play, Emit.response, Writes.service,
        HeaderReceipt.receipt, Delivery.seen, Delivery.prepend, bodyTrace, Emit.Trace.push,
        Emit.stream, Receipt.fault, Receipt.bytes, Site.channel, head]
    | abort f n =>
      simp [deliver, writeScript, Emit.before, Emit.play, Emit.response, Writes.service,
        HeaderReceipt.receipt, Delivery.seen, Emit.stream, Receipt.fault, Receipt.bytes,
        Site.channel, head, ByteArray.append_empty]

theorem deliver_complete_iff (io : Writes) (header : Option ByteArray) (frame : ByteArray)
    (stdout json : Bool) (code : UInt8) :
    (deliver io header frame stdout json code).complete = true ↔
      HeaderAccepted io header ∧
      let r := io.body (outputSite stdout json) frame
      r.fault = none ∧ r.bytes frame = frame := by
  have returned := fun (r : Receipt) => show
      (r.fault.isNone && decide (Delivery.count frame.size r = frame.size)) = true ↔
        r.fault = none ∧ r.bytes frame = frame by
    simp [Delivery.full_iff_count]
  cases header with
  | none => simpa [deliver, writeBody, HeaderAccepted] using returned (io.body (outputSite stdout json) frame)
  | some bytes =>
    cases h : io.header bytes with
    | delivered => simpa [deliver, h, writeBody, HeaderAccepted] using returned (io.body (outputSite stdout json) frame)
    | abort => simp [deliver, h, HeaderAccepted]

theorem deliver_exact (io : Writes) (header : Option ByteArray) (frame : ByteArray)
    (stdout json : Bool) (code : UInt8) :
    let r := deliver io header frame stdout json code
    BytePrefix r.stdout (stdoutFrame header frame stdout) ∧
    BytePrefix r.stderr (stderrFrame frame stdout) ∧
    (r.complete = true → r.stdout = stdoutFrame header frame stdout ∧
      r.stderr = stderrFrame frame stdout ∧ r.stop = .exit code ∧ r.exit = some code.toNat) := by
  have complete := deliver_complete_iff io header frame stdout json code
  obtain ⟨tail, acceptedFrame⟩ := Emit.committed_prefix frame (io.body (outputSite stdout json) frame)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · cases header with
    | none =>
      cases stdout
      · exact ⟨.empty, by simp [deliver, writeBody, Delivery.commit, stdoutFrame]⟩
      · exact ⟨tail, by simpa [deliver, writeBody, Delivery.commit, stdoutFrame] using acceptedFrame⟩
    | some bytes =>
      cases h : io.header bytes with
      | abort f n =>
        obtain ⟨rest, accepted⟩ := Emit.committed_prefix bytes (.abort f n)
        exact ⟨rest ++ (if stdout then frame else .empty), by
          simp only [deliver, h, stdoutFrame, Option.getD_some, ← ByteArray.append_assoc]
          rw [show bytes.extract 0 n ++ rest = bytes from accepted]⟩
      | delivered =>
        cases stdout
        · exact ⟨.empty, by simp [deliver, h, writeBody, Delivery.prepend, Delivery.commit, stdoutFrame]⟩
        · refine ⟨tail, ?_⟩
          simp only [deliver, h, writeBody, Delivery.prepend, Delivery.commit, stdoutFrame,
            Delivered.stdout, Option.getD_some, ↓reduceIte, ByteArray.append_assoc, acceptedFrame]
  · cases header with
    | none =>
      cases stdout
      · exact ⟨tail, by simpa [deliver, writeBody, Delivery.commit, stderrFrame] using acceptedFrame⟩
      · exact ⟨.empty, by simp [deliver, writeBody, Delivery.commit, stderrFrame]⟩
    | some bytes =>
      cases h : io.header bytes with
      | abort => exact ⟨stderrFrame frame stdout, by simp [deliver, h, Delivered.stderr]⟩
      | delivered =>
        cases stdout
        · exact ⟨tail, by simpa [deliver, h, writeBody, Delivery.prepend, Delivery.commit, stderrFrame] using acceptedFrame⟩
        · exact ⟨.empty, by simp [deliver, h, writeBody, Delivery.prepend, Delivery.commit, stderrFrame]⟩
  · intro full
    obtain ⟨head, returned, allBytes⟩ := complete.mp full
    cases header with
    | none =>
      simp [deliver, writeBody, Delivery.commit, stdoutFrame, stderrFrame, Delivered.exit,
        returned, allBytes]
    | some bytes =>
      simp [deliver, head bytes rfl, writeBody, Delivery.prepend, Delivery.commit, stdoutFrame,
        stderrFrame, Delivered.exit, returned, allBytes]

theorem deliver_process (io : Writes) (header : Option ByteArray) (frame : ByteArray)
    (stdout json : Bool) (code : UInt8) :
    let r := deliver io header frame stdout json code
    r.process = if r.complete then
      some ⟨code, stdoutFrame header frame stdout, stderrFrame frame stdout⟩ else none := by
  dsimp only
  rw [Delivered.process]
  split
  · rename_i h
    obtain ⟨out, err, stop, _⟩ := (deliver_exact io header frame stdout json code).2.2 h
    simp only [Delivery.Seen.process, stop, out, err]
  · rfl

end RegexRel.SourceRelation.Checked.Command42
