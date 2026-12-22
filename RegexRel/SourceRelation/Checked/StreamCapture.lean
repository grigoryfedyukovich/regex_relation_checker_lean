module

public import RegexRel.SourceRelation.Checked.StreamLimit
public import RegexRel.SourceRelation.Checked.DeviceProfile

/-! Native Linux file-limit receipts. A failure of a stdout write reaches
the default panic hook on healthy stderr. A failing stderr cannot append
that hook to the full file. Neither the thread number nor a division into
header and body bytes is an input to the reader. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.StreamCapture
open SourceMatch
open InterruptedProcess (Native diagnostic)
open AuxiliarySink (Hook)
open StreamLimit (send cut writeAll flatten)

def reason := "File too large (os error 27)"

inductive Port where
  | stdout (tid : Nat)
  | stderr
  deriving DecidableEq, Repr

def panicThread (bs : ByteArray) : Option Nat := do
  let n ← DeviceProfile.readThread bs
  guard (0 < n ∧ n < 2^64 ∧ bs = diagnostic n reason)
  return n

theorem panic_iff (bs : ByteArray) (n : Nat) :
    panicThread bs = some n ↔ 0 < n ∧ n < 2^64 ∧ bs = diagnostic n reason := by
  constructor
  · unfold panicThread
    intro h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,g,e⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj e
    simpa [guard] using g
  · rintro ⟨pos,lt,rfl⟩
    change n < 18446744073709551616 at lt
    simp [panicThread,DeviceProfile.thread_read _ _ lt,pos,lt]

def recover (n : Native) : Option Port :=
  if n.status = -6 then
    match panicThread n.err with
    | some t => some (.stdout t)
    | none => if n.out = .empty then some .stderr else none
  else none

theorem stdout_iff (n : Native) (t : Nat) :
    recover n = some (.stdout t) ↔ n.status = -6 ∧ 0 < t ∧ t < 2^64 ∧
      n.err = diagnostic t reason := by
  rw [← panic_iff]
  unfold recover
  split
  · cases h : panicThread n.err <;> simp_all
  · simp_all

theorem stderr_iff (n : Native) :
    recover n = some .stderr ↔ n.status = -6 ∧ n.out = .empty ∧ panicThread n.err = none := by
  unfold recover
  split
  · cases h : panicThread n.err <;> simp_all
  · simp_all

def Port.thread : Port → Nat
  | .stdout n => n
  | .stderr => 0

def Port.hook : Port → Hook
  | .stdout _ => .stderrAvailable
  | .stderr => .stderrUnavailable

def Port.bytes (p : Port) (n : Native) :=
  match p with
  | .stdout _ => n.out
  | .stderr => n.err

/-- The earlier model distinguishes stdout and diagnostic errors but
groups both EFBIG and ENOSPC into otherWrite. Only its synthetic hook
adapter needs the earlier wording. The observed hook must say EFBIG. -/
def Port.model (p : Port) (n : Native) : Native :=
  match p with
  | .stdout thread => ⟨-6,n.out,diagnostic thread DeviceProfile.Failure.full.reason⟩
  | .stderr => n

theorem restore_stdout {n : Native} {t : Nat} (h : recover n = some (.stdout t)) :
    let copy := (Port.stdout t).model n
    copy.out = n.out ∧ copy.status = n.status ∧
      ({copy with err := diagnostic t reason} : Native) = n := by
  obtain ⟨st,_,_,err⟩ := (stdout_iff n t).mp h
  simp [Port.model,← st,← err]

def Port.service (p : Port) (n : Native) (h : ByteArray) : Emit.Service :=
  match p with
  | .stdout _ => StreamLimit.service n.out.size h.size
  | .stderr => fun s b => if s = .diagnostic then send n.err.size b else .delivered

theorem stderr_receipt (n : Native) (h b : ByteArray) :
    (Port.stderr.service n h .diagnostic b = .abort .otherWrite n.err.size ∧
       (Port.stderr.service n h .diagnostic b).bytes b = n.err) ↔ cut b n.err = true := by
  simp [Port.service,StreamLimit.sent,StreamLimit.failed,StreamLimit.cut_iff]

theorem header_receipt (n : Native) (t : Nat) (h : ByteArray) :
    ((Port.stdout t).service n h .header h = .abort .otherWrite n.out.size ∧
       ((Port.stdout t).service n h .header h).bytes h = n.out) ↔ cut h n.out = true := by
  simp [Port.service,StreamLimit.service,StreamLimit.sent,StreamLimit.failed,StreamLimit.cut_iff]

theorem body_receipt (n : Native) (t : Nat) (h b : ByteArray) (json : Bool)
    (paid : h.size ≤ n.out.size) :
    (((Port.stdout t).service n h (Emit.body json) b).fault = some .otherWrite ∧
       h ++ ((Port.stdout t).service n h (Emit.body json) b).bytes b = n.out) ↔
        cut (h ++ b) n.out = true := by
  unfold Port.service
  rw [StreamLimit.report_abort _ _ _ _ paid,StreamLimit.body_bytes _ _ _ _ paid,
    StreamLimit.cut_iff]

/-- Full output from an unlimited replay, with the computed common header
separated before inferring a cut in the report. -/
def splitFrames (p : Port) (h : ByteArray) (full : Native) : Option (List ByteArray) := do
  guard (0 ≤ full.status ∧ full.status ≤ 255)
  match p with
  | .stderr =>
    guard (full.out = .empty)
    return [full.err]
  | .stdout _ =>
    let b := full.out.extract h.size full.out.size
    guard (full.err = .empty ∧ full.out = h ++ b)
    return [h,b]

theorem split_exact (p : Port) (h : ByteArray) (n : Native) (bs : List ByteArray)
    (ok : splitFrames p h n = some bs) :
    flatten bs = p.bytes n ∧ 0 ≤ n.status ∧ n.status ≤ 255 := by
  unfold splitFrames at ok
  obtain ⟨_,g,tail⟩ := Option.bind_eq_some_iff.mp ok
  have status : 0 ≤ n.status ∧ n.status ≤ 255 := by
    by_contra no
    simp [guard,no] at g
  refine ⟨?_,status⟩
  cases p with
  | stderr =>
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj e
    simp [flatten,Port.bytes]
  | stdout t =>
    obtain ⟨_,check,e⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj e
    have eq : n.err = .empty ∧ n.out = h ++ n.out.extract h.size n.out.size := by
      by_contra no
      simp [guard,no] at check
    simpa only [flatten,Port.bytes,ByteArray.append_empty] using eq.2.symm

end RegexRel.SourceRelation.Checked.StreamCapture
