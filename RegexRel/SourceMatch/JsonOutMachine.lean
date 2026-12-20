module

public import RegexRel.SourceMatch.JsonOut
public import RegexRel.SourceMatch.PublishTimes
public import RegexRel.MatchRelG3PublicationWidths

/-! Finite memory checks at the Serde sink, range endpoints and format
operands. Capacity describes the available Vec payload, excluding allocator
and call-frame overhead. A refusal at a chunk boundary describes a fallible
writer service. It does not claim native OOM is recoverable. -/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut
open MatchJSON (Text sum)
open MatchCLI (Reply utf FitsTime)
open MatchRelF3 (jsonBytes jsonDraft)
open MatchRelA4JsonCapacity (intermediate)
open MatchRelA4NumericWidths (MachineReport Fits treeScalars typedLeaf forgetWidth)
open MatchRelA4PrettyJson (report)
open MatchRelG3PublicationWidths (IssueAddressable)
open MatchRelA4PrettyFormatter (writeChunks)

def limited (cap : Nat) (msg : String) : Write := fun buf chunk =>
  if buf.size + (utf chunk).size ≤ cap then collect buf chunk else .error msg

theorem writes_limited (cap : Nat) (msg : String) (buf : ByteArray) (parts : List Text)
    (space : buf.size + (utf parts.flatten).size ≤ cap) :
    Writes (limited cap msg) buf parts := by
  induction parts generalizing buf with
  | nil => trivial
  | cons part rest ih =>
    rw [List.flatten_cons, utf_append, ByteArray.size_append] at space
    constructor
    · exact ite_eq_left (by omega)
    · apply ih
      rw [ByteArray.size_append]
      omega

theorem limited_refuses (cap : Nat) (msg : String) (buf : ByteArray) (parts : List Text)
    (used : buf.size ≤ cap) (short : cap < buf.size + (utf parts.flatten).size) :
    writeChunks (limited cap msg) buf parts = .error msg := by
  induction parts generalizing buf with
  | nil =>
    simp only [List.flatten_nil, utf_nil, ByteArray.size_empty, Nat.add_zero] at short
    omega
  | cons part rest ih =>
    rw [List.flatten_cons, utf_append, ByteArray.size_append] at short
    rw [writeChunks]
    by_cases room : buf.size + (utf part).size ≤ cap
    · have ok : limited cap msg buf part = .ok (buf ++ utf part) := ite_eq_left room
      rw [ok]
      exact ih _ (by rwa [ByteArray.size_append]) (by rw [ByteArray.size_append]; omega)
    · have no : limited cap msg buf part = .error msg := ite_eq_right room
      rw [no]
      rfl

variable (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply)

theorem limited_ok (old cap : Nat) (msg : String)
    (room : (utf (jsonDraft b m r old)).size ≤ cap) :
    WriterOk (limited cap msg) (invocation b m r old) := by
  obtain ⟨parts,steps,eq⟩ := chunks_exact b m r old
  intro other also
  cases Option.some.inj (also.symm.trans steps)
  apply writes_limited
  simpa only [eq, ByteArray.size_empty, Nat.zero_add] using room

theorem limited_run (old cap : Nat) (msg : String) :
    run (limited cap msg) (invocation b m r old) =
      if (utf (jsonDraft b m r old)).size ≤ cap then render b m r old
      else some (.error (serdeError msg)) := by
  split
  · rename_i room
    rw [run_exact _ _ _ _ _ (limited_ok b m r old cap msg room), render_exact]
  · rename_i no
    apply serialization_error
    obtain ⟨parts,steps,eq⟩ := chunks_exact b m r old
    rw [serialize,steps]
    exact limited_refuses cap msg _ parts (Nat.zero_le _) (by
      simpa only [eq, ByteArray.size_empty, Nat.zero_add] using Nat.lt_of_not_ge no)

def display128 (n : Nat) : Text :=
  MatchRelA4Numeric.u128Digits MatchRelA4Numeric.pinned (BitVec.ofNat 128 n).toNat

theorem display_exact {n : Nat} (h : n < 2^128) :
    display128 n = MatchRelA4Numeric.numericBytes n := by
  rw [display128, MatchRelA4Numeric.numeric_bytes_exact,
    MatchRelA4Numeric.u128_digits_exact _ (BitVec.isLt _)]
  exact congrArg MatchJSON.dec (Nat.mod_eq_of_lt h)

theorem display_calls (time : FitsTime (.result r)) :
    ∀ n ∈ MatchRelA4TimingDisplay.PatchReads r,
      display128 n = MatchRelA4Numeric.numericBytes n := by
  intro n read
  apply display_exact
  have width := MatchRelA4TimingDisplay.display_read_width r time n read
  exact width ▸ (BitVec.ofNat 128 n).isLt

def draftScalars (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) :=
  treeScalars 8 false (report (invocation b m r 0))

structure Widths (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) : Prop where
  lossless : ((draftScalars b m r).map typedLeaf).map forgetWidth = draftScalars b m r
  decimal : ∀ n ∈ MatchRelA4TimingDisplay.PatchReads r,
    display128 n = MatchRelA4Numeric.numericBytes n
  time : FitsTime (.result r)
  wire : render b m r 0 = some (.ok (jsonBytes b m r))

theorem widths (typed : MachineReport r) (time : FitsTime (.result r)) : Widths b m r := by
  refine ⟨?_, display_calls r time,time, (render_success_iff ..).mpr ⟨time,rfl⟩⟩
  apply MatchRelA4NumericWidths.width_roundtrip (invocation b m r 0) typed rfl
  have upper := (MatchJSON.elapsed_monotone (MatchText.metrics r).2.1 0
    (MatchText.metrics r).2.2).2 (Nat.zero_le _)
  rw [MatchText.elapsed_metrics] at upper
  exact upper.trans_lt time

theorem normal_widths {j : MatchConfig.Job} {receipt : MatchRelG3Domain.Receipt}
    {sel : RegexConfig.Selection} {t : Public.Time} {ext : RegexConfig.Error → String} {ns : Nat}
    (platform : 100000 ≤ j.rs.wordMax) (typed : MatchConfig.Typed j.rs.wordMax j.flags)
    (target : j.rs.wordMax < 2^64) (size : j.subject.utf8ByteSize < 2^64)
    (cert : MatchRelG3Domain.Certified ext j sel (Builtin.session t sel) t.worker receipt)
    (valid : t.Valid j.subject.length) (duration : MatchRelG3MeterWidths.DurationReading ns) :
    Widths sel.backend (MatchOrient.mode sel.orientation) (Publish.reply j receipt t sel ns) := by
  apply widths _ _ _ _ (Publish.width cert valid duration)
  have h := MatchRelG3PublicationWidths.normal_machine_widths platform typed target size cert
  exact ⟨h.left,h.visited,h.generated,h.cap,h.timeout,h.detail⟩

theorem declined_widths {cfg : MatchRelG3RawNfa.NativeConfig}
    {t : Public.Time} {pat s : String} {e : MatchCLI.Issue} {ns : Nat}
    (loc : IssueAddressable e) (valid : t.Valid s.length)
    (duration : MatchRelG3MeterWidths.DurationReading ns) :
    Widths b m (Publish.declined cfg t ns pat s e) := by
  apply widths _ _ _ _ (Publish.declined_width valid duration e)
  exact ⟨by change 0 < 2^64; decide, by change 0 < 2^64; decide, by change 0 < 2^64; decide,
    cfg.cap.toBitVec.isLt, cfg.deadline.toBitVec.isLt, loc⟩

structure Budget (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply) (cap : Nat) : Prop where
  writes : ∀ msg, WriterOk (limited cap msg) (invocation b m r 0)
  edited : (utf (intermediate b m r 0 (MatchText.metrics r).2.2)).size ≤ cap
  line : (jsonBytes b m r).size ≤ cap
  first : ∀ i, find (utf (jsonDraft b m r 0)) (formatArg "rendering_ms" 0) = some i →
    i + (formatArg "rendering_ms" 0).size < 2^64
  second : ∀ i, find (utf (intermediate b m r 0 (MatchText.metrics r).2.2))
    (formatArg "total_ms" (sum (MatchText.metrics r).2.1 0)) = some i →
    i + (formatArg "total_ms" (sum (MatchText.metrics r).2.1 0)).size < 2^64

theorem budget (cap : Nat) (time : FitsTime (.result r))
    (room : (utf (jsonDraft b m r 0)).size + 77 ≤ cap) (address : cap < 2^64) : Budget b m r cap := by
  have space : (utf (jsonDraft b m r 0)).size ≤ cap := by omega
  rw [MatchRelA4OutputCapacity.utf_bytes] at room
  obtain ⟨edited,out,_⟩ := MatchRelA4JsonCapacity.selected_json_capacity b m r 0 time cap room address
  have mid : (utf (intermediate b m r 0 (MatchText.metrics r).2.2)).size ≤ cap := by
    rw [MatchRelA4OutputCapacity.utf_bytes]
    exact edited
  exact ⟨fun msg => limited_ok b m r 0 cap msg space,mid,out,
    fun _ h => find_checked_end (space.trans_lt address) h,
    fun _ h => find_checked_end (mid.trans_lt address) h⟩

end RegexRel.SourceMatch.JsonOut
