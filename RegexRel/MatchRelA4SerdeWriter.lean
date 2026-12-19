module

public import RegexRel.MatchRelA4SerdeWriterImage

@[expose] public section
namespace RegexRel.MatchRelA4SerdeWriter

open MatchRelA4SerdeEscapes (encodeByte escapeTable serdeQuoteBytes)
open RustUtf8Order (bytes encodeChars charBytes encodeCodepoint charBytes_eq_encodeCodepoint)

/-- Keep the current remaining slice and actual Rust byte cursor. The
    implementation supplies the slice split and first-byte observations. -/
def cursorScan (plan : ScanPlan) : Nat → List Nat → Nat → List WriteEvent
  | 0, _, _ => []
  | fuel + 1, active, index =>
    match active.drop index with
    | [] => emitRun plan.suffixOnNonempty active.reverse
    | byte :: rest =>
      let tag := tagAt byte
      if tag = 0 then cursorScan plan fuel active (index + 1)
      else emitRun plan.prefixOnNonempty (active.take index).reverse ++
        [.escape byte tag] ++ cursorScan plan fuel rest 0

theorem cursor_scan_exact (plan : ScanPlan) (fuel : Nat) (active : List Nat) (index : Nat)
    (enough : (active.drop index).length < fuel) :
    cursorScan plan fuel active index = scan plan (active.take index).reverse (active.drop index) := by
  induction fuel generalizing active index with
  | zero => omega
  | succ fuel ih =>
    cases rest : active.drop index with
    | nil =>
      rw [cursorScan, rest, scan, List.take_of_length_le (List.drop_eq_nil_iff.mp rest)]
    | cons byte later =>
      have read : active[index]? = some byte := by
        rw [← List.head?_drop, rest]
        rfl
      have tail : active.drop (index + 1) = later := by
        rw [← List.drop_drop, rest]
        rfl
      have shorter : later.length < fuel := by
        rw [rest, List.length_cons] at enough
        omega
      rw [cursorScan, rest, scan]
      dsimp only
      by_cases passthrough : tagAt byte = 0
      · simp only [passthrough, ite_true]
        have next := ih active (index + 1) (by rw [tail]; exact shorter)
        rw [next, tail, List.take_add_one, read]
        simp
      · simp only [passthrough, ite_false]
        rw [ih later 0 (by simpa only [List.drop_zero] using shorter)]
        rfl

/-- The model executes each of the pinned writer entry's three stages. -/
def runStringWriter {Err State : Type} (write : State → WriteEvent → Except Err State)
    (state : State) (plan : ScanPlan) (input : String) : Except Err State :=
  let source := bytes input
  let events := .opening :: (cursorScan plan (source.length + 1) source 0 ++ [.closing])
  runWriter write state events

theorem run_string_events {Err State : Type} (write : State → WriteEvent → Except Err State)
    (state : State) (plan : ScanPlan) (input : String) :
    runStringWriter write state plan input = runWriter write state (frame plan (bytes input)) := by
  unfold runStringWriter frame
  dsimp only
  rw [cursor_scan_exact _ _ _ _ (by simp)]
  rfl

private theorem tagAt_exact (n : Nat) : escapeTable[n]?.getD 0 = tagAt n := rfl

private theorem emit_nonempty_bytes (buffer : List Nat) :
    (emitRun true buffer).flatMap WriteEvent.bytes = buffer.reverse := by
  cases buffer <;> simp [emitRun, WriteEvent.bytes]

theorem scan_materializes_exact (pending source : List Nat) :
    (scan pinnedWriter pending source).flatMap WriteEvent.bytes =
      pending.reverse ++ source.flatMap (encodeByte escapeTable) := by
  induction source generalizing pending with
  | nil => simp [scan, pinnedWriter, emit_nonempty_bytes]
  | cons b rest ih =>
    rw [scan, List.flatMap_cons]
    by_cases copied : tagAt b = 0
    · rw [ite_eq_left copied, ih, List.reverse_cons]
      simp only [encodeByte, tagAt_exact, copied, ite_true, List.append_assoc]
    · rw [ite_eq_right copied]
      rw [List.flatMap_append, List.flatMap_append, ih]
      simp only [pinnedWriter, emit_nonempty_bytes, WriteEvent.bytes, List.flatMap_singleton,
        List.reverse_nil, List.nil_append, encodeByte, tagAt_exact, copied, ite_false,
        List.append_assoc]
      rfl

def accumulate {Err : Type} (state : List Nat) (event : WriteEvent) : Except Err (List Nat) :=
  .ok (state ++ event.bytes)

theorem append_writer_exact {Err : Type} (state : List Nat) (events : List WriteEvent) :
    runWriter (accumulate (Err := Err)) state events = .ok (state ++ events.flatMap WriteEvent.bytes) := by
  induction events generalizing state with
  | nil => simp [runWriter]
  | cons event rest ih =>
    change runWriter accumulate (state ++ event.bytes) rest = _
    rw [ih]
    simp only [List.flatMap_cons, List.append_assoc]

theorem serde_string_writer_exact (input : String) :
    runStringWriter (accumulate (Err := Unit)) [] pinnedWriter input =
      .ok (serdeQuoteBytes input) := by
  rw [run_string_events, append_writer_exact]
  simp only [frame, List.nil_append, List.flatMap_cons, List.flatMap_append,
    scan_materializes_exact, List.reverse_nil, WriteEvent.bytes, List.flatMap_nil,
    List.append_nil, List.singleton_append, serdeQuoteBytes]

theorem serde_string_writer_quote_wire (input : String) :
    runStringWriter (accumulate (Err := Unit)) [] pinnedWriter input =
      .ok ((MatchCLI.utf (MatchJSON.quoted input)).data.toList.map UInt8.toNat) := by
  rw [serde_string_writer_exact, MatchRelA4SerdeEscapes.serde_quote_wire]

set_option maxRecDepth 8192 in
private theorem upper_bytes_passthrough : ∀ i : Fin 128, tagAt (128 + i.val) = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem lookup_never_unreachable (input : UInt8) :
    tagAt input.toNat ∈ [0, 98, 116, 110, 102, 114, 34, 92, 117] := by
  have bounded : ∀ i : Fin 256, tagAt i.val ∈ [0, 98, 116, 110, 102, 114, 34, 92, 117] := by
    decide +kernel
  exact bounded ⟨input.toNat, UInt8.toNat_lt input⟩

private theorem high_char_clear (c : Char) (upper : 128 ≤ c.toNat) :
    ∀ byte ∈ charBytes c, tagAt byte = 0 := by
  intro byte inside
  have valid := RustUtf8Order.char_toNat_lt c
  rw [charBytes_eq_encodeCodepoint] at inside
  unfold encodeCodepoint at inside
  have limits : 128 ≤ byte ∧ byte < 256 := by
    split_ifs at inside
    · omega
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    · rcases inside with rfl | rfl <;> omega
    · rcases inside with rfl | rfl | rfl <;> omega
    · rcases inside with rfl | rfl | rfl | rfl <;> omega
  have clear := upper_bytes_passthrough ⟨byte - 128, by omega⟩
  simpa only [Nat.add_sub_of_le limits.1] using clear

private theorem scan_clear_prefix (plan : ScanPlan) (chunk : List Nat)
    (clear : ∀ byte ∈ chunk, tagAt byte = 0) (pending source : List Nat) :
    scan plan pending (chunk ++ source) = scan plan (chunk.reverse ++ pending) source := by
  induction chunk generalizing pending with
  | nil => rfl
  | cons b tail ih =>
    rw [List.cons_append, scan, ite_eq_left (clear b List.mem_cons_self),
      ih (fun c mem => clear c (List.mem_cons_of_mem _ mem)), List.reverse_cons, List.append_assoc]
    rfl

def SafeFragment : WriteEvent → Prop
  | .fragment run => run ≠ [] ∧ ∃ chars, run = encodeChars chars
  | _ => True

private theorem emitted_safe (prior : List Char) (event : WriteEvent)
    (emitted : event ∈ emitRun true (encodeChars prior).reverse) : SafeFragment event := by
  by_cases empty : encodeChars prior = []
  · simp [emitRun, empty] at emitted
  · have buffer : (encodeChars prior).reverse.isEmpty = false := by
      simpa using empty
    have only : event = .fragment (encodeChars prior) := by
      simpa [emitRun, buffer] using emitted
    subst event
    exact ⟨empty, prior, rfl⟩

/-- The unchecked UTF-8 conversion receives only complete scalar runs.
    Every emitted fragment is nonempty and carries exactly those bytes. -/
theorem scan_fragments_safe (prior source : List Char) (event : WriteEvent)
    (emitted : event ∈ scan pinnedWriter (encodeChars prior).reverse (encodeChars source)) :
    SafeFragment event := by
  induction source generalizing prior with
  | nil => exact emitted_safe prior event emitted
  | cons ch rest ih =>
    have copyRun (clear : ∀ byte ∈ charBytes ch, tagAt byte = 0) : SafeFragment event := by
      rw [RustUtf8Order.encodeChars_cons, scan_clear_prefix _ _ clear] at emitted
      have encoded : encodeChars (prior ++ [ch]) = encodeChars prior ++ charBytes ch := by
        unfold encodeChars
        rw [List.flatMap_append]
        simp
      exact ih (prior ++ [ch]) (by simpa only [encoded, List.reverse_append] using emitted)
    by_cases low : ch.toNat < 128
    · have single : charBytes ch = [ch.toNat] := by
        rw [charBytes_eq_encodeCodepoint, encodeCodepoint, ite_eq_left (by omega)]
      by_cases clear : tagAt ch.toNat = 0
      · apply copyRun
        simpa only [single, List.mem_singleton, forall_eq] using clear
      · rw [RustUtf8Order.encodeChars_cons, single, List.singleton_append, scan, ite_eq_right clear] at emitted
        simp only [List.mem_append, List.mem_singleton, pinnedWriter] at emitted
        rcases emitted with (before | escaped) | after
        · exact emitted_safe prior event before
        · cases escaped
          trivial
        · exact ih [] after
    · exact copyRun (high_char_clear ch (Nat.le_of_not_gt low))

theorem framed_fragments_safe (input : String) (event : WriteEvent)
    (seen : event ∈ frame pinnedWriter (bytes input)) : SafeFragment event := by
  rw [frame, RustUtf8Order.bytes_eq_encodeChars] at seen
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at seen
  rcases seen with first | inside | last
  · cases first
    trivial
  · exact scan_fragments_safe [] input.toList event inside
  · cases last
    trivial

theorem cursor_increment_fits (active : List Nat) (index : Nat)
    (hasByte : index < active.length) (addressable : active.length < 2^64) :
    index + 1 ≤ active.length ∧ (UInt64.ofNat (index + 1)).toNat = index + 1 := by
  refine ⟨by omega, ?_⟩
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem scan_control_mutations :
    frame pinnedWriter [65, 10, 66] =
      [.opening, .fragment [65], .escape 10 110, .fragment [66], .closing] ∧
    frame wrongPrefixWriter [65, 10, 66] =
      [.opening, .escape 10 110, .fragment [66], .closing] ∧
    frame wrongSuffixWriter [65, 10, 66] =
      [.opening, .fragment [65], .escape 10 110, .closing] := by
  decide +kernel

theorem pretty_string_leaf_writer_exact (input : String) (depth fuel : Nat) :
    runStringWriter (accumulate (Err := Unit)) [] pinnedWriter input =
      .ok (encodeChars (MatchRelA4PrettyJson.pretty (fuel + 1) depth (.string input))) :=
  (serde_string_writer_exact input).trans (congrArg Except.ok (MatchRelA4SerdeEscapes.serde_quote_bytes_exact input))

end RegexRel.MatchRelA4SerdeWriter
