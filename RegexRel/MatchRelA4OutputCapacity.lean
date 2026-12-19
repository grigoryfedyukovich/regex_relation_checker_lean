module

public import RegexRel.MatchRelA4TimingDisplay
public import RegexRel.MatchRelA4CliTiming

@[expose] public section
namespace RegexRel.MatchRelA4OutputCapacity

open MatchJSON (Text Phases lit dec sum)
open MatchCLI (Reply utf)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

noncomputable def bytes (text : Text) := text.utf8Encode.size

theorem utf_bytes (text : Text) : (utf text).size = bytes text := by
  rw [utf, String.toByteArray_ofList]
  rfl

theorem bytes_append (a b : Text) : bytes (a ++ b) = bytes a + bytes b := by
  simp only [bytes, List.utf8Encode_append, ByteArray.size_append]

theorem ascii_bytes (text : Text) (ascii : ∀ c ∈ text, c.utf8Size = 1) :
    bytes text = text.length := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    have hc := ascii c (by simp)
    have hrest := ih (fun d mem => ascii d (by simp [mem]))
    change (c :: rest).utf8Encode.size = rest.length + 1
    rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
      List.size_toByteArray, String.length_utf8EncodeChar, hc]
    change rest.utf8Encode.size = rest.length at hrest
    omega

theorem decimal_bytes (n : Nat) : bytes (dec n) = (dec n).length := by
  apply ascii_bytes
  intro c mem
  have isDigit := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10)
    (show c ∈ Nat.toDigits 10 n from mem)
  rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at isDigit
  have digit : c.val.toNat ≤ 57 := isDigit.2
  exact digit.trans (by decide)

theorem decimal_width (n : Nat) (fits : n < 2^128) : 1 ≤ bytes (dec n) ∧ bytes (dec n) ≤ 39 := by
  rw [decimal_bytes, dec]
  exact ⟨Nat.length_toDigits_pos,
    (Nat.length_toDigits_le_iff (by decide) (by decide)).2 (fits.trans (by decide))⟩

theorem decimal_excess (n : Nat) (fits : n < 2^128) :
    (bytes (dec n) - 38) * 10^38 ≤ n := by
  have width := (decimal_width n fits).2
  by_cases short : bytes (dec n) ≤ 38
  · have : bytes (dec n) - 38 = 0 := by omega
    rw [this, Nat.zero_mul]
    omega
  · have exactWidth : bytes (dec n) - 38 = 1 := by omega
    rw [exactWidth, Nat.one_mul]
    by_contra! missing
    have short' := (Nat.length_toDigits_le_iff (n := n) (b := 10) (k := 38)
      (by decide) (by decide)).2 missing
    exact short ((decimal_bytes n).trans_le short')

theorem escape_atom_capacity (c : Char) :
    bytes (MatchJSON.atom c) ≤ 6 * bytes [c] := by
  unfold MatchJSON.atom
  split
  · rename_i low
    have table : ∀ n : Fin 32, bytes (MatchJSON.slash :: MatchJSON.control n) ≤ 6 :=
      by decide +kernel
    have bound := table ⟨c.toNat, low⟩
    change bytes (MatchJSON.slash :: MatchJSON.control c.toNat) ≤ 6 at bound
    have one : 1 ≤ bytes [c] := by
      simp only [bytes, List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]
      exact c.utf8Size_pos
    omega
  · split
    · rename_i special
      rcases special with rfl | rfl <;> decide +kernel
    · simp only [bytes, List.utf8Encode_singleton, List.size_toByteArray, String.length_utf8EncodeChar]
      have := c.utf8Size_pos
      omega

theorem escape_capacity (text : Text) :
    bytes (MatchJSON.escape text) ≤ 6 * bytes text := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    rw [MatchJSON.escape_cons, bytes_append]
    change bytes (MatchJSON.atom c) + bytes (MatchJSON.escape rest) ≤ 6 * bytes ([c] ++ rest)
    rw [bytes_append]
    have := escape_atom_capacity c
    omega

/-- Unicode text is measured in UTF-8 bytes, so normal multibyte scalars
    need no expansion. The factor six comes from the ASCII control escape. -/
theorem quoted_capacity (input : String) :
    bytes (MatchJSON.quoted input) ≤ 6 * input.utf8ByteSize + 2 := by
  have width : bytes input.toList = input.utf8ByteSize := by
    rw [← utf_bytes, utf, String.ofList_toList, String.size_toByteArray]
  have escaped := escape_capacity input.toList
  rw [width] at escaped
  change bytes ([MatchJSON.quote] ++ (MatchJSON.escape input.toList ++ [MatchJSON.quote])) ≤ _
  rw [bytes_append, bytes_append]
  have quote : bytes [MatchJSON.quote] = 1 := by decide +kernel
  omega

theorem quoted_control_tight :
    bytes (MatchJSON.quoted "\x01") = 6 * ("\x01" : String).utf8ByteSize + 2 := by
  decide +kernel

theorem timing_byte_count (p : Phases) (r : Nat) :
    bytes (MatchText.timing p r) = 91 +
      (bytes (dec p.parse) + bytes (dec p.build) + bytes (dec p.backend) +
        bytes (dec p.extract) + bytes (dec p.validate) + bytes (dec r) + bytes (dec (sum p r))) := by
  simp only [MatchText.timing, bytes_append]
  have a : bytes (lit "timing: parse=") = 14 := by decide +kernel
  have b : bytes (lit " ms, build=") = 11 := by decide +kernel
  have c : bytes (lit " ms, backend=") = 13 := by decide +kernel
  have d : bytes (lit " ms, extract=") = 13 := by decide +kernel
  have e : bytes (lit " ms, validate=") = 14 := by decide +kernel
  have f : bytes (lit " ms, render=") = 12 := by decide +kernel
  have g : bytes (lit " ms, total=") = 11 := by decide +kernel
  have h : bytes (lit " ms") = 3 := by decide +kernel
  rw [a,b,c,d,e,f,g,h]
  omega

/-- At most three of the six individual phases can have 39 decimal
    digits when their checked total fits u128. The total itself has at
    most 39 digits. -/
theorem timing_byte_bound (p : Phases) (r : Nat) (fits : sum p r < 2^128) :
    bytes (MatchText.timing p r) ≤ 361 := by
  have h := fits
  unfold sum at h
  have hp := decimal_excess p.parse (by omega : p.parse < 2^128)
  have hb := decimal_excess p.build (by omega : p.build < 2^128)
  have hw := decimal_excess p.backend (by omega : p.backend < 2^128)
  have he := decimal_excess p.extract (by omega : p.extract < 2^128)
  have hv := decimal_excess p.validate (by omega : p.validate < 2^128)
  have hr := decimal_excess r (by omega : r < 2^128)
  have total := (decimal_width (sum p r) fits).2
  rw [timing_byte_count]
  omega

theorem timing_bound_attained :
    let share := 10^38
    let rest := 10^37
    let p : Phases := ⟨share, share, share, rest, rest⟩
    sum p rest < 2^128 ∧ bytes (MatchText.timing p rest) = 361 := by
  have digits (n k : Nat) (lo : ¬ n < 10^(k-1)) (hi : n < 10^k) (positive : 1 < k) :
      bytes (dec n) = k := by
    rw [decimal_bytes, dec]
    have upper := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := k) (by decide) (by omega)).2 hi
    have lower : ¬ (Nat.toDigits 10 n).length ≤ k-1 :=
      fun h => lo ((Nat.length_toDigits_le_iff (by decide) (by omega)).1 h)
    omega
  dsimp only
  refine ⟨by decide, ?_⟩
  rw [timing_byte_count, digits (10^38) 39 (by decide) (by decide) (by decide),
    digits (10^37) 38 (by decide) (by decide) (by decide)]
  rw [digits _ 39 (by decide) (by decide) (by decide)]

theorem text_patch_lengths (draft timing : Text) (i : Nat)
    (found : MatchBytes.rfind draft.utf8Encode MatchText.slot.utf8Encode = some i) :
    ∃ replaced, MatchRelA4CliTiming.pinnedFinalizer.patch draft timing = some replaced ∧
      i + 24 ≤ bytes draft ∧ replaced.size + 24 = bytes draft + bytes timing := by
  have slot : bytes MatchText.slot = 24 := by decide +kernel
  have hit := ((MatchBytes.rfind_some ..).mp found).1.1
  have safe := MatchBytes.search_safe ByteArray.isValidUTF8_utf8Encode ByteArray.isValidUTF8_utf8Encode found
  obtain ⟨out, result⟩ : ∃ out, MatchBytes.replaceRange draft.utf8Encode timing.utf8Encode i
      (i+MatchText.slot.utf8Encode.size) = some out :=
    ⟨_, (MatchBytes.range_some ..).mpr ⟨safe, ByteArray.isValidUTF8_utf8Encode, rfl⟩⟩
  have length := MatchBytes.range_size result
  simp only [Nat.add_sub_cancel_left] at length
  change i + bytes MatchText.slot ≤ bytes draft at hit
  refine ⟨out, ?_, slot ▸ hit, ?_⟩
  · simp only [MatchRelA4CliTiming.Finalizer.patch, MatchRelA4CliTiming.pinnedFinalizer,
      utf, String.toByteArray_ofList]
    change MatchBytes.patchBytes draft.utf8Encode MatchText.slot.utf8Encode timing.utf8Encode = _
    rw [MatchBytes.patchBytes, found]
    exact result
  · exact slot ▸ length

/-- Includes the compact-mode case where the last marker occurs in the
    original user payload. When no marker is found the byte count is unchanged. -/
theorem pinned_text_capacity (stats : Bool) (reply : Reply) (fits : MatchCLI.FitsTime (.result reply))
    (cap : Nat) (room : bytes (MatchText.beforeTiming stats reply) + 337 ≤ cap)
    (addressable : cap < 2^64) :
    (MatchText.bytes stats reply).size ≤ cap ∧
      (∀ i, MatchBytes.rfind (MatchText.beforeTiming stats reply).utf8Encode
        MatchText.slot.utf8Encode = some i → i + 24 < 2^64) := by
  let draft := MatchText.beforeTiming stats reply
  let metric := MatchText.metrics reply
  have time : sum metric.2.1 metric.2.2 < 2^128 := by
    rwa [MatchText.elapsed_metrics]
  have fixed := MatchRelA4CliTiming.pinned_text_output stats reply 0
  dsimp only at fixed
  rw [ite_eq_left time] at fixed
  have projected : MatchRelA4CliTiming.pinnedFinalizer.patch draft
      (MatchText.timing metric.2.1 metric.2.2) = some (MatchText.bytes stats reply) := by
    unfold MatchRelA4CliTiming.finalizeText at fixed
    rw [MatchRelA4ReportLeaves.refresh_total_exact, ite_eq_left time] at fixed
    simp only [Option.bind_eq_bind, Option.bind_some, MatchRelA4CliTiming.pinned_timing_line_exact] at fixed
    exact fixed
  refine ⟨?_, ?_⟩
  · cases found : MatchBytes.rfind draft.utf8Encode MatchText.slot.utf8Encode with
    | none =>
      have same : MatchText.bytes stats reply = draft.utf8Encode := by
        apply Option.some.inj
        rw [← projected, MatchRelA4CliTiming.Finalizer.patch, MatchRelA4CliTiming.pinnedFinalizer]
        simp only [utf, String.toByteArray_ofList]
        change MatchBytes.patchBytes draft.utf8Encode MatchText.slot.utf8Encode _ = _
        rw [MatchBytes.patchBytes, found]
      rw [same]
      exact Nat.le_trans (Nat.le_add_right ..) room
    | some i =>
      obtain ⟨out, patched, _, count⟩ := text_patch_lengths draft _ i found
      have eq := Option.some.inj (projected.symm.trans patched)
      rw [← eq] at count
      have maxBytes := timing_byte_bound metric.2.1 metric.2.2 time
      change bytes draft + 337 ≤ cap at room
      omega
  · intro i found
    obtain ⟨_, _, ends, _⟩ := text_patch_lengths draft (MatchText.timing metric.2.1 metric.2.2) i found
    exact ends.trans_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) room) addressable)

end RegexRel.MatchRelA4OutputCapacity
