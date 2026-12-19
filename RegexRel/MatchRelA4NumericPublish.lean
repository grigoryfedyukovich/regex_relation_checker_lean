module

public import RegexRel.MatchRelA4Numeric

@[expose] public section
namespace RegexRel.MatchRelA4Numeric

open MatchJSON (Text lit dec sum)
open MatchRelA4PrettyJson (JsonValue report)
open MatchRelA4SerdeWriter (writerQuoted)
open MatchRelA4PrettyFormatter (State writeValue writeContainer capturedContainerPretty)
open MatchRelA4CliJson (PrettyCall capturedSerde pinnedJson runJson)

set_option maxRecDepth 8192

theorem bool_leaf_exact (b : Bool) : boolBytes pinned b = lit (toString b) := by
  cases b <;> rfl

theorem counter_buffer_safety (n : Nat) (fits : n < 2^64) :
    let out := u64Digits pinned n
    0 < out.length ∧ out.length ≤ 20 ∧ ∀ c ∈ out, c.isDigit := by
  simp only [u64_digits_exact, dec]
  exact ⟨Nat.length_toDigits_pos, (Nat.length_toDigits_le_iff (by decide) (by decide)).2
    (fits.trans (by decide)), fun _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc⟩

theorem timing_buffer_safety (n : Nat) (fits : n < 2^128) :
    let out := u128Digits pinned n
    0 < out.length ∧ out.length ≤ 39 ∧ ∀ c ∈ out, c.isDigit := by
  simp only [u128_digits_exact n fits, dec]
  exact ⟨Nat.length_toDigits_pos, (Nat.length_toDigits_le_iff (by decide) (by decide)).2
    (fits.trans (by decide)), fun _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc⟩

/-- The initialized digit suffix starts exactly at capacity minus the number
    of ASCII digits, within the integer buffer captured by the compiler. -/
theorem numeric_suffix_safety (value : Leaf) (width : Nat)
    (contract : match value with
      | .flag _ => False
      | .count n => n < 2^64 ∧ width = 20
      | .timing n => n < 2^128 ∧ width = 39) :
    ∃ offset, offset + (leafBytes pinned value).length = width ∧
      offset < width ∧ ∀ c ∈ leafBytes pinned value, c.isDigit := by
  cases value with
  | flag => exact False.elim contract
  | count n =>
    obtain ⟨fits, rfl⟩ := contract
    obtain ⟨nonempty, size, ascii⟩ := counter_buffer_safety n fits
    refine ⟨20 - (leafBytes pinned (.count n)).length, ?_, ?_, ascii⟩ <;>
      simp only [leafBytes] <;> omega
  | timing n =>
    obtain ⟨fits, rfl⟩ := contract
    obtain ⟨nonempty, size, ascii⟩ := timing_buffer_safety n fits
    refine ⟨39 - (leafBytes pinned (.timing n)).length, ?_, ?_, ascii⟩ <;>
      simp only [leafBytes] <;> omega

theorem primitive_callback_exact {Err Sink : Type} (writeAll : Sink → Text → Except Err Sink)
    (sink : Sink) (value : Leaf) (fits : match value with
      | .flag _ => True
      | .count n => n < 2^64
      | .timing n => n < 2^128) :
    writeLeaf pinned writeAll sink value =
      writeAll sink (match value with
        | .flag b => lit (toString b)
        | .count n | .timing n => dec n) := by
  cases value with
  | flag b => simp only [write_leaf_once, leafBytes, bool_leaf_exact]
  | count n => simp only [write_leaf_once, leafBytes, u64_digits_exact]
  | timing n => simp only [write_leaf_once, leafBytes, u128_digits_exact n fits]

theorem typed_widths_agree (n : Nat) (fits : n < 2^64) :
    u64Digits pinned n = u128Digits pinned n :=
  (u64_digits_exact n).trans (u128_digits_exact n (fits.trans (by decide))).symm

theorem numeric_operand_mutations :
    quad wrongPair 0 ≠ quad pinned 0 ∧ boolBytes wrongBool true ≠ boolBytes pinned true := by
  decide +kernel

/-- The JSON tree erases Rust widths. On a bounded number either native
    formatter gives the same digits as the formatter chosen here. The
    four-digit algorithm also extends to abstract unbounded Nat values
    used in the previous logical renderer. -/
def numericBytes (n : Nat) : Text :=
  if n < 2^64 then u64Digits pinned n
  else if n < 2^128 then u128Digits pinned n
  else u64Digits pinned n

theorem numeric_bytes_exact (n : Nat) : numericBytes n = dec n := by
  unfold numericBytes
  split
  · exact u64_digits_exact n
  split
  · exact u128_digits_exact n ‹_›
  · exact u64_digits_exact n

theorem numeric_bytes_count_width (n : Nat) (fits : n < 2^64) :
    numericBytes n = leafBytes pinned (.count n) := by
  simp only [numericBytes, ite_eq_left fits, leafBytes]

theorem numeric_bytes_timing_width (n : Nat) (fits : n < 2^128) :
    numericBytes n = leafBytes pinned (.timing n) :=
  (numeric_bytes_exact n).trans (u128_digits_exact n fits).symm

def render (plan : MatchRelA4PrettyFormatter.Plan) : Nat → State → JsonValue → Option (State × List Text)
  | 0, s, _ => some (s, [])
  | _ + 1, s, .null => some (s, [lit "null"])
  | _ + 1, s, .string value => some (s, [writerQuoted value])
  | _ + 1, s, .ascii value => some (s, ['"' :: (value ++ ['"'])])
  | _ + 1, s, .number value => some (s, [numericBytes value])
  | _ + 1, s, .flag value => some (s, [boolBytes pinned value])
  | fuel + 1, s, .array values =>
    writeContainer plan .array (render plan fuel) (values.map fun value => (none, value)) s
  | fuel + 1, s, .object fields =>
    writeContainer plan .object (render plan fuel) (fields.map fun (key, value) => (some key, value)) s

theorem render_numeric_exact (plan : MatchRelA4PrettyFormatter.Plan) (fuel : Nat) :
    render plan fuel = writeValue plan fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext s value
    cases value <;> simp only [render, writeValue, numeric_bytes_exact, bool_leaf_exact, ih]

def capturedNumericPretty : PrettyCall := fun call =>
  match render MatchRelA4PrettyFormatter.pinnedPlan 8 ⟨0, false⟩ (report call) with
  | some (_, chunks) => .ok chunks.flatten
  | none => .error "formatter depth overflow"

theorem captured_numeric_pretty_exact : capturedNumericPretty = capturedContainerPretty := by
  funext call
  simp only [capturedNumericPretty, capturedContainerPretty, render_numeric_exact]
  rfl

/-- The checked CLI patch calls separate Rust Display arguments for
    old and new u128 values. This adapter consumes the established decimal
    Display contract using the identical digits obtained by the itoa proof. -/
def numericPatch (field : String) (old new : Nat) (draft : Text) :
    Except MatchRelA4CliJson.Failure Text :=
  let name := MatchJSON.marker (lit field)
  match MatchJSON.patch (name ++ numericBytes old) (name ++ numericBytes new) draft with
  | none => .error (.missingField field)
  | some next => .ok next

theorem numeric_patch_exact (field : String) (old new : Nat) (draft : Text) :
    numericPatch field old new draft = MatchRelA4CliJson.runPatch field old new draft := by
  simp only [numericPatch, numeric_bytes_exact, MatchRelA4CliJson.runPatch, MatchJSON.replaceNumber]
  rfl

theorem numeric_timing_patches_exact (old new totalOld totalNew : Nat) (draft : Text) :
    (do
      let next ← numericPatch pinnedJson.renderingKey old new draft
      numericPatch pinnedJson.totalKey totalOld totalNew next) =
      MatchRelA4CliJson.runPatches pinnedJson old new totalOld totalNew draft := by
  simp only [numeric_patch_exact, MatchRelA4CliJson.runPatches]

theorem captured_numeric_json_publication (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : MatchCLI.Reply) (prior : Nat) (ci : MatchCLI.CI) :
    let call := capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)
    runJson pinnedJson capturedNumericPretty call ci =
      if MatchCLI.elapsed (.result reply) < 2^128 then
        .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply), MatchRelF3.jsonBytes b mode reply,
          ByteArray.empty⟩
      else .error .timingOverflow := by
  rw [captured_numeric_pretty_exact]
  exact MatchRelA4PrettyFormatter.captured_container_json_publication b mode reply prior ci

end RegexRel.MatchRelA4Numeric
