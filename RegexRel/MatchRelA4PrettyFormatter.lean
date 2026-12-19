module

public import RegexRel.MatchRelA4PrettyFormatterImage

@[expose] public section
namespace RegexRel.MatchRelA4PrettyFormatter

open MatchJSON (Text lit sum)
open MatchRelA4PrettyJson (JsonValue indent separate report)
open MatchRelA4SerdeWriter (prettyWriter writerQuoted)
open MatchRelA4CliJson (PrettyCall pinnedJson runJson capturedSerde)

theorem compiled_indent (depth : Nat) :
    (indentChunks pinnedPlan depth).flatten = List.replicate (2 * depth) ' ' := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [indentChunks, List.replicate_succ, List.flatten_cons]
    rw [show List.replicate depth pinnedPlan.indentUnit = indentChunks pinnedPlan depth from rfl, ih]
    rw [Nat.mul_succ, Nat.add_comm (2 * depth) 2, List.replicate_add]
    rfl

theorem compiled_before (kind : Container) (first : Bool) (s : State) :
    (beforeChunks pinnedPlan kind first s).flatten =
      (if first then [] else [',']) ++ indent s.depth := by
  cases kind <;> cases first <;>
    simp only [beforeChunks, List.flatten_cons, compiled_indent] <;> rfl

theorem compiled_after (kind : Container) (s : State) :
    afterValue pinnedPlan kind s = ⟨s.depth, true⟩ := by
  cases kind <;> rfl

def opening : Container → Char
  | .array => '['
  | .object => '{'

def closing : Container → Char
  | .array => ']'
  | .object => '}'

theorem compiled_begin (kind : Container) (s : State) (bound : s.depth + 1 < 2^64) :
    begin pinnedPlan kind s = some (⟨s.depth + 1, false⟩, [opening kind]) := by
  cases kind <;> simp only [begin, bound, ite_true] <;> rfl

theorem compiled_close (kind : Container) (depth : Nat) (has : Bool) :
    ∃ out, closeChunks pinnedPlan kind ⟨depth + 1, has⟩ = some (⟨depth, has⟩, out) ∧
      out.flatten = (if has then indent depth else []) ++ [closing kind] := by
  cases kind <;> cases has
  · exact ⟨_, rfl, rfl⟩
  · refine ⟨_, rfl, ?_⟩
    change ([lit "\n"] ++ indentChunks pinnedPlan depth ++ [lit "]"]).flatten = _
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, compiled_indent]
    rfl
  · exact ⟨_, rfl, rfl⟩
  · refine ⟨_, rfl, ?_⟩
    change ([lit "\n"] ++ indentChunks pinnedPlan depth ++ [lit "}"]).flatten = _
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, compiled_indent]
    rfl

def expectedEntries (first : Bool) (depth : Nat) : List Text → Text
  | [] => []
  | item :: items =>
    ((if first then [] else [',']) ++ indent depth) ++ separate (',' :: indent depth) (item :: items)

theorem expected_entries_cons (first : Bool) (depth : Nat) (item : Text) (later : List Text) :
    expectedEntries first depth (item :: later) =
      ((if first then [] else [',']) ++ indent depth) ++ item ++ expectedEntries false depth later := by
  cases later <;> simp [expectedEntries, separate, List.append_assoc]

def entryText (fuel depth : Nat) (entry : Option String × JsonValue) : Text :=
  (keyChunks pinnedPlan entry.1).flatten ++ prettyWriter fuel depth entry.2

theorem compiled_entries (kind : Container) (fuel depth : Nat)
    (write : State → JsonValue → Option (State × List Text))
    (child : ∀ has value, ∃ after chunks, write ⟨depth, has⟩ value = some (⟨depth, after⟩, chunks) ∧
      chunks.flatten = prettyWriter fuel depth value)
    (entries : List (Option String × JsonValue)) (first has : Bool) :
    ∃ chunks, writeEntries pinnedPlan kind write entries first ⟨depth, has⟩ =
        some (⟨depth, if entries.isEmpty then has else true⟩, chunks) ∧
      chunks.flatten = expectedEntries first depth (entries.map (entryText fuel depth)) := by
  induction entries generalizing first has with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons head later ih =>
    obtain ⟨name, value⟩ := head
    obtain ⟨after, rendered, ran, agrees⟩ := child has value
    obtain ⟨rest, walked, restAgrees⟩ := ih false true
    have full : (if later.isEmpty then true else true) = true := by split <;> rfl
    rw [full] at walked
    refine ⟨beforeChunks pinnedPlan kind first ⟨depth, has⟩ ++ keyChunks pinnedPlan name ++ rendered ++ rest, ?_, ?_⟩
    · simp [writeEntries, ran, compiled_after, walked]
    · simp only [List.flatten_append, compiled_before, agrees, restAgrees, List.map_cons,
        expected_entries_cons, entryText, List.append_assoc]

def expectedContainer (kind : Container) (depth : Nat) (items : List Text) : Text :=
  [opening kind] ++ expectedEntries true (depth + 1) items ++
    (if items.isEmpty then [] else indent depth) ++ [closing kind]

theorem compiled_container (kind : Container) (fuel : Nat)
    (write : State → JsonValue → Option (State × List Text))
    (s : State) (bound : s.depth + 1 < 2^64)
    (child : ∀ has value, ∃ after chunks, write ⟨s.depth + 1, has⟩ value =
      some (⟨s.depth + 1, after⟩, chunks) ∧ chunks.flatten = prettyWriter fuel (s.depth + 1) value)
    (entries : List (Option String × JsonValue)) :
    ∃ final chunks, writeContainer pinnedPlan kind write entries s = some (⟨s.depth, final⟩, chunks) ∧
      chunks.flatten = expectedContainer kind s.depth (entries.map (entryText fuel (s.depth + 1))) := by
  obtain ⟨middle, ran, agrees⟩ := compiled_entries kind fuel (s.depth + 1) write child entries true false
  obtain ⟨last, ended, closeAgrees⟩ := compiled_close kind s.depth (if entries.isEmpty then false else true)
  refine ⟨(if entries.isEmpty then false else true), [[opening kind]] ++ middle ++ last, ?_, ?_⟩
  · simp at ended
    simp [writeContainer, compiled_begin kind s bound, ran, ended]
  · cases entries <;>
      simp [List.flatten_append, agrees, closeAgrees, expectedContainer, List.append_assoc]

theorem compiled_render (fuel : Nat) (s : State) (value : JsonValue)
    (bound : s.depth + fuel < 2^64) :
    ∃ final chunks, writeValue pinnedPlan fuel s value = some (⟨s.depth, final⟩, chunks) ∧
      chunks.flatten = prettyWriter fuel s.depth value := by
  induction fuel generalizing s value with
  | zero =>
    cases s
    exact ⟨_, [], rfl, rfl⟩
  | succ fuel ih =>
    have next : s.depth + 1 < 2^64 := by omega
    have child : ∀ has value, ∃ after chunks,
        writeValue pinnedPlan fuel ⟨s.depth + 1, has⟩ value = some (⟨s.depth + 1, after⟩, chunks) ∧
          chunks.flatten = prettyWriter fuel (s.depth + 1) value :=
      fun has value => ih ⟨s.depth + 1, has⟩ value (by change s.depth + 1 + fuel < 2^64; omega)
    cases value with
    | null | string | ascii | number | flag =>
      cases s; refine ⟨_, _, rfl, ?_⟩; simp [prettyWriter]
    | array items =>
      obtain ⟨final, chunks, ran, agrees⟩ :=
        compiled_container .array fuel (writeValue pinnedPlan fuel) s next child
          (items.map (fun value => (none, value)))
      refine ⟨final, chunks, ran, ?_⟩
      cases items with
      | nil => exact agrees
      | cons first rest =>
        rw [agrees]
        simp only [expectedContainer, List.map_map]
        rfl
    | object fields =>
      obtain ⟨final, chunks, ran, agrees⟩ :=
        compiled_container .object fuel (writeValue pinnedPlan fuel) s next child
          (fields.map (fun (key, value) => (some key, value)))
      refine ⟨final, chunks, ran, ?_⟩
      cases fields with
      | nil => exact agrees
      | cons first rest =>
        rw [agrees]
        simp only [expectedContainer, List.map_map]
        rfl

def nestedExample : JsonValue :=
  .object [("a", .array [.null, .object []]), ("b", .array [])]

def renderExample (plan : Plan) : Option Text :=
  (writeValue plan 8 ⟨0, false⟩ nestedExample).map (fun (_, chunks) => chunks.flatten)

theorem compiled_nested_spacing :
    renderExample pinnedPlan = some (lit "{\n  \"a\": [\n    null,\n    {}\n  ],\n  \"b\": []\n}") := by
  decide +kernel

theorem edited_formatter_distinguished :
    renderExample wrongIndent ≠ renderExample pinnedPlan ∧
      renderExample wrongColon ≠ renderExample pinnedPlan := by
  decide +kernel

def capturedContainerPretty : PrettyCall := fun call =>
  match writeValue pinnedPlan 8 ⟨0, false⟩ (report call) with
  | some (_, chunks) => .ok chunks.flatten
  | none => .error "formatter depth overflow"

theorem captured_container_pretty_exact (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : MatchCLI.Reply) (prior : Nat) :
    let call := capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)
    capturedContainerPretty call = .ok (MatchRelF3.jsonDraft b mode reply prior) := by
  dsimp only
  obtain ⟨_, _, ran, agrees⟩ := compiled_render 8 ⟨0, false⟩
    (report (capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior))) (by decide)
  simp only [capturedContainerPretty, ran, agrees]
  exact MatchRelA4SerdeWriter.captured_pretty_call_exact b mode reply prior

theorem captured_container_json_publication (b : RegexConfig.Backend) (mode : MatchOrient.Mode)
    (reply : MatchCLI.Reply) (prior : Nat) (ci : MatchCLI.CI) :
    let call := capturedSerde b mode reply prior (sum (MatchText.metrics reply).2.1 prior)
    runJson pinnedJson capturedContainerPretty call ci =
      if MatchCLI.elapsed (.result reply) < 2^128 then
        .ok ⟨MatchCLI.exitCode ci (MatchCLI.status reply), MatchRelF3.jsonBytes b mode reply,
          ByteArray.empty⟩
      else .error .timingOverflow :=
  MatchRelA4CliJson.pinned_json_exact b mode reply prior ci capturedContainerPretty
    (captured_container_pretty_exact b mode reply prior)

end RegexRel.MatchRelA4PrettyFormatter
