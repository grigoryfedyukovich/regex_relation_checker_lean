module

public import RegexRel.SourceMatch.TextOut
public import RegexRel.MatchRelA4TextCapacity

/-! Contract at the print call. A witness must be quoted correctly only
when present. Refresh, marker lookup, byte offset arithmetic, replacement
and output capacity are separate obligations. The capacity bound concerns
buffer contents. Allocator overhead and Vec growth are external. -/

@[expose] public section
namespace RegexRel.SourceMatch.TextOut

open MatchJSON (Text Document Phases lit sum quoted)
open MatchCLI (Reply utf elapsed FitsTime)
open MatchText (metrics slot)
open MatchRelA4TextCapacity (bodyBudget)
open MatchRelA4CliTiming (pinnedTimingLine timingInputs)

def QuoteValid (q : Quote) (r : Reply) : Prop :=
  ∀ s, (fields r).subject = some s → q s = some (quoted s)

theorem service_eq {q : Quote} {r : Reply} (h : QuoteValid q r) (stats : Bool) :
    draft q stats r = draft successfulQuote stats r := by
  have first : startLines q (fields r) = startLines successfulQuote (fields r) := by
    unfold startLines
    cases got : (fields r).subject with
    | none => rfl
    | some s => simp only [escape, h s got, successfulQuote]
  unfold draft lines
  rw [first]

theorem run_service {q : Quote} {r : Reply} (h : QuoteValid q r) (stats : Bool) (old : Nat) :
    run q stats r old = MatchRelG3CliControl.textOutput stats r old := by
  rw [run_control, service_eq h, ← run_control, run_exact]

theorem overflow_iff (q : Quote) (stats : Bool) (r : Reply) (old : Nat) :
    run q stats r old = none ↔ 2^128 ≤ elapsed (.result r) := by
  rw [run_control, MatchRelA4CliTiming.pinned_finalizer_exact, MatchText.elapsed_metrics]
  split <;> simp_all

theorem printed_iff {q : Quote} {r : Reply} (h : QuoteValid q r) (stats : Bool) (old : Nat)
    (out : ByteArray) :
    run q stats r old = some out ↔ FitsTime (.result r) ∧ out = MatchText.bytes stats r := by
  rw [run_service h, MatchRelG3CliControl.text_output_exact, FitsTime]
  split <;> simp_all [eq_comm]

theorem print_frame (stats : Bool) (r : Reply) (old : Nat) {out : ByteArray}
    (printed : run successfulQuote stats r old = some out) :
    out.IsValidUTF8 ∧ (∃ b : ByteArray, out = b ++ ByteArray.mk #[10]) ∧
    MatchText.classify (MatchText.render stats r) = some (MatchCLI.status r) := by
  obtain ⟨_,rfl⟩ := (printed_iff (fun _ _ => rfl) stats old out).mp printed
  obtain ⟨xs,ls⟩ := List.getLast?_eq_some_iff.mp (MatchText.render_lf stats r)
  refine ⟨?_,⟨xs.utf8Encode,?_⟩,MatchText.classify_render stats r⟩
  · rw [MatchText.bytes, utf, String.toByteArray_ofList]
    exact ByteArray.isValidUTF8_utf8Encode
  · rw [MatchText.bytes, utf, String.toByteArray_ofList, ls, List.utf8Encode_append]
    rfl

theorem finish_miss {d : Text} (p : Phases) (ms total : Nat)
    (miss : MatchBytes.rfind d.utf8Encode slot.utf8Encode = none) :
    finish d p ms total = some d.utf8Encode := by
  simp only [finish, utf, String.toByteArray_ofList]
  change (match MatchBytes.rfind d.utf8Encode slot.utf8Encode with
    | none => _
    | some _ => _) = _
  rw [miss]

theorem finish_hit {d : Text} (p : Phases) (ms : Nat) {i : Nat}
    (hit : MatchBytes.rfind d.utf8Encode slot.utf8Encode = some i)
    (room : d.utf8Encode.size < 2^64) :
    (∀ j, MatchBytes.Hit d.utf8Encode slot.utf8Encode j → j ≤ i) ∧
    MatchBytes.safeRange d.utf8Encode i (i + 24) = true ∧ i + 24 < 2^64 ∧
    finish d p ms (sum p ms) =
      some (MatchJSON.splice d.utf8Encode i 24 (MatchText.timing p ms).utf8Encode) := by
  have width : slot.utf8Encode.size = 24 := by decide +kernel
  obtain ⟨safe,add⟩ := MatchRelA4CliTiming.marker_range_safe d i hit room
  rw [width] at safe add
  refine ⟨((MatchBytes.rfind_some ..).mp hit).2, safe, add, ?_⟩
  rw [finish_exact, MatchRelA4CliTiming.pinned_timing_line_exact, ← width]
  simp only [MatchRelA4CliTiming.Finalizer.patch, MatchRelA4CliTiming.pinnedFinalizer,
    utf, String.toByteArray_ofList]
  exact MatchBytes.patch_hit ByteArray.isValidUTF8_utf8Encode ByteArray.isValidUTF8_utf8Encode
    ByteArray.isValidUTF8_utf8Encode hit

def preMarker (r : Reply) : Text :=
  MatchText.body r ++ ('\n' :: (MatchText.states (metrics r).1 ++ ['\n']))

theorem footer_hit {r : Reply} {stats : Bool} (showing : MatchText.verbose stats r = true) :
    MatchBytes.rfind (draft successfulQuote stats r).utf8Encode slot.utf8Encode =
      some (preMarker r).utf8Encode.size := by
  rw [draft_exact, MatchText.beforeTiming, MatchBytes.rfind_locate _ _ MatchText.slot_ne]
  simp only [showing, ↓reduceIte, MatchText.stats_locate]
  rfl

theorem footer_bytes {r : Reply} {stats : Bool} (showing : MatchText.verbose stats r = true)
    (fits : FitsTime (.result r)) (old : Nat) :
    run successfulQuote stats r old = some ((preMarker r).utf8Encode ++
      (MatchText.timing (metrics r).2.1 (metrics r).2.2).utf8Encode ++ ByteArray.mk #[10]) := by
  unfold FitsTime at fits
  rw [run_rendered, ite_eq_left fits, MatchText.bytes, utf, String.toByteArray_ofList,
    MatchText.render, MatchText.beforeTiming]
  simp only [showing, ↓reduceIte, MatchText.finishText, MatchText.stats_replace,
    preMarker, List.utf8Encode_append, ByteArray.append_assoc]
  rfl

theorem forced_stats (d : Document) {limit : Bool} (unknown : d.pre.d = .unknown limit)
    (q : Quote) (old : Nat) :
    run q false (.normal d) old = run q true (.normal d) old := by
  have h : (fields (.normal d)).status = .unknown := by simp [fields, unknown]
  simp only [run, draft, lines, h, beq_self_eq_true, Bool.or_true]

theorem capacity (stats : Bool) (r : Reply) (old cap : Nat)
    (typed : MatchRelA4NumericWidths.MachineReport r)
    (room : bodyBudget r + (if MatchText.verbose stats r then 526 else 338) ≤ cap)
    (word : cap < 2^64) {out : ByteArray}
    (printed : run successfulQuote stats r old = some out) :
    (draft successfulQuote stats r).utf8Encode.size + 337 ≤ cap ∧ out.size ≤ cap := by
  obtain ⟨fits,rfl⟩ := (printed_iff (fun _ _ => rfl) stats old out).mp printed
  refine ⟨?_, MatchRelA4TextCapacity.source_text_budget stats r typed fits cap room word⟩
  rw [draft_exact]
  have bound := MatchRelA4TextCapacity.draft_text_capacity stats r typed
  unfold MatchRelA4OutputCapacity.bytes at bound
  cases h : MatchText.verbose stats r <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at bound room <;> omega

end RegexRel.SourceMatch.TextOut
