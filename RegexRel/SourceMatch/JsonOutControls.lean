module

public import RegexRel.SourceMatch.JsonOutMachine
public import RegexRel.MatchRelF3SelectedJsonRecovery

/-! Controls at the actual byte interfaces. Decoding uses the supplied
configuration-prefix length, fixed backend and advertised orientation. -/
@[expose] public section
namespace RegexRel.SourceMatch.JsonOut
open MatchJSON (Text lit dec marker clear)
open MatchCLI (utf Reply)
open MatchRelA4SerdeWriter (writerQuoted writer_quoted_exact)
open MatchRelF3 (readSelectedReply jsonDraft jsonBytes)

theorem escaped_markers (s : String) :
    clear (marker MatchJSON.rendering) (writerQuoted s ++ [',']) = true ∧
    clear (marker MatchJSON.total) (writerQuoted s ++ [',']) = true := by
  rw [writer_quoted_exact]
  exact ⟨MatchJSON.quoted_clear _ _ MatchJSON.keys.1.1 MatchJSON.keys.1.2,
    MatchJSON.quoted_clear _ _ MatchJSON.keys.2.1 MatchJSON.keys.2.2⟩

theorem escaped_cannot_redirect (s : String) (old new : Nat) (tail : Text) :
    let head := writerQuoted s ++ [',']
    edit "rendering_ms" old new
      (utf (head ++ ((marker MatchJSON.rendering ++ dec old) ++ tail))) =
        some (.ok (utf (head ++ ((marker MatchJSON.rendering ++ dec new) ++ tail)))) :=
  edit_split _ _ _ _ _ (escaped_markers s).1

theorem escape_control :
    writerQuoted "雪\n\"\\\t\"rendering_ms\": 0" =
      lit "\"雪\\n\\\"\\\\\\t\\\"rendering_ms\\\": 0\"" := by
  rw [writer_quoted_exact]
  decide +kernel

private theorem one : dec 1 = ['1'] := by rw [dec,Nat.toDigits_of_lt_base (by decide)]; simp
private theorem three : dec 3 = ['3'] := by rw [dec,Nat.toDigits_of_lt_base (by decide)]; simp

/-- The native helper is a substring replacement. An incorrect previous
value need not produce a missing-field diagnostic. -/
theorem mismatch_control :
    edit "rendering_ms" 1 3 (utf (lit "{\"rendering_ms\": 12}")) =
      some (.ok (utf (lit "{\"rendering_ms\": 32}"))) := by
  have step := edit_split "rendering_ms" 1 3 ['{'] ['2','}'] (by decide +kernel)
  rw [one,three] at step
  exact step

theorem duplicate_control :
    edit "total_ms" 1 3 (utf (lit "{\"total_ms\": 1,\"total_ms\": 1}")) =
      some (.ok (utf (lit "{\"total_ms\": 3,\"total_ms\": 1}"))) := by
  have step := edit_split "total_ms" 1 3 ['{'] (lit ",\"total_ms\": 1}") (by decide +kernel)
  rw [one,three] at step
  exact step

theorem empty_draft_control (old new total total' : Nat) :
    patches old new total total' ByteArray.empty = some (.error (missing "rendering_ms")) := by
  apply first_absent
  apply (find_miss ..).mpr
  intro i h
  have positive : 0 < (formatArg "rendering_ms" old).size := by
    rw [format_arg,utf_eq,MatchBytes.encoded_positive]
    simp [marker]
  have bound := h.1
  rw [ByteArray.size_empty] at bound
  omega

variable (b : RegexConfig.Backend) (m : MatchOrient.Mode) (r : Reply)

theorem final_newline_required (old : Nat) :
    render b m r old ≠ some (.ok (utf (jsonDraft b m r (MatchText.metrics r).2.2))) := by
  intro bad
  have no := render_size _ _ _ _ _ bad
  omega

theorem serialized_or_failed (old : Nat) (msg : String) :
    let n := (utf (jsonDraft b m r old)).size
    run (limited n msg) (invocation b m r old) = render b m r old ∧
    (0 < n → run (limited (n - 1) msg) (invocation b m r old) = some (.error (serdeError msg))) := by
  dsimp only
  rw [limited_run, limited_run, ite_eq_left (Nat.le_refl _)]
  exact ⟨rfl,fun h => ite_eq_right (by omega)⟩

theorem wire_recovery (old : Nat) {x : ByteArray} (sent : render b m r old = some (.ok x)) :
    readSelectedReply b m x = some r := by
  rw [((render_success_iff ..).mp sent).2,MatchRelF3.selected_reply_roundtrip]

noncomputable def recover (b : RegexConfig.Backend) (m : MatchOrient.Mode)
    (headerLength : Nat) (out : ByteArray) :=
  readSelectedReply b m (out.extract headerLength out.size)

theorem prefixed_recovery (old : Nat) {x : ByteArray} (header : ByteArray)
    (sent : render b m r old = some (.ok x)) :
    recover b m header.size (header ++ x) = some r := by
  rw [recover, ByteArray.extract_append_eq_right rfl ByteArray.size_append]
  exact wire_recovery b m r old sent

theorem equal_output_iff {s : Reply} (header : ByteArray) (old prior : Nat)
    {x y : ByteArray} (left : render b m r old = some (.ok x))
    (right : render b m s prior = some (.ok y)) :
    header ++ x = header ++ y ↔ r = s := by
  constructor
  · intro eq
    have read := prefixed_recovery b m r old header left
    rw [eq,prefixed_recovery b m s prior header right] at read
    exact (Option.some.inj read).symm
  · rintro rfl
    rw [((render_success_iff ..).mp left).2,((render_success_iff ..).mp right).2]

theorem status_recovery (old : Nat) {x : ByteArray} (header : ByteArray)
    (sent : render b m r old = some (.ok x)) :
    (recover b m header.size (header ++ x)).map MatchCLI.status = some (MatchCLI.status r) := by
  rw [prefixed_recovery _ _ _ _ _ sent]
  rfl

end RegexRel.SourceMatch.JsonOut
