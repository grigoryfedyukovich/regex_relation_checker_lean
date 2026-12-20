module

public import RegexRel.SourceMatch.ParseSafety
public import RegexRel.MatchRelB2FaultPriority

/-!
# Parser regression controls

Closed controls are checked against the public result of the parser.
They also test failures where erasing the annotated fault before reporting
would change the selected kind or the public byte interval.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Parse.Controls

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirCaptured (hintChanged)
open MatchCLI (fallback)

def standard : NativeConfig := {}
def unicode : NativeConfig := { alphabet := .unicode }
def bounded : NativeConfig := { repeatLimit := 2 }

def observed (cfg : NativeConfig) (s : String) : Except FrontendError Nat :=
  (run cfg s).map RustParserRecursive.Parsed.next

theorem observed_ok (cfg : NativeConfig) (s : String) (n : Nat) :
    observed cfg s = .ok n ↔ ∃ tree, run cfg s = .ok tree ∧ tree.next = n := by
  unfold observed
  cases run cfg s <;> simp [Except.map]

theorem observed_error (cfg : NativeConfig) (s : String) (e : FrontendError) :
    observed cfg s = .error e ↔ run cfg s = .error e := by
  unfold observed
  cases run cfg s <;> simp [Except.map]

set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

theorem compound_success :
    observed bounded "^([a-z]|\\d){2}$" = .ok 15 := by
  rw [observed, run_exact]
  cbv

theorem unicode_success : observed unicode "雪+" = .ok 2 := by
  rw [observed, run_exact]
  cbv

theorem empty_alternatives : observed standard "|a|" = .ok 3 := by
  rw [observed, run_exact]
  cbv

theorem multi_byte_eof :
    run unicode "é{2" = .error ⟨.syntax, "unterminated repetition", ⟨2,4⟩, some fallback⟩ := by
  rw [run_exact]
  with_unfolding_all rfl

theorem validation_priority :
    run standard "a^)" = .error ⟨.syntax, "unexpected character ')'", ⟨2,3⟩, some fallback⟩ := by
  rw [run_exact]
  with_unfolding_all rfl

theorem nested_anchor :
    run standard "a(^b)" = .error ⟨.unsupported,
      "anchors are only supported at the outer full-expression boundary", ⟨2,3⟩, some fallback⟩ := by
  rw [run_exact]
  cbv

theorem configured_limit :
    run bounded "a{3}" = .error ⟨.unsupported,
      MatchCLI.limitText 2 3 (some 3), ⟨1,4⟩, some fallback⟩ := by
  rw [run_exact]
  with_unfolding_all rfl

theorem overflow_priority :
    run bounded "a{18446744073709551616}" = .error ⟨.syntax,
      "repetition bound overflows the representable range", ⟨2,22⟩,
      some "use a smaller bound no greater than the platform usize maximum"⟩ := by
  rw [run_exact]
  with_unfolding_all rfl

theorem bad_range_escape (cfg : NativeConfig) :
    run cfg "[\\q-\\" = .error ⟨.unsupported, MatchCLI.unsupportedEscape 'q',
      ⟨1,3⟩, some (MatchCLI.hint .escape)⟩ := by
  rw [run_exact, (MatchRelB2.incomplete_range_escape_parse cfg.policy).1]
  rfl

theorem range_scalar_offsets :
    run unicode "[雪-\\q]" = .error ⟨.unsupported, MatchCLI.unsupportedEscape 'q',
      ⟨5,7⟩, some (MatchCLI.hint .escape)⟩ := by
  rw [run_exact]
  with_unfolding_all rfl

/-- A mutation that loses the opening brace, and one that points to a
scalar interval as though it were a byte interval. -/
theorem wrong_ranges :
    run unicode "é{2" ≠ .error ⟨.syntax, "unterminated repetition", ⟨4,4⟩, some fallback⟩ ∧
    run unicode "é{2" ≠ .error ⟨.syntax, "unterminated repetition", ⟨1,3⟩, some fallback⟩ := by
  rw [multi_byte_eof]
  constructor <;> intro h <;> cases h

theorem missing_default :
    run unicode "é{2" ≠ .error ⟨.syntax, "unterminated repetition", ⟨2,4⟩, none⟩ := by
  rw [multi_byte_eof]
  intro h
  cases h

theorem changed_ceiling :
    run bounded "a{3}" ≠ run standard "a{3}" := by
  have good : observed standard "a{3}" = .ok 4 := by
    rw [observed, run_exact]
    cbv
  obtain ⟨tree, accepted, _⟩ := (observed_ok ..).mp good
  rw [configured_limit, accepted]
  intro h
  contradiction

theorem changed_hint :
    let fault : ParserSites.Fault :=
      ⟨⟨.malformedCount, ⟨4,4⟩⟩, .invalid ⟨⟨2,4⟩, "unterminated repetition", .general⟩⟩
    run unicode "é{2" ≠ .error
      (MatchRelG3Lift.publicError (hintChanged.withDefaultHint (MatchRelB2MirWire.nativeError fault))) := by
  dsimp only
  rw [multi_byte_eof]
  intro eq
  have changed := congrArg FrontendError.hint (Except.error.inj eq)
  exact (by decide : some fallback ≠ some "different source hint") changed

end RegexRel.SourceMatch.Parse.Controls
