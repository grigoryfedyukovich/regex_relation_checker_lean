import RegexRel.OneReader.GroupSccCursor
import RegexRel.OneReader.GroupSccCompose

/-! All three typed cursor methods work in the very same fresh-frame
recursive world used by the SCC. These strengthen the earlier separate
cursor-world links; they do not count as new model rows. -/
namespace RegexRel.OneReader.ParserGroup
open RustParserStream

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem bumpAnyRun (input : String) (pos : Nat) (config : Val)
    (fits : input.toList.length < 2^64) :
    HasRun .bump (Owner input pos config) (Cursor.result (bump input pos).1)
      (Owner input (bump input pos).2 config) := by
  cases h : peek input pos with
  | none => simpa [bump,h] using bumpRunEof input pos config h
  | some e =>
    have room := (bump_success input pos e h).2.1
    have good : pos+1 < 2^64 := by omega
    simpa [bump,h] using bumpRun input pos config e h good

/-- Full typed semantics of the three captured cursor bodies, with shared
stable fuel bounds and no model-valued substitute for a recursive call. -/
theorem typedCursorBodies (image : Array String) (input : String) (pos : Nat)
    (fits : input.toList.length < 2^64) (checked : checkFixed image = true) :
    ∃ d b, ∀ d' b', d ≤ d' → b ≤ b' →
      runChecked image {} d' b' .peek input pos =
          some (Cursor.result (peek input pos),Owner input pos unit) ∧
      runChecked image {} d' b' .bump input pos =
          some (Cursor.result (bump input pos).1,Owner input (bump input pos).2 unit) ∧
      runChecked image {} d' b' .offset input pos =
          some (.nat (currentOffset input pos),Owner input pos unit) := by
  obtain ⟨d,b,ran⟩ := groupEventuallyAnd (groupEventuallyCall (peekRun input pos unit))
    (groupEventuallyAnd (groupEventuallyCall (bumpAnyRun input pos unit fits))
      (groupEventuallyCall (offsetRun input pos unit)))
  refine ⟨d,b,fun d' b' hd hb => ?_⟩
  obtain ⟨p,bu,o⟩ := ran d' b' hd hb
  exact ⟨by rw [← checked_agreement image {} d' b' .peek input pos checked]; simpa only [runFixed,checked,ite_true,Owner] using p,
    by rw [← checked_agreement image {} d' b' .bump input pos checked]; simpa only [runFixed,checked,ite_true,Owner] using bu,
    by rw [← checked_agreement image {} d' b' .offset input pos checked]; simpa only [runFixed,checked,ite_true,Owner] using o⟩

end RegexRel.OneReader.ParserGroup
