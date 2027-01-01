import RegexRel.OneReader.MatchValidatorWorld
import RegexRel.OneReader.MatchValidatorCapture

namespace RegexRel.OneReader.MatchValidatorService
/-- The returned triple includes the witness relation-string retirement. The
caller must propagate it, not discard the sub-interpreter journal. -/
def invoke (image : Array String) (elapsed : Nat) (report raw : Val)
    (subject : String) (fuel : Nat) : Option (Val × Val × Val) := do
  guard (check image)
  let code ← compile pinnedText
  let final ← run (world image elapsed) code fuel 0 (start report raw subject)
  return (final 0,final 800,final 901)

theorem denied_capture {image elapsed report raw subject fuel}
    (gate : check image = false) :
    invoke image elapsed report raw subject fuel = none := by
  simp [invoke,guard,gate]

end RegexRel.OneReader.MatchValidatorService
