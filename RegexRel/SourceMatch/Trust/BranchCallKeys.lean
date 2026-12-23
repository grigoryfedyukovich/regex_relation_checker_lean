module

public import RegexRel.SourceMatch.Trust.FrameOwnership

/-! Reconstructed interface used by ReleaseOrigins. At the two
class replacement sites the same call continues with a new accumulator. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.BranchCallKeys

abbrev Key := ParserReleases.Routine × Nat

def terminal (e : ParserFrames.Event) : Bool :=
  !(e.routine == .characterClass && (e.pc == 66 || e.pc == 70))

end RegexRel.SourceMatch.Trust.BranchCallKeys

namespace RegexRel.SourceMatch.Trust.ReleaseOrigins
def keys (es : List ParserFrames.Event) :=
  (es.filter BranchCallKeys.terminal).map FrameOwnership.key
end RegexRel.SourceMatch.Trust.ReleaseOrigins
