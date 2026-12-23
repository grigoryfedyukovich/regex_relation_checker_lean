module

public import RegexRel.SourceMatch.Trust.LeafErrorExec

/-! Reconstructed boundary. The escape computation here delegates to
the ZIP 40 charset implementation, followed by the fault constructor. -/
@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafEscapeFrames
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open ParserFrames (Image raw)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
variable {mir : String}

def read (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Option (Except FrontendError Parsed) :=
  match CharsetMatch.escapeNode im.base.charset a p s i with
  | .ok tree => some (.ok tree)
  | .error f => (FaultReturn.beforeDefault im.faults f).map Except.error

theorem read_exact (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    read im a p s i = some (raw (CharsetMatch.escapeNode im.base.charset a p s i)) := by
  unfold read
  cases CharsetMatch.escapeNode im.base.charset a p s i with
  | ok _ => rfl
  | error f => simp only [FaultReturn.before_default_exact]; rfl

end RegexRel.SourceMatch.Trust.LeafEscapeFrames
