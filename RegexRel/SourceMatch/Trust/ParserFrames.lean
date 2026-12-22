module

public import RegexRel.SourceMatch.Trust.ParserReleases
public import RegexRel.SourceMatch.Trust.RepeatParser
public import RegexRel.SourceMatch.Trust.FaultReturn

/-! The grammar boundary precedes default-hint installation. On the flat
literal fragment, a routine and its starting scalar index identify a call.
Record each return in execution order, keeping the entry PC distinct from
the drop PCs and register numbers emitted by the decoded exit. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserFrames

open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)

structure Image (mir : String) where
  base : RepeatParser.Image mir
  faults : FaultReturn.Image mir

instance {mir : String} : Coe (Image mir) (RepeatParser.Image mir) := ⟨Image.base⟩

structure Event where
  routine : ParserReleases.Routine
  pos : Nat
  pc : Nat
  drops : List (Nat × Nat)
  deriving DecidableEq, Repr

def raw (result : ParserSites.Result Parsed) : Except FrontendError Parsed :=
  result.mapError fun e => MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e)

end RegexRel.SourceMatch.Trust.ParserFrames
