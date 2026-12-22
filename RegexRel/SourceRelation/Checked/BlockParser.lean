module

public import RegexRel.SourceRelation.Checked.TextPreparation
public import RegexRel.SourceMatch.Trust.FaultReturn
public import RegexRel.SourceMatch.Trust.ParserReleases

/-! The retained cleanup result gives the same parse as the recursive
fault constructor. The command executes one parse per selected operand.
The separate fault derivation is a proof about that result. -/

@[expose] public section
namespace RegexRel.SourceRelation.Checked.BlockParser

open SourceMatch SourceMatch.Trust
open RelationModel (Request)
open RegexScalarCodec (QueryInput)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustParserRecursive (Parsed)
open ParserReleases (Returned)
open MatchRelB2MirEndpoint (defaultAddress)

structure Image (mir : String) where
  exits : ParserReleases.Program
  decoded : ParserReleases.decode mir = some exits
  faults : FaultReturn.Image mir

def load (mir : String) : Option (Image mir) := do
  match h : ParserReleases.decode mir with
  | none => none
  | some exits => return ⟨exits,h,← FaultReturn.load mir⟩

variable {pin : Canonical.Capture} {pg : CommandTrace.Program pin}

def parse (im : Image pin.mir) (p : TextPreparation.Image pg) (cfg : NativeConfig) (text : String) :=
  ParserReleases.parse im.exits p.grammar.sh cfg text

theorem parse_exact (im : Image pin.mir) (p : TextPreparation.Image pg)
    (cfg : NativeConfig) (text : String) :
    (parse im p cfg text).map Returned.output = ClassCompilation.parse p.grammar cfg text :=
  (ParserReleases.parse_exact im.decoded p.grammar.sh cfg text).trans
    (ClassCompilation.substitute p.grammar cfg text).symm

theorem fault_path (im : Image pin.mir) (p : TextPreparation.Image pg)
    (cfg : NativeConfig) (text : String) (width : text.utf8ByteSize < 2^64) :
    (parse im p cfg text).map Returned.output = FaultReturn.parse im.faults defaultAddress cfg.policy text := by
  rw [parse_exact,ClassCompilation.parse_exact _ cfg text width,
    FaultReturn.parse_exact _ _ _ text width,Parse.run_exact]
  cases ParserSites.parse cfg.policy text <;> rfl

def parseAt (im : Image pin.mir) (p : TextPreparation.Image pg) (cfg : NativeConfig) (side : Side) (text : String) :
    Option (Except FrontendError Parsed) := do
  let parsed ← (parse im p cfg text).map Returned.output
  let (failed, unsupported, expected) := match parsed with
    | .ok _ => (false, false, match side with
      | .regex => 5 | .left => 14 | .right => 23)
    | .error error =>
      let unsupported := decide (error.kind = .unsupported)
      (true, unsupported, match side with
        | .regex => if unsupported then 7 else 8
        | .left => if unsupported then 16 else 17
        | .right => if unsupported then 25 else 26)
  guard (CallRoute.parsePC p.selection.calls side failed unsupported == some expected)
  return parsed

theorem side_exact (im : Image pin.mir) (p : TextPreparation.Image pg) (cfg : NativeConfig)
    (side : Side) (text : String) :
    parseAt im p cfg side text = TextPreparation.parseAt p cfg side text := by
  unfold parseAt TextPreparation.parseAt
  rw [parse_exact]
  rfl

theorem same_return (im : Image pin.mir) (p : TextPreparation.Image pg) (cfg : NativeConfig)
    (side : Side) (text : String) (width : text.utf8ByteSize < 2^64)
    {answer : Except FrontendError Parsed} :
    parseAt im p cfg side text = some answer ↔
    (∃ done, parse im p cfg text = some done ∧ done.output = answer) ∧
    FaultReturn.parse im.faults defaultAddress cfg.policy text = some answer := by
  rw [side_exact,TextPreparation.parse_at_exact p cfg side text width,
      ← fault_path im p cfg text width,← Option.map_eq_some_iff,parse_exact,
      ClassCompilation.parse_exact _ cfg text width]
  exact ⟨fun h => ⟨h,h⟩,And.left⟩

def read (im : Image pin.mir) (p : TextPreparation.Image pg) (cfg : NativeConfig) :
    Request → Option (Except FrontendFailure QueryInput)
  | .empty text => do
    match ← parseAt im p cfg .regex text with
    | .error error => return .error (frontendFailure .regex error)
    | .ok tree => return .ok (.single (.source text tree.expr))
  | .pair kind left right => do
    match ← parseAt im p cfg .left left with
    | .error error => return .error (frontendFailure .left error)
    | .ok first =>
      match ← parseAt im p cfg .right right with
      | .error error => return .error (frontendFailure .right error)
      | .ok second => return .ok (.paired kind (.source left first.expr) (.source right second.expr))

theorem read_exact (im : Image pin.mir) (p : TextPreparation.Image pg) (cfg : NativeConfig) :
    read im p cfg = TextPreparation.read p cfg := by
  funext x
  cases x <;> simp only [read,side_exact,TextPreparation.read] <;> rfl

end RegexRel.SourceRelation.Checked.BlockParser
