module

public import RegexRel.SourceMatch.Trust.OnlinePairRollback
public import RegexRel.SourceRelation.Checked.FrontendReturn

/-! Project the ordered caller events to the pinned relation routine.
The release sites here account for the caller objects. Primitive
admission and local compiler rollback remain in the resource model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlinePairAudit

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open FrontendPrefix (Certificate)
open SourceRelation
open SourceRelation.Checked
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)

variable {files : PublicPin.Files}
variable {pin : Canonical.Capture} {program : CommandTrace.Program pin}

def callerSlot : OperandRefusal.Slot → Option Nat
  | .leftTree => some 19
  | .rightTree => some 34
  | .leftGraph => some 74
  | .argument | .arenaPrefix => none

def callerReleases (events : List Event) : List Nat :=
  events.filterMap fun
    | .release slot _ => callerSlot slot
    | _ => none

theorem builder_arguments {mir cli : String} {caller : CallRoute.Program}
    (checked : CallRoute.decode mir cli = some caller) :
    caller.entryB.drop 20 = [75,77] := by
  rw [(CallRoute.decode_iff.mp checked).2]
  rfl

/-- The caller objects common to the post-graph error exit are the live
left graph, the right tree and the left tree. The injected right-builder
resource stop unwinds those objects in the same relative order. -/
theorem builder_caller_drops {mir cli : String} {caller : CallRoute.Program}
    (checked : CallRoute.decode mir cli = some caller) :
    CallRoute.release [74,34,19] [59,60,61] (caller.errB.drop 5) = true := by
  rw [(CallRoute.decode_iff.mp checked).2]
  rfl

theorem left_return (c : FrameMatch.Certificate files) (d : Certificate files)
    (native : FrontendReturn.Image program) (cfg : NativeConfig)
    (left right : String) (rl rr : Resources) (room : Nat) (width : left.utf8ByteSize < 2^64)
    {answer : OnlineParser.Answer} {error : FrontendError}
    (paid : (OnlineParser.run d.caller.parser cfg left width room 0).result = .ok answer)
    (bad : Parse.run cfg left = .error error) :
    let audit := run c d cfg left right rl rr room
    FrontendReturn.recheck native (SourceRelation.frontendFailure .left error) =
      some ⟨SourceRelation.frontendFailure .left error,
        FrontendReturn.ResultArm.forKind error.kind,callerReleases audit.events,61⟩ := by
  rw [(left_source_error c d cfg left right rl rr room width paid bad).1]
  exact FrontendReturn.recheck_exact native .left error

theorem right_return (c : FrameMatch.Certificate files) (d : Certificate files)
    (native : FrontendReturn.Image program) (cfg : NativeConfig)
    (left right : String) (rl rr : Resources) (room : Nat) {a : Parsed} {bytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,bytes)))
    (width : right.utf8ByteSize < 2^64) {answer : OnlineParser.Answer} {error : FrontendError}
    (paid : (OnlineParser.run d.caller.parser cfg right width room bytes).result = .ok answer)
    (bad : Parse.run cfg right = .error error) :
    let audit := run c d cfg left right rl rr room
    FrontendReturn.recheck native (SourceRelation.frontendFailure .right error) =
      some ⟨SourceRelation.frontendFailure .right error,
        FrontendReturn.ResultArm.forKind error.kind,callerReleases audit.events,61⟩ := by
  rw [(right_source_error c d cfg left right rl rr room first width paid bad).1]
  exact FrontendReturn.recheck_exact native .right error

theorem right_builder_caller_drops (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {graph : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve a)}
    (built : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .ok graph)
    {fault : CompilerPrefix.Failure (ArenaPlan.reserve b)}
    (failed : CompilerPrefix.run b ⟨rr,room,lbytes+rbytes+resident graph.storage.arena⟩ = .error fault)
    {mir cli : String} {caller : CallRoute.Program}
    (checked : CallRoute.decode mir cli = some caller) :
    CallRoute.release (callerReleases (run c d cfg left right rl rr room).events)
      [59,60,61] (caller.errB.drop 5) = true := by
  rw [(right_builder_failure c d cfg left right rl rr room first second built failed).1]
  have order := builder_caller_drops checked
  cases fault with
  | invalidDomain => exact order
  | refused attempt reason =>
    by_cases live : 0 < attempt.pending ⟨rr,room,lbytes+rbytes+resident graph.storage.arena⟩ <;>
      simpa [callerReleases,parserEvents,releases,FrontendPrefix.prefixOwners,live,callerSlot] using order

end RegexRel.SourceMatch.Trust.OnlinePairAudit
