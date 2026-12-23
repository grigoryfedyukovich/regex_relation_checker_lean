module

public import RegexRel.SourceMatch.Trust.OnlinePairAudit

/-! Reached failures of the ordered caller, with the actual parsed trees
and the actual left graph still held at their native call boundaries. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlinePairAudit

open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open NestedOperandStorage (Phase)
open FrontendPrefix (Stop Pair Certificate Grammar compilerStop)
open CompilerRefusal (Policy)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)

variable {files : PublicPin.Files}

theorem call_width (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (room held : Nat) (phase : Phase) (left : Option Nat)
    (text : String) {answer : Except Stop (Parsed × Nat)}
    (done : OnlinePair.call c d cfg room held phase left text = some answer) :
    text.utf8ByteSize < 2^64 := by
  by_contra width
  rw [OnlinePair.call,dite_eq_right width] at done
  cases done

theorem original_success (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (room held : Nat) (phase : Phase) (left : Option Nat)
    (text : String) {tree : Parsed} {bytes : Nat}
    (done : OnlinePair.call c d cfg room held phase left text = some (.ok (tree,bytes))) :
    Parse.run cfg text = .ok tree := by
  have width := call_width c d cfg room held phase left text done
  rw [OnlinePair.call_exact c d cfg room held phase left text width] at done
  exact FrontendPrefix.source_operand_ok d cfg text width room held phase left (Option.some.inj done)

theorem call_source_error (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (room held : Nat) (phase : Phase) (left : Option Nat)
    (text : String) (width : text.utf8ByteSize < 2^64) {answer : OnlineParser.Answer}
    {error : FrontendError}
    (paid : (OnlineParser.run d.caller.parser cfg text width room held).result = .ok answer)
    (bad : Parse.run cfg text = .error error) :
    OnlinePair.call c d cfg room held phase left text =
      some (.error ⟨phase,.parser (.source error),OperandRefusal.parserCallerOwners left⟩) := by
  rw [OnlinePair.call,dite_eq_left width,paid,
    SourceRelation.Checked.NestedOperands.parse_exact c cfg text width,bad]
  rfl

/-- A left source error has no right-width premise, and its trace ends
after the left call for every right text and compiler policy. -/
theorem left_source_error (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    (width : left.utf8ByteSize < 2^64) {answer : OnlineParser.Answer} {error : FrontendError}
    (paid : (OnlineParser.run d.caller.parser cfg left width room 0).result = .ok answer)
    (bad : Parse.run cfg left = .error error) :
    run c d cfg left right rl rr room =
      ⟨[.parse .leftParse left 0],some (.error ⟨.leftParse,.parser (.source error),[]⟩)⟩ ∧
    SourceRelation.parsePair cfg left right = .error (SourceRelation.frontendFailure .left error) := by
  constructor
  · rw [run,call_source_error c d cfg room 0 .leftParse none left width paid bad]
    rfl
  · exact SourceRelation.left_failure_precedes cfg left right _ bad

/-- The actual left success supplies its tree and resident bytes. An
admitted right source error releases precisely this tree and ends before
either builder. -/
theorem right_source_error (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a : Parsed} {bytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,bytes)))
    (width : right.utf8ByteSize < 2^64) {answer : OnlineParser.Answer} {error : FrontendError}
    (paid : (OnlineParser.run d.caller.parser cfg right width room bytes).result = .ok answer)
    (bad : Parse.run cfg right = .error error) :
    run c d cfg left right rl rr room =
      ⟨[.parse .leftParse left 0,.retainTree .leftParse a bytes,.parse .rightParse right bytes,
        .release .leftTree bytes],
        some (.error ⟨.rightParse,.parser (.source error),[(.leftTree,bytes)]⟩)⟩ ∧
    SourceRelation.parsePair cfg left right = .error (SourceRelation.frontendFailure .right error) := by
  constructor
  · simp [run,first,call_source_error c d cfg room bytes .rightParse (some bytes) right width paid bad,
      Run.prepend,OperandRefusal.parserCallerOwners,unwind,rollback,releases]
  · exact SourceRelation.right_failure_follows cfg left right a _
      (original_success c d cfg room 0 .leftParse none left first) bad

def parserEvents (left right : String) (a b : Parsed) (lbytes rbytes : Nat) : List Event :=
  [.parse .leftParse left 0,.retainTree .leftParse a lbytes,.parse .rightParse right lbytes,
    .retainTree .rightParse b rbytes]

theorem original_pair (c : FrameMatch.Certificate files) (d : Certificate files) (cfg : NativeConfig)
    (left right : String) (room : Nat) {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes))) :
    SourceRelation.parsePair cfg left right = .ok (a,b) :=
  (SourceRelation.parse_pair_ok cfg left right a b).mpr
    ⟨original_success c d cfg room 0 .leftParse none left first,
      original_success c d cfg room lbytes .rightParse (some lbytes) right second⟩

theorem left_builder_failure (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {fault : CompilerPrefix.Failure (ArenaPlan.reserve a)}
    (failed : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .error fault) :
    let p : Policy := ⟨rl,room,lbytes+rbytes⟩
    let owners := FrontendPrefix.prefixOwners p fault ++ [(.rightTree,rbytes),(.leftTree,lbytes)]
    let stop := ⟨.leftBuild,.builder a p fault,owners⟩
    run c d cfg left right rl rr room =
      ⟨parserEvents left right a b lbytes rbytes ++ [.build .leftBuild a p] ++ releases owners,
        some (.error stop)⟩ ∧
    SourceRelation.parsePair cfg left right = .ok (a,b) := by
  constructor
  · simp only [run,first,second,build,failed,unwind_compiler,Run.prepend]
    simp [parserEvents,compilerStop,OperandRefusal.buildCallerOwners]
  · exact original_pair c d cfg left right room first second

theorem right_builder_failure (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat)
    {a b : Parsed} {lbytes rbytes : Nat}
    (first : OnlinePair.call c d cfg room 0 .leftParse none left = some (.ok (a,lbytes)))
    (second : OnlinePair.call c d cfg room lbytes .rightParse (some lbytes) right =
      some (.ok (b,rbytes)))
    {graph : MatchRelC2Compile.Trace.Fragment (ArenaPlan.reserve a)}
    (built : CompilerPrefix.run a ⟨rl,room,lbytes+rbytes⟩ = .ok graph)
    {fault : CompilerPrefix.Failure (ArenaPlan.reserve b)}
    (failed : CompilerPrefix.run b ⟨rr,room,lbytes+rbytes+resident graph.storage.arena⟩ = .error fault) :
    let lp : Policy := ⟨rl,room,lbytes+rbytes⟩
    let bytes := resident graph.storage.arena
    let rp : Policy := ⟨rr,room,lbytes+rbytes+bytes⟩
    let owners := FrontendPrefix.prefixOwners rp fault ++
      [(.leftGraph,bytes),(.rightTree,rbytes),(.leftTree,lbytes)]
    let stop := ⟨.rightBuild,.builder b rp fault,owners⟩
    run c d cfg left right rl rr room =
      ⟨parserEvents left right a b lbytes rbytes ++
        [.build .leftBuild a lp,.retainLeftGraph a graph,.build .rightBuild b rp] ++ releases owners,
        some (.error stop)⟩ ∧
    SourceRelation.parsePair cfg left right = .ok (a,b) ∧
    Compiler.fromExpr (FrontendPrefix.compiler d) (ArenaPlan.reserve a) a.expr = some graph.graph ∧
    RustNfaArena.NfaWF (ArenaPlan.reserve a) graph.graph := by
  refine ⟨?_,original_pair c d cfg left right room first second,
    CompilerPrefix.graph_exact (FrontendPrefix.compiler_checked d) built,
    CompilerPrefix.graph_closed (FrontendPrefix.compiler_checked d) built⟩
  simp only [run,first,second,build,built,failed,unwind_compiler,Run.prepend]
  simp [parserEvents,compilerStop,OperandRefusal.buildCallerOwners]

end RegexRel.SourceMatch.Trust.OnlinePairAudit
