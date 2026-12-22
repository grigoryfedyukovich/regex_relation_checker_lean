module

public import RegexRel.SourceMatch.Trust.LiveBudget
public import RegexRel.SourceRelation.Checked.SidedFrames
public import RegexRel.SourceMatch.Trust.FrontendPrefix

/-! Binary resource preflight from raw text. No measured work or parser
    outputs enter this interpreter. Run the checked frame parser only
    after admission, and retain its result for the next call. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.FramePrefix
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open NestedParserStorage (denial)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open RecursiveFrames (Family)
open NestedOperandStorage (Phase)
open OperandRefusal (parserCallerOwners buildCallerOwners)
open FrontendPrefix (Stop Pair compilerStop Grammar)
open CompilerRefusal (Policy)
open LiveBudget (Output view)
set_option maxHeartbeats 2700000

variable {files : PublicPin.Files}

def call (c : FrameMatch.Certificate files) (cfg : NativeConfig)
    (room held : Nat) (phase : Phase) (left : Option Nat) (text : String) :
    Option (Except Stop (Parsed × Nat)) := do
  let work := LiveBudget.run room held text fun bytes =>
    ⟨[], .ok (bytes, SourceRelation.Checked.SidedFrames.parse c cfg text)⟩
  match (view work).2 with
  | .error amount => return .error ⟨phase,.parser (.parseRoom amount),parserCallerOwners left⟩
  | .ok (bytes,result) =>
    match ← result with
    | .error e => return .error ⟨phase,.parser (.source e),parserCallerOwners left⟩
    | .ok tree => return .ok (tree,bytes)

private theorem measured_parse (c : FrameMatch.Certificate files)
    (d : FrontendPrefix.Certificate files) (cfg : NativeConfig) (text : String)
    (w : text.utf8ByteSize < 2^64) (fam : Family text) :
    SourceRelation.Checked.SidedFrames.parse c cfg text =
      some ((Grammar d cfg text w).result.mapError Parse.diagnostic) := by
  rw [SourceRelation.Checked.SidedFrames.parse_exact c cfg text w fam, Grammar,
    ← NestedParserStorage.measure_checked, CharsetMatch.parse_exact _ _ _ w]

def build (a b : Parsed) (lbytes rbytes : Nat) (rl rr : Resources) (room : Nat) :
    Except Stop Pair := do
  let trees := lbytes + rbytes
  let lp : Policy := ⟨rl,room,trees⟩
  let first ← (CompilerPrefix.run a lp).mapError
    (compilerStop .leftBuild a lp (buildCallerOwners lbytes rbytes none))
  let leftBytes := resident first.storage.arena
  let rp : Policy := ⟨rr,room,trees + leftBytes⟩
  let second ← (CompilerPrefix.run b rp).mapError
    (compilerStop .rightBuild b rp (buildCallerOwners lbytes rbytes (some leftBytes)))
  return ⟨a,b,first,second⟩

def run (c : FrameMatch.Certificate files) (cfg : NativeConfig) (left right : String)
    (rl rr : Resources) (room : Nat) : Option (Except Stop Pair) := do
  match ← call c cfg room 0 .leftParse none left with
  | .error stop => return .error stop
  | .ok (a,lbytes) =>
    match ← call c cfg room lbytes .rightParse (some lbytes) right with
    | .error stop => return .error stop
    | .ok (b,rbytes) => return build a b lbytes rbytes rl rr room

private theorem admitted_result (m : Meter Parsed) (phase : Phase) (left : Option Nat)
    (held room : Nat) (ok : denial room (m.hold held).cuts = none) :
    (do
      let (bytes,result) ← some (m.retained,some (m.result.mapError Parse.diagnostic))
      match ← result with
      | .error e => return .error ⟨phase,.parser (.source e),parserCallerOwners left⟩
      | .ok tree => return .ok (tree,bytes) : Option (Except Stop (Parsed × Nat))) =
    some (FrontendPrefix.parseOperand room held phase left m) := by
  rw [FrontendPrefix.parseOperand,OperandRefusal.parseOperand,ok]
  unfold Meter.retained Meter.result
  cases m.output with
  | error => rfl
  | ok pair => cases pair; rfl

theorem call_exact (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (room held : Nat) (phase : Phase) (left : Option Nat)
    (text : String) (w : text.utf8ByteSize < 2^64) (fam : Family text) :
    call c cfg room held phase left text =
      some (FrontendPrefix.parseOperand room held phase left (Grammar d cfg text w)) := by
  let next := fun bytes : Nat =>
    (⟨[],.ok (bytes,SourceRelation.Checked.SidedFrames.parse c cfg text)⟩ :
      Output (Nat × Option (Except MatchRelA4Unsupported.FrontendError Parsed)))
  dsimp only [call]
  cases h : denial room ((Grammar d cfg text w).hold held).cuts with
  | some x =>
    obtain ⟨_,_,_,_,_,first⟩ := LiveBudget.first_stop (α := Nat × Option
      (Except MatchRelA4Unsupported.FrontendError Parsed)) d.caller.parser cfg text w fam room held h
    rw [first next, FrontendPrefix.parseOperand,OperandRefusal.parseOperand,h]
    rfl
  | none =>
    rw [LiveBudget.paid d.caller.parser cfg text w fam room held h next]
    unfold next
    rw [measured_parse c d cfg text w fam]
    exact admitted_result _ _ _ _ _ h

/-- The admitted domain has no additional unavailability. The projection
    compares all four phases including the two live tree owners during
    compilation and the retained first graph during right construction. -/
theorem run_exact (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (lf : Family left) (rf : Family right)
    (rl rr : Resources) (room : Nat) :
    run c cfg left right rl rr room =
      some (FrontendPrefix.run d cfg left right lw rw rl rr room) := by
  simp only [run, FrontendPrefix.run,call_exact c d cfg room 0 .leftParse none left lw lf,
    call_exact c d cfg room _ .rightParse _ right rw rf,Bind.bind, Option.bind_some, Except.bind]
  cases FrontendPrefix.parseOperand room 0 .leftParse none (Grammar d cfg left lw) with
  | error => rfl
  | ok pair =>
    obtain ⟨a,bytes⟩ := pair
    dsimp only [pure,Pure.pure,Option.bind]
    cases FrontendPrefix.parseOperand room bytes .rightParse (some bytes)
      (Grammar d cfg right rw) with
    | error => rfl
    | ok pair => cases pair; rfl

theorem both_graphs (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (lf : Family left) (rf : Family right)
    (rl rr : Resources) (room : Nat) {p : Pair}
    (done : run c cfg left right rl rr room = some (.ok p)) :
    FrontendPrefix.PairEvidence d cfg left right p := by
  rw [run_exact c d cfg left right lw rw lf rf] at done
  exact FrontendPrefix.run_checked d cfg left right lw rw rl rr room (Option.some.inj done)

/-- No left operand effect is followed by a right call on the first
    refused left charge. Both the later text and compiler limits are free. -/
theorem left_stop (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (left right : String) (w : left.utf8ByteSize < 2^64)
    (fam : Family left) (rl rr : Resources) (room x : Nat)
    (stop : denial room (((Grammar d cfg left w).hold 0).cuts) = some x) :
    run c cfg left right rl rr room =
      some (.error ⟨.leftParse,.parser (.parseRoom x),[]⟩) := by
  rw [run,call_exact c d cfg room 0 .leftParse none left w fam,
    FrontendPrefix.parseOperand,OperandRefusal.parseOperand,stop]
  rfl

private theorem issued (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (text : String) (w : text.utf8ByteSize < 2^64)
    (cs : List Char) (eq : text.toList = cs) (live : cs ≠ []) (low : RecursiveFrames.Lower cs)
    (room : Nat) (fit : denial room (((Grammar d cfg text w).hold 0).cuts) = none) :
    call c cfg room 0 .leftParse none text =
      some (.ok (RecursiveFrames.tree text cs,CostProjection.retained cs.length)) := by
  have source : text.toList = cs ++ VectorFrames.suffix false := by
    simpa [VectorFrames.suffix] using eq
  have fam : Family text := ⟨cs,false,source,live,low⟩
  dsimp only [call]
  rw [LiveBudget.paid d.caller.parser cfg text w fam room 0 fit,
    (CostProjection.measured d.caller.parser cfg text w cs false source live low).2,
    SourceRelation.Checked.SidedFrames.parse,
    RecursiveFrames.success c.decoded (FrameMatch.image c) c.base.hint cfg text w cs eq live low]
  rfl

/-- The left ownership entry comes from the returned tree and its
    retained vector payload. No left parse outcome is supplied. -/
theorem right_stop (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (rf : Family right) (rl rr : Resources) (room x : Nat)
    (cs : List Char) (eq : left.toList = cs) (live : cs ≠ []) (low : RecursiveFrames.Lower cs)
    (fit : denial room (((Grammar d cfg left lw).hold 0).cuts) = none)
    (stop : denial room (((Grammar d cfg right rw).hold (CostProjection.retained cs.length)).cuts)
      = some x) :
    run c cfg left right rl rr room =
      some (.error ⟨.rightParse,.parser (.parseRoom x),[(.leftTree,CostProjection.retained cs.length)]⟩) := by
  simp only [run,issued c d cfg left lw cs eq live low room fit,Bind.bind,Option.bind_some]
  rw [call_exact c d cfg _ _ _ _ right rw rf,FrontendPrefix.parseOperand,
    OperandRefusal.parseOperand,stop]
  rfl

theorem right_syntax (c : FrameMatch.Certificate files) (d : FrontendPrefix.Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (rl rr : Resources) (room : Nat)
    (a b : List Char) (le : left.toList = a) (re : right.toList = b ++ ['{','2'])
    (al : a ≠ []) (bl : b ≠ []) (lo : RecursiveFrames.Lower a) (ro : RecursiveFrames.Lower b)
    (fit : denial room (((Grammar d cfg left lw).hold 0).cuts) = none)
    (fits : denial room (((Grammar d cfg right rw).hold (CostProjection.retained a.length)).cuts)
      = none) :
    run c cfg left right rl rr room =
      some (.error ⟨.rightParse,.parser (.source (RecursiveFrames.diagnostic right)),
        [(.leftTree,CostProjection.retained a.length)]⟩) := by
  have rf : Family right := ⟨b,true,re,bl,ro⟩
  simp only [run,issued c d cfg left lw a le al lo room fit,Bind.bind,Option.bind_some]
  dsimp only [call]
  rw [LiveBudget.paid d.caller.parser cfg right rw rf room _ fits,
    SourceRelation.Checked.SidedFrames.parse,
    RecursiveFrames.failure c.decoded (FrameMatch.image c) c.base.hint cfg right rw b re bl ro]
  rfl

end RegexRel.SourceMatch.Trust.FramePrefix
