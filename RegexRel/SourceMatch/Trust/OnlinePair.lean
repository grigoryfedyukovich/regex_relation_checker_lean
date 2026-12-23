module
public import RegexRel.SourceMatch.Trust.FramePrefix
public import RegexRel.SourceMatch.Trust.OnlineParser
public import RegexRel.SourceRelation.Checked.NestedOperands

/-! Two ordered calls. The left parser's retained payload is part of
the right budget. Neither construction starts until both checked frame
parsers succeed. Compiler refusals preserve the already resident owners. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.OnlinePair

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserRecursive (Parsed)
open NestedOperandStorage (Phase)
open FrontendPrefix (Stop Pair Grammar Certificate)
open NestedParserStorage (denial)
open OperandRefusal (parserCallerOwners)
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)
open SourceMatch.Resource.FrontendLifetime.Compiler (resident)
open SourceRelation.Checked
variable {files : PublicPin.Files}

def retain : OnlineParser.Answer → Nat
  | .ok (_,bytes) => bytes
  | .error _ => 0

def call (c : FrameMatch.Certificate files) (d : Certificate files) (cfg : NativeConfig)
    (room held : Nat) (phase : Phase) (left : Option Nat) (text : String) :
    Option (Except Stop (Parsed × Nat)) :=
  if w : text.utf8ByteSize < 2^64 then do
    match (OnlineParser.run d.caller.parser cfg text w room held).result with
    | .error req => return .error ⟨phase,.parser (.parseRoom req.bytes),parserCallerOwners left⟩
    | .ok r =>
      match ← NestedOperands.parse c cfg text with
      | .error e => return .error ⟨phase,.parser (.source e),parserCallerOwners left⟩
      | .ok tree => return .ok (tree,retain r)
  else none

def run (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (rl rr : Resources) (room : Nat) :
    Option (Except Stop Pair) := do
  match ← call c d cfg room 0 .leftParse none left with
  | .error stop => return .error stop
  | .ok (a,lbytes) =>
    match ← call c d cfg room lbytes .rightParse (some lbytes) right with
    | .error stop => return .error stop
    | .ok (b,rbytes) => return FramePrefix.build a b lbytes rbytes rl rr room

theorem call_exact (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (room held : Nat) (phase : Phase) (left : Option Nat)
    (text : String) (w : text.utf8ByteSize < 2^64) :
    call c d cfg room held phase left text =
      some (FrontendPrefix.parseOperand room held phase left (Grammar d cfg text w)) := by
  rw [call,dite_eq_left w,FrontendPrefix.parseOperand,OperandRefusal.parseOperand,Grammar]
  cases h : denial room ((NestedParserStorage.measure d.caller.parser cfg text w).hold held).cuts with
  | some n =>
    obtain ⟨req,_,failed,amount,_⟩ := OnlineParser.first_stop (α := Unit) d.caller.parser cfg text w room held h
    simp only [failed,amount]
    rfl
  | none =>
    have parse : NestedOperands.parse c cfg text =
        some ((NestedParserStorage.measure d.caller.parser cfg text w).result.mapError Parse.diagnostic) := by
      rw [NestedOperands.parse_exact c cfg text w,← NestedParserStorage.measure_checked,
        CharsetMatch.parse_exact _ cfg text w]
    rw [(OnlineParser.admitted d.caller.parser cfg text w room held h).2]
    simp only [parse,Meter.result]
    rcases (NestedParserStorage.measure d.caller.parser cfg text w).output with e|⟨x,b⟩ <;> rfl

theorem run_exact (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (room : Nat) :
    run c d cfg left right rl rr room =
      some (FrontendPrefix.run d cfg left right lw rw rl rr room) := by
  simp only [run,FrontendPrefix.run,call_exact c d cfg room 0 .leftParse none left lw,
    call_exact c d cfg room _ .rightParse _ right rw,Bind.bind,Option.bind_some,Except.bind]
  cases FrontendPrefix.parseOperand room 0 .leftParse none (Grammar d cfg left lw) with
  | error => rfl
  | ok pair =>
    obtain ⟨a,bytes⟩ := pair
    dsimp only [pure,Pure.pure,Option.bind]
    cases FrontendPrefix.parseOperand room bytes .rightParse (some bytes) (Grammar d cfg right rw) with
    | error => rfl
    | ok pair => cases pair; rfl

theorem both_graphs (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (rl rr : Resources) (room : Nat) {p : Pair}
    (done : run c d cfg left right rl rr room = some (.ok p)) :
    FrontendPrefix.PairEvidence d cfg left right p := by
  rw [run_exact c d cfg left right lw rw] at done
  exact FrontendPrefix.run_checked d cfg left right lw rw rl rr room (Option.some.inj done)

/-- All possible right texts, including a text outside the admitted
width, give the same result after a left parse or payload failure. -/
theorem left_first (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left : String) (w : left.utf8ByteSize < 2^64)
    (room : Nat) (stop : Stop)
    (failed : FrontendPrefix.parseOperand room 0 .leftParse none (Grammar d cfg left w) =
      .error stop) (right : String) (rl rr : Resources) :
    run c d cfg left right rl rr room = some (.error stop) := by
  rw [run,call_exact c d cfg room 0 .leftParse none left w,failed]
  rfl

theorem right_refusal (c : FrameMatch.Certificate files) (d : Certificate files)
    (cfg : NativeConfig) (left right : String) (lw : left.utf8ByteSize < 2^64)
    (rw : right.utf8ByteSize < 2^64) (rl rr : Resources) (room bytes n : Nat)
    (a : Parsed) (first : FrontendPrefix.parseOperand room 0 .leftParse none
      (Grammar d cfg left lw) = .ok (a,bytes))
    (second : denial room ((Grammar d cfg right rw).hold bytes).cuts = some n) :
    run c d cfg left right rl rr room =
      some (.error ⟨.rightParse,.parser (.parseRoom n),[(.leftTree,bytes)]⟩) := by
  rw [run,call_exact c d cfg room 0 .leftParse none left lw,first]
  simp only [Bind.bind,Option.bind_some,call_exact c d cfg room _ .rightParse _ right rw]
  rw [FrontendPrefix.parseOperand,OperandRefusal.parseOperand,second]
  rfl

end RegexRel.SourceMatch.Trust.OnlinePair
