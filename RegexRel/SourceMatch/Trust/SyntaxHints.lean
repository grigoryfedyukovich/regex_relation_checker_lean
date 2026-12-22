module

public import RegexRel.SourceMatch.Trust.ClassCompilation

/-! Interpret the reached with_hint body, its six concrete call sites, and
the return of the error into the parser. Native String conversion, layout
and destruction are represented by a returning conversion and logical
ownership events. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.SyntaxHints

open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelG3Lift (publicError)
open MatchRelB2MirWire (nativeError)
open RustParserRecursive (Parsed)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

inductive Slot where
  | borrowed (s : String)
  | owned (s : String)
  | option (value : Option String)
  | error (e : FrontendError) (hintLive : Bool)
  | result (e : FrontendError)
  | operand

abbrev Frame := List (Nat × Slot)

def Frame.read (f : Frame) (slot : Nat) : Option Slot := f.lookup slot

def Frame.erase (f : Frame) (slot : Nat) : Frame := f.filter (fun row => row.1 != slot)

def Frame.put (f : Frame) (slot : Nat) (value : Slot) : Option Frame := do
  guard (f.read slot).isNone
  return (slot, value) :: f

def Frame.move (f : Frame) (slot : Nat) : Option (Slot × Frame) :=
  (f.read slot).map (·, f.erase slot)

def Frame.dropHint (f : Frame) (owner field : Nat) : Option (Option String × Frame) := do
  guard (field == 4)
  let .error e true ← f.read owner | none
  let rest ← (f.erase owner).put owner (.error {e with hint := none} false)
  return (e.hint, rest)

def Frame.install (f : Frame) (owner field source : Nat) : Option Frame := do
  guard (field == 4)
  let (.option value, afterMove) ← f.move source | none
  let .error e false ← afterMove.read owner | none
  (afterMove.erase owner).put owner (.error {e with hint := value} true)

structure Code where
  converted : Nat
  argument : Nat
  convertNext : Nat
  someSlot : Nat
  someInput : Nat
  droppedOwner : Nat
  droppedField : Nat
  dropNext : Nat
  writtenOwner : Nat
  writtenField : Nat
  installed : Nat
  result : Nat
  resultInput : Nat
  deriving DecidableEq, Repr

def Code.canonical : Code := ⟨4, 2, 1, 3, 4, 1, 4, 2, 1, 4, 3, 0, 1⟩

inductive Event where
  | convert (argument result : Nat)
  | wrap (source destination : Nat)
  | dropHint (owner field : Nat) (previous : Option String)
  | install (source owner field : Nat)
  | move (source destination : Nat)
  deriving DecidableEq, Repr

structure BodyTrace where
  output : FrontendError
  events : List Event
  live : List Nat

/-- A successful conversion produces an owned String. None models a service
refusal before any move or drop in the next MIR block. -/
def Code.execute (code : Code) (convert : String → Option String) (initial : Frame) :
    Option BodyTrace := do
  let .borrowed text ← initial.read code.argument | none
  let string ← convert text
  let f ← initial.put code.converted (.owned string)
  guard (code.convertNext == 1)
  let (.owned value, rest) ← f.move code.someInput | none
  let staged ← rest.put code.someSlot (.option (some value))
  let (old, cleared) ← staged.dropHint code.droppedOwner code.droppedField
  guard (code.dropNext == 2)
  let updated ← cleared.install code.writtenOwner code.writtenField code.installed
  let (.error e true, remaining) ← updated.move code.resultInput | none
  let final ← remaining.put code.result (.error e true)
  let .error returned true ← final.read 0 | none
  return ⟨returned, [.convert code.argument code.converted, .wrap code.someInput code.someSlot,
    .dropHint code.droppedOwner code.droppedField old,
    .install code.installed code.writtenOwner code.writtenField, .move code.resultInput code.result],
    final.map Prod.fst⟩

def arguments (e : FrontendError) (text : String) : Frame :=
  [(1, .error e true), (2, .borrowed text)]

def bodyEvents (old : Option String) : List Event :=
  [.convert 2 4, .wrap 4 3, .dropHint 1 4 old, .install 3 1 4, .move 1 0]

theorem body_exact (convert : String → Option String) (e : FrontendError) (text : String) :
    Code.canonical.execute convert (arguments e text) =
      (convert text).map (fun owned =>
        ⟨{e with hint := some owned}, bodyEvents e.hint, [0, 2]⟩) := by
  unfold Code.execute
  rw [show Frame.read (arguments e text) Code.canonical.argument = some (.borrowed text) by rfl]
  simp only [Bind.bind, Option.bind_some]
  cases convert text <;> rfl

theorem stale_convert_destination (e : FrontendError) (text initial : String) :
    Code.canonical.execute some ((4, .owned initial) :: arguments e text) = none := by rfl

theorem stale_some_destination (e : FrontendError) (text : String) (initial : Option String) :
    Code.canonical.execute some ((3, .option initial) :: arguments e text) = none := by rfl

theorem stale_return_destination (e old : FrontendError) (text : String) :
    Code.canonical.execute some ((0, .error old true) :: arguments e text) = none := by rfl

theorem stale_hint_destination (e : FrontendError) (text : String) :
    Frame.install ((3, .option (some text)) :: arguments e text) 1 4 3 = none := by rfl

/-- A numeric hole captures one canonical decimal MIR local or block number.
The static type, projection, operand mode and edge spelling still match. -/
def scan : List Char → List Char → Option (List Nat)
  | [], [] => some []
  | [], _ => none
  | '§' :: rest, actual => do
    let digits := String.ofList (actual.takeWhile Char.isDigit)
    let value ← digits.toNat?
    guard (toString value == digits)
    return value :: (← scan rest (actual.dropWhile Char.isDigit))
  | _ :: _, [] => none
  | c :: rest, d :: tail => if c == d then scan rest tail else none

def rowsAt (rows : Array String) (spec : List (Nat × String)) : Option (List Nat) :=
  (spec.mapM fun (line, pattern) => do
    scan (pattern : String).toList (← rows[line - 1]?).toList).map List.flatten

def Code.read (rows : Array String) : Option Code := do
  let [output,input,nextOpt,opt,owned,dropBase,dropField,nextWrite,base,field,srcLocal,result,resInput] ←
    rowsAt rows [
      (53628, "fn parser::<impl at src/parser.rs:24:1: 24:19>::with_hint(_1: FrontendError, _2: impl Into<String>) -> FrontendError {"),
      (53631, "    let mut _0: parser::FrontendError;"),
      (53632, "    let mut _3: std::option::Option<std::string::String>;"),
      (53633, "    let mut _4: std::string::String;"),
      (53635, "    bb0: {"),
      (53636, "        _§ = <impl Into<String> as Into<std::string::String>>::into(copy _§) -> [return: bb§, unwind unreachable];"),
      (53637, "    }"),
      (53639, "    bb1: {"),
      (53640, "        _§ = std::option::Option::<std::string::String>::Some(move _§);"),
      (53641, "        drop((_§.§: std::option::Option<std::string::String>)) -> [return: bb§, unwind unreachable];"),
      (53642, "    }"),
      (53644, "    bb2: {"),
      (53645, "        (_§.§: std::option::Option<std::string::String>) = move _§;"),
      (53646, "        _§ = move _§;"),
      (53647, "        return;"),
      (53648, "    }"),
      (53649, "}")] | none
  return ⟨output,input,nextOpt,opt,owned,dropBase,dropField,nextWrite,base,field,srcLocal,result,resInput⟩

inductive Site where
  | suffix | lower | overflow | group | escape | unicode
  deriving DecidableEq, Repr

def Site.hint : Site → String
  | .suffix => MatchCLI.hint .suffix
  | .lower => MatchCLI.help .lower
  | .overflow => MatchCLI.help .overflow
  | .group => MatchCLI.hint .group
  | .escape => MatchCLI.hint .escape
  | .unicode => MatchCLI.hint .unicode

inductive Tail where
  | bare (pc : Nat)
  | result (pc output source join terminal : Nat) (operand : Option Nat)
  deriving DecidableEq, Repr

structure Call where
  born : Nat
  source : Nat
  result : Nat
  next : Nat
  text : String
  tail : Tail
  deriving DecidableEq, Repr

def Site.canonical : (s : Site) → Call
  | .suffix => ⟨42,42,41,35,Site.suffix.hint,.result 35 0 41 61 59 (some 2)⟩
  | .lower => ⟨2,2,0,4,Site.lower.hint,.bare 4⟩
  | .overflow => ⟨2,2,0,5,Site.overflow.hint,.bare 5⟩
  | .group => ⟨24,24,23,29,Site.group.hint,.result 29 0 23 71 71 none⟩
  | .escape => ⟨48,48,47,61,Site.escape.hint,.result 61 0 47 63 63 none⟩
  | .unicode => ⟨10,10,9,9,Site.unicode.hint,.result 9 0 9 12 12 none⟩

def Site.line : Site → Nat
  | .suffix => 54989
  | .lower => 55839
  | .overflow => 56109
  | .group => 56419
  | .escape => 57084
  | .unicode => 57235

def Site.creation : Site → String
  | .suffix => "        _§ = FrontendError::unsupported::<std::string::String>(move _43, move _52) -> [return: bb34, unwind unreachable];"
  | .lower => "        _§ = FrontendError::syntax::<&str>(const \"expected a decimal lower bound after '{'\", move _3) -> [return: bb3, unwind unreachable];"
  | .overflow => "        _§ = FrontendError::syntax::<&str>(const \"repetition bound overflows the representable range\", move _3) -> [return: bb4, unwind unreachable];"
  | .group => "        _§ = FrontendError::unsupported::<&str>(const \"lookaround, inline flags, and non-capturing group prefixes are not supported\", move _25) -> [return: bb28, unwind unreachable];"
  | .escape => "        _§ = FrontendError::unsupported::<std::string::String>(move _49, copy _17) -> [return: bb60, unwind unreachable];"
  | .unicode => "        _§ = FrontendError::unsupported::<std::string::String>(move _11, copy _3) -> [return: bb8, unwind unreachable];"

def Site.finalLine : Site → Nat
  | .suffix => 55113
  | .lower => 55842
  | .overflow => 56112
  | .group => 56623
  | .escape => 57098
  | .unicode => 57253

def Site.readTail (s : Site) (rows : Array String) : Option Tail := do
  let [fin] ← rowsAt rows [(s.finalLine, "    bb§: {"), (s.finalLine + 1, "        return;"),
    (s.finalLine + 2, "    }")] | none
  if s = .lower || s = .overflow then return .bare fin
  let [pc,output,source,join] ← rowsAt rows [
    (s.line + 3, "    bb§: {"),
    (s.line + 4, "        _§ = Result::<Expr, FrontendError>::Err(move _§);"),
    (s.line + 5, "        goto -> bb§;"),
    (s.line + 6, "    }")] | none
  if s = .suffix then
    let [flag,cleanup,afterDrop,dropBlock,entry,clearBlock,jump] ← rowsAt rows [
      (54825, "        _§ = const true;"),
      (55117, "    bb60: {"),
      (55118, "        drop(_§) -> [return: bb§, unwind unreachable];"),
      (55121, "    bb§: {"),
      (55122, "        switchInt(copy _88) -> [0: bb58, otherwise: bb§];"),
      (55108, "    bb§: {"),
      (55109, "        _88 = const false;"),
      (55110, "        goto -> bb§;")] | none
    guard (flag == 88 && afterDrop == clearBlock && dropBlock == join && entry == 60 && jump == fin)
    return .result pc output source join fin (some cleanup)
  else
    guard (join == fin)
    return .result pc output source join fin none

def Site.read (s : Site) (rows : Array String) : Option Call := do
  let [born] ← rowsAt rows [(s.line - 4, s.creation)] | none
  let row ← rows[s.line - 1]?
  let [startText,rest] := row.splitOn "const \"" | none
  let [text,endText] := rest.splitOn "\")" | none
  let [result,source,next] ← scan
    "        _§ = FrontendError::with_hint::<&str>(move _§, const \"\") -> [return: bb§, unwind unreachable];".toList
    (startText ++ "const \"\")" ++ endText).toList | none
  let tail ← s.readTail rows
  return ⟨born,source,result,next,text,tail⟩

structure Program where
  body : Code
  suffix : Call
  lower : Call
  overflow : Call
  group : Call
  escape : Call
  unicode : Call
  deriving DecidableEq, Repr

def Program.site (p : Program) : Site → Call
  | .suffix => p.suffix
  | .lower => p.lower
  | .overflow => p.overflow
  | .group => p.group
  | .escape => p.escape
  | .unicode => p.unicode

def Program.canonical : Program :=
  ⟨Code.canonical, Site.suffix.canonical, Site.lower.canonical, Site.overflow.canonical,
    Site.group.canonical, Site.escape.canonical, Site.unicode.canonical⟩

def candidate (mir : String) : Option Program := do
  let rows := (Artifact.rows mir).toArray
  return ⟨← Code.read rows, ← Site.read .suffix rows, ← Site.read .lower rows,
    ← Site.read .overflow rows, ← Site.read .group rows, ← Site.read .escape rows,
    ← Site.read .unicode rows⟩

structure Image (mir : String) where
  program : Program
  read : candidate mir = some program
  exactCode : program = Program.canonical

def decode (mir : String) : Option (Image mir) :=
  match h : candidate mir with
  | none => none
  | some p => if exactCode : p = Program.canonical then some ⟨p,h,exactCode⟩ else none

structure Trace where
  output : FrontendError
  body : BodyTrace
  resume : Nat
  returnedAt : Nat
  released : List Nat
  live : List Nat

def Site.owners : Site → Frame
  | .suffix => [(2, .operand)]
  | _ => []

/-- Move the original error from the caller into the new frame. Returning
through an Expr error consumes the fresh diagnostic and packs Result::Err.
The suffix arm also releases its previously initialized operand. -/
def Program.run (p : Program) (s : Site) (convert : String → Option String)
    (e : FrontendError) : Option Trace := do
  let code := p.site s
  let entered ← s.owners.put code.born (.error e true)
  let (.error argument true, caller) ← entered.move code.source | none
  let trace ← p.body.execute convert (arguments argument code.text)
  let returned ← caller.put code.result (.error trace.output true)
  match code.tail with
  | .bare pc =>
    guard (pc == code.next)
    let .error out true ← returned.read 0 | none
    return ⟨out,trace,pc,pc,[],returned.map Prod.fst⟩
  | .result pc destination source _ final operand =>
    guard (pc == code.next)
    let (.error out true, rest) ← returned.move source | none
    let packed ← rest.put destination (.result out)
    let (clean, released) ← match operand with
      | none => some (packed, [])
      | some slot => do
        let (.operand, cleaned) ← packed.move slot | none
        pure (cleaned, [slot])
    let .result result ← clean.read 0 | none
    return ⟨result,trace,pc,final,released,clean.map Prod.fst⟩

def Site.continuation (s : Site) : Nat := s.canonical.next
def Site.returnedAt (s : Site) : Nat :=
  match s.canonical.tail with
  | .bare pc | .result _ _ _ _ pc _ => pc

def Site.released : Site → List Nat
  | .suffix => [2]
  | _ => []

def run {mir : String} (p : Image mir) (s : Site) (e : FrontendError) : Option Trace :=
  p.program.run s some e

theorem run_exact {mir : String} (p : Image mir) (s : Site) (e : FrontendError) :
    let out := {e with hint := some s.hint}
    run p s e = some ⟨out,⟨out, bodyEvents e.hint, [0,2]⟩,
      s.continuation,s.returnedAt,s.released,[0]⟩ := by
  simp only [run, p.exactCode]
  cases s <;> rfl

theorem preserves_public_hint {mir : String} (p : Image mir) (s : Site) (e : FrontendError) :
    (run p s e).bind (fun trace => Parser.defaulted Parser.canonical trace.output) =
      some {e with hint := some s.hint} := by
  rw [run_exact]
  exact Parser.custom_hint_preserved {e with hint := some s.hint} s.hint rfl

end RegexRel.SourceMatch.Trust.SyntaxHints
