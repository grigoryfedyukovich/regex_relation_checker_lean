module

public import RegexRel.SourceMatch.Trust.ParserBranch12
public import RegexRel.MatchRelG3DispatchDecode
public import RegexRel.MatchRelA4Unsupported
public import RegexRel.MatchRelA4ValidateDecode

/-! The four derived PartialEq implementations execute two discriminant reads
and a decoded comparison (ParserBranch12). Bind the model-side variant names
to the independently emitted Debug discriminant switches. We read the actual
named arms and write_str continuation, check their complete body images, and
then use the selected tags as operands to that comparison.

This is a local normal-return refinement: it does not prove that the compiler's
Debug name belongs to a particular native enum value or its ABI layout, nor
that a caller passes the expected enum operands. Those remain part of E9.
The artifact is unchanged: the four Debug bodies are in the existing capture,
and only the equality bodies need the existing GuardMir pin table. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.EnumBridge12

open PublicPin (Body Block Bound)
open ParserBranch12 (between)
open MatchRelA4Unsupported (ErrorKind)
open MatchReportValidation (Verdict)

abbrev TagMap := List (String × Nat)

structure DebugSite where
  first : Nat
  entry : Nat
  last : Nat
  signature : String
  arms : Nat
  expected : TagMap

def orientationSite : DebugSite :=
  ⟨5552, 5559, 5590,
    "fn analysis::<impl at src/analysis.rs:31:23: 31:28>::fmt(_1: &Orientation, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",
    3, [("Forward",0),("Reversed",1),("Auto",2)]⟩

def alphabetSite : DebugSite :=
  ⟨32523, 32530, 32556,
    "fn config::<impl at src/config.rs:7:23: 7:28>::fmt(_1: &Alphabet, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",
    2, [("Ascii",0),("Unicode",1)]⟩

def errorSite : DebugSite :=
  ⟨52932, 52939, 52965,
    "fn parser::<impl at src/parser.rs:7:23: 7:28>::fmt(_1: &FrontendErrorKind, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",
    2, [("Syntax",0),("Unsupported",1)]⟩

def verdictSite : DebugSite :=
  ⟨64037, 64044, 64080,
    "fn report::<impl at src/report.rs:13:23: 13:28>::fmt(_1: &Verdict, _2: &mut Formatter<'_>) -> Result<(), std::fmt::Error> {",
    4, [("Yes",0),("No",1),("Unknown",2),("Unsupported",3)]⟩

def DebugSite.shape (s : DebugSite) : List Nat :=
  [1,0] ++ List.replicate s.arms 1 ++ [0,0]

/-- Read the stable block shape directly from the formatted MIR rows.
Body.check below verifies headers, boundaries and all extracted statements,
so this reader need not assume that a skipped header is well-formed. -/
def DebugSite.readBody (s : DebugSite) (rows : List String) : Option Body := do
  let arr := rows.toArray
  let mut atRow := s.entry - 1
  let mut blocks : List Block := []
  for count in s.shape do
    let mut ops : List String := []
    atRow := atRow + 1
    for _ in List.range count do
      let row ← arr[atRow]?
      guard (row.startsWith "        ")
      ops := ops ++ [(row.drop 8).toString]
      atRow := atRow + 1
    let terminator ← arr[atRow]?
    guard (terminator.startsWith "        ")
    blocks := blocks ++ [⟨ops, (terminator.drop 8).toString⟩]
    atRow := atRow + 3
  return ⟨s.first, s.entry, s.last, s.signature, 1, blocks⟩

/-- Recover the tag of every written enum name from the switch arm and its
literal. The fallback and the common write_str/return path are checked. -/
def DebugSite.readTags (s : DebugSite) (body : Body) : Option TagMap := do
  guard (body.blocks.length == s.arms + 4)
  let head ← body.blocks[0]?
  guard (head.statements == ["_4 = discriminant((*_1));"])
  let unknown ← body.blocks[1]?
  guard (unknown.statements.isEmpty && unknown.terminator == "unreachable;")
  let finish := s.arms + 2
  let writer ← body.blocks[finish]?
  guard (writer.statements.isEmpty &&
    writer.terminator == "_0 = Formatter::<'_>::write_str(copy _2, move _3) -> [return: bb" ++ toString (finish + 1) ++ ", unwind unreachable];")
  let ret ← body.blocks[finish + 1]?
  guard (ret.statements.isEmpty && ret.terminator == "return;")
  let table ← between head.terminator "switchInt(move _4) -> [" ", otherwise: bb1];"
  let pairs := table.splitOn ", "
  guard (pairs.length == s.arms)
  pairs.mapM fun pair => do
    let [tag, target] := pair.splitOn ": bb" | none
    let tag ← tag.toNat?
    let pc ← target.toNat?
    guard (pc ≥ 2 && pc < finish)
    let block ← body.blocks[pc]?
    let [literal] := block.statements | none
    guard (block.terminator == "goto -> bb" ++ toString finish ++ ";")
    let name ← between literal "_3 = const \"" "\";"
    return (name,tag)

structure Evidence (rows : List String) (site : DebugSite) where
  body : Body
  read : site.readBody rows = some body
  bound : Bound body rows
  tags : TagMap
  decoded : site.readTags body = some tags
  canonical : tags = site.expected

def DebugSite.load (site : DebugSite) (rows : List String) : Option (Evidence rows site) := do
  match h : site.readBody rows with
  | none => none
  | some body =>
    if b : body.check rows = true then
      match d : site.readTags body with
      | none => none
      | some tags =>
        if c : tags = site.expected then
          some ⟨body, h, Body.check_iff.mp b, tags, d, c⟩
        else none
    else none

structure Image {rows : List String} (parser : ParserBranch12.Image rows) where
  orientation : Evidence rows orientationSite
  alphabet : Evidence rows alphabetSite
  errorKind : Evidence rows errorSite
  verdict : Evidence rows verdictSite

def load {rows : List String} (parser : ParserBranch12.Image rows) : Option (Image parser) := do
  return ⟨← orientationSite.load rows, ← alphabetSite.load rows,
    ← errorSite.load rows, ← verdictSite.load rows⟩

def orientationName : RegexConfig.Orientation → String
  | .forward => "Forward"
  | .reversed => "Reversed"
  | .auto => "Auto"

def alphabetName : Alphabet → String
  | .ascii => "Ascii"
  | .unicode => "Unicode"

def errorName : ErrorKind → String
  | .syntax => "Syntax"
  | .unsupported => "Unsupported"

def verdictName : Verdict → String
  | .yes => "Yes"
  | .no => "No"
  | .unknown => "Unknown"
  | .unsupported => "Unsupported"

/-- Look up the selected model name in the independently decoded mapping
and feed the actual ordinal to the equality body decoder. -/
def compare {rows : List String} (parser : ParserBranch12.Image rows) (k : Nat)
    (tags : TagMap) (a b : String) : Option Bool := do
  let x ← tags.lookup a
  let y ← tags.lookup b
  (parser.code.enums[k]?).map fun op => op.run x y

theorem orientation_tag_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image parser) (a : RegexConfig.Orientation) :
    im.orientation.tags.lookup (orientationName a) = some (MatchRelG3Dispatch.orientationTag a) := by
  rw [im.orientation.canonical]
  cases a <;> rfl

theorem verdict_tag_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image parser) (a : Verdict) :
    im.verdict.tags.lookup (verdictName a) = some (MatchRelA4ValidateDecode.verdictTag a) := by
  rw [im.verdict.canonical]
  cases a <;> rfl

theorem orientation_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image parser) (a b : RegexConfig.Orientation) :
    compare parser 0 im.orientation.tags (orientationName a) (orientationName b) =
      some (decide (a = b)) := by
  unfold compare
  rw [im.orientation.canonical]
  rw [parser.canonical]
  cases a <;> cases b <;> rfl

theorem alphabet_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image parser) (a b : Alphabet) :
    compare parser 1 im.alphabet.tags (alphabetName a) (alphabetName b) =
      some (decide (a = b)) := by
  unfold compare
  rw [im.alphabet.canonical]
  rw [parser.canonical]
  cases a <;> cases b <;> rfl

theorem error_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image parser) (a b : ErrorKind) :
    compare parser 2 im.errorKind.tags (errorName a) (errorName b) =
      some (decide (a = b)) := by
  unfold compare
  rw [im.errorKind.canonical]
  rw [parser.canonical]
  cases a <;> cases b <;> rfl

theorem verdict_exact {rows : List String} {parser : ParserBranch12.Image rows}
    (im : Image parser) (a b : Verdict) :
    compare parser 3 im.verdict.tags (verdictName a) (verdictName b) =
      some (decide (a = b)) := by
  unfold compare
  rw [im.verdict.canonical]
  rw [parser.canonical]
  cases a <;> cases b <;> rfl

end RegexRel.SourceMatch.Trust.EnumBridge12
