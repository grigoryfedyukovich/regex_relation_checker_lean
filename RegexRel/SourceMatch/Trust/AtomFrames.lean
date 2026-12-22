module

public import RegexRel.SourceMatch.Trust.ParserFrames

/-! The plain scalar case goes from atom bb9 to bb69. The literal service
writes the result register directly, so this is a distinct predecessor of
bb71 in addition to the four wrapping instructions in ParserReleases. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.AtomFrames

open RustParserRecursive (Parsed nextChar)
open RustParserStream (Entry sourceSpan)
open RegexSourceLanguage (Policy)
open MatchRelB2MirEndpoint (Address)
open MatchRelA4Unsupported (FrontendError)
open ParserReleases (Program Frame Returned)

variable {mir : String}

def literal (input : String) (i : Nat) (c : Char) : Parsed :=
  ⟨.literal (RustDebugChar.ofChar c) (sourceSpan input i (i+1)), i+1⟩

/-- bb69 returns its callee's Result in register 0. Use the actual decoded
return block, including its no-live-values and no-pending-flags checks. -/
def direct (program : Program) (pc : Nat) (result : Except FrontendError Parsed) :
    Option Returned := do
  let (_,table) ← program.find? fun (r,_) => r == .atom
  let f ← Frame.enter .atom [] []
  let f ← f.publish result
  let .returned out ← ParserReleases.runBlocks .atom table ParserReleases.identityResidual
    1 pc f | none
  return out

theorem direct_return (result : Except FrontendError Parsed) :
    direct ParserReleases.canonical 71 result = some ⟨result,[]⟩ := rfl

/-- A missed selector is outside the fragment, not a syntax failure. -/
def run (program : Program) (cursor : CursorRoute.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) : Option Returned := do
  let atom := cursor.lexical.parser.base.atom
  let routes := cursor.lexical.parser.routes
  let ⟨some e,next,_⟩ ← CursorRoute.bump cursor.program {s.state with pos := i} | none
  guard (Parser.branchTarget atom.initial "0" == some 5)
  let place ← CursorRoute.atomExtent cursor.program e
  guard (atom.select.target e.character == 9 && routes.atomSpan == 69)
  let result ← LexicalRoute.eval cursor.lexical.program MatchCLI.showChar p e.character place
  direct program routes.atomReturn (result.map fun expr => ⟨expr,next⟩)

theorem ordinary_target (cursor : CursorRoute.Image mir) (c : Char)
    (plain : RegexSourceLanguage.ordinary c = true) :
    cursor.lexical.parser.base.atom.select.target c = 9 := by
  have excluded := MatchRelB2MirFullParser.ordinary_nonmember c plain
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at excluded
  rcases excluded with ⟨a,b,d,e,f,g,h,k,l,m,n,_⟩
  rw [(Atom.decode_iff.mp cursor.lexical.parser.base.atomic).2.2.2.2]
  simp [Atom.Table.target, Atom.canonical, Atom.lookup,a,b,d,e,f,g,h,k,l,m,n]

private theorem selected (cursor : CursorRoute.Image mir) :
    Parser.branchTarget cursor.lexical.parser.base.atom.initial "0" = some 5 := by
  rw [(Atom.decode_iff.mp cursor.lexical.parser.base.atomic).2.2.2.2]
  rfl

private theorem looked (s : ClassRoute.Ready) (i : Nat) (c : Char)
    (read : nextChar s.state.input i = some c) :
    ∃ e, RustParserStream.peek s.state.input i = some e ∧ e.character = c :=
  Option.map_eq_some_iff.mp read

theorem run_literal (cursor : CursorRoute.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : RegexSourceLanguage.ordinary c = true) (accepts : RegexSourceLanguage.acceptsChar p c = true) :
    run ParserReleases.canonical cursor p s i = some ⟨.ok (literal s.state.input i c),[]⟩ := by
  obtain ⟨e,seen,rfl⟩ := looked s i c read
  have target := ordinary_target cursor e.character plain
  have span := CursorRoute.atom_extent_exact cursor s.state.input i e s.width seen
  simp only [run,CursorRoute.bump_exact cursor s.state s.entries s.width i,seen,
    Bind.bind,Option.bind_some,selected cursor,beq_self_eq_true,guard,↓reduceIte,
    span,target,cursor.lexical.parser.expected,LexicalRoute.exact_literal cursor.lexical,
    MatchRelB2MirLiteralRefine.captured_policy_literal,accepts]
  rfl

/-- Recover the existing leaf result for any group continuation. Its body
is never consulted after the scalar selector chooses bb9. -/
theorem unconditional_leaf (im : CharsetMatch.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : RegexSourceLanguage.ordinary c = true) (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (a : Address) (alt : Nat → ParserSites.Result Parsed) :
    CharsetMatch.atom im a p s alt i = .ok (literal s.state.input i c) := by
  let cursor := im.norm.classes.sh.esc.cls.cursor
  obtain ⟨e,seen,rfl⟩ := looked s i c read
  rw [CharsetMatch.atom_exact,ClassMatch.atom_exact,ClassCompilation.atom_exact,
    ShorthandRoute.atom_exact,EscapeRoute.atom_exact,ClassRoute.atom_exact]
  have target := ordinary_target cursor e.character plain
  have span := CursorRoute.atom_extent_exact cursor s.state.input i e s.width seen
  have sites : cursor.lexical.parser.routes.atomSpan = 69 ∧
      cursor.lexical.parser.routes.atomReturn = 71 := by
    rw [cursor.lexical.parser.expected]
    exact ⟨rfl,rfl⟩
  change CursorRoute.atom cursor a p s.state alt i = _
  simp only [CursorRoute.atom, CursorRoute.bump_exact cursor s.state s.entries s.width i,
    seen,selected cursor,↓reduceIte,CursorRoute.dispatch,target,CursorRoute.ordinary,
    span,sites,LexicalRoute.exact_literal cursor.lexical,
    MatchRelB2MirLiteralRefine.captured_policy_literal,accepts]
  rfl

theorem project_literal (im : RepeatParser.Image mir) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (c : Char) (read : nextChar s.state.input i = some c)
    (plain : RegexSourceLanguage.ordinary c = true) (accepts : RegexSourceLanguage.acceptsChar p c = true)
    (a : Address) (fuel : Nat) :
    (RepeatParser.layer im a p s (fuel+1)).leaf i = .ok (literal s.state.input i c) :=
  unconditional_leaf im.charset p s i c read plain accepts a (RepeatParser.layer im a p s fuel).alt

/-- EOF after the lower bound has a distinct reported span. Constructor
arguments are established from the delimiter position before the public
default-hint callback is run. -/
theorem diagnostic (im : FaultReturn.Image mir) (input : String) (start stop : Nat)
    (endPos : input.toList.length = stop) :
    let fault := ParserSites.delim input start stop false
    let loc := MatchCLI.place (sourceSpan input start stop)
    fault.report = .invalid ⟨loc,"unterminated repetition",.general⟩ ∧
    FaultReturn.hintSite fault.report = none ∧
    FaultReturn.beforeDefault im fault =
      some ⟨.syntax,"unterminated repetition",loc,none⟩ ∧
    FaultReturn.run im fault =
      some ⟨.syntax,"unterminated repetition",loc,some MatchCLI.fallback⟩ := by
  have report := ParserSites.delim_end input start stop false endPos.le
  have last : RustParserStream.currentOffset input stop = input.utf8ByteSize := by
    rw [RustParserStream.currentOffset,(RustParserStream.end_of_input input stop).mpr endPos.le]
    rfl
  dsimp only
  rw [FaultReturn.before_default_exact,FaultReturn.public_exact]
  simp only [MatchRelB2MirWire.nativeError,MatchRelB2MirParse.Error.ofFault,
    MatchRelB2MirParse.initialHint,report,sourceSpan,last]
  exact ⟨rfl,rfl,rfl,rfl⟩

end RegexRel.SourceMatch.Trust.AtomFrames
