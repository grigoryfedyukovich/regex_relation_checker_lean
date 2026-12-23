module

public import RegexRel.SourceMatch.Trust.AtomFrames
public import RegexRel.SourceMatch.Trust.LeafEscapeFrames
public import RegexRel.SourceMatch.Trust.LeafDotCall
public import RegexRel.SourceMatch.Trust.ClassCleanup

/-! Local atom returns from an already executed bump. The captured selector
routes ordinary literals, escapes and dot to their callees. Anchors and
local diagnostics install the indexed result consumed by the return block.
The group and class cases are handled by separate recursive calls. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafFrames

open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirEndpoint (Address)
open ParserFrames (Image raw)
open ParserReleases (Program Returned close identityResidual)
open ParserSites (Fault Result)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)
open RustParserStream (Entry sourceSpan)

variable {mir : String}

def cursor (im : Image mir) : CursorRoute.Image mir :=
  im.base.charset.norm.classes.sh.esc.cls.cursor

def selector (im : Image mir) : Atom.Program :=
  (cursor im).lexical.parser.base.atom

theorem selector_exact (im : Image mir) : selector im = Atom.canonical :=
  (Atom.decode_iff.mp (cursor im).lexical.parser.base.atomic).2.2.2.2

theorem start_edge (im : Image mir) :
    Parser.branchTarget (selector im).initial "0" = some 5 := by
  rw [selector_exact im]
  rfl

theorem missing_edge (im : Image mir) :
    Parser.branchTarget (selector im).initial "1" = some 6 := by
  rw [selector_exact im]
  rfl

def record (i pc : Nat) (returned : Option Returned) : NestedFrames.Attempt :=
  returned.map fun r => (r.output, ⟨[⟨.atom, i, pc, r.drops⟩], []⟩)

def missing (program : Program) (im : Image mir) (s : ClassRoute.Ready) (i : Nat) :
    NestedFrames.Attempt := do
  let pc ← Parser.branchTarget (selector im).initial "1"
  let error ← FaultReturn.beforeDefault im.faults (Atom.missing s.state.input i)
  record i pc (close program identityResidual .atom pc [(4, .broken error)])

def localError (program : Program) (im : Image mir) (i pc reg : Nat) (fault : Fault) :
    NestedFrames.Attempt := do
  let error ← FaultReturn.beforeDefault im.faults fault
  record i pc (close program identityResidual .atom pc [(reg, .error error)])

def localTree (program : Program) (i pc reg : Nat) (tree : Parsed) : NestedFrames.Attempt :=
  record i pc (close program identityResidual .atom pc [(reg, .tree tree)])

def strayClose (span : Span) : Fault :=
  ⟨⟨.unmatchedGroup, span⟩, .invalid ⟨MatchCLI.place span, "unmatched ')'", .general⟩⟩

def strayQuantifier (span : Span) (c : Char) : Fault :=
  ⟨⟨.missingAtom, span⟩, .invalid ⟨MatchCLI.place span,
    "quantifier " ++ MatchCLI.showChar c ++ " has no preceding atom", .general⟩⟩

def literal (program : Program) (im : Image mir) (p : Policy) (i next : Nat)
    (e : Entry) (span : Span) : NestedFrames.Attempt := do
  let cur := cursor im
  let routes := cur.lexical.parser.routes
  guard (routes.atomSpan == 69)
  let result ← LexicalRoute.eval cur.lexical.program MatchCLI.showChar p e.character span
  record i routes.atomSpan (AtomFrames.direct program routes.atomReturn
    (result.map fun expr => ⟨expr, next⟩))

def escape (program : Program) (im : Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) : NestedFrames.Attempt := do
  let result ← LeafEscapeFrames.read im a p s i
  record i 14 (AtomFrames.direct program (cursor im).lexical.parser.routes.atomReturn result)

def dispatch (program : Program) (im : Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) (e : Entry) (next : Nat) : NestedFrames.Attempt := do
  guard (Parser.branchTarget (selector im).initial "0" == some 5)
  let span ← CursorRoute.atomExtent (cursor im).program e
  match (selector im).select.target e.character with
  | 9 => literal program im p i next e span
  | 10 => localError program im i 68 84 (strayClose span)
  | 11 => localError program im i 66 73 (strayQuantifier span e.character)
  | 12 => localTree program i 60 70 ⟨.anchorEnd span, next⟩
  | 13 => localTree program i 58 67 ⟨.anchorStart span, next⟩
  | 14 => escape program im a p s i
  | 15 => localTree program i 56 61 (LeafDotCall.parsed im.base.charset a p span next)
  | _ => none

private theorem empty_events (i pc : Nat) (out : Except FrontendError Parsed) :
    NestedFrames.erase (record i pc (some ⟨out, []⟩)) = some (out, []) := rfl

theorem missing_exact {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (alt : Nat → RecursiveCleanup.Run Parsed)
    (i next : Nat) (blocks : List Nat)
    (bumped : CursorRoute.bump (cursor im).program {s.state with pos := i} =
      some ⟨none, next, blocks⟩) :
    NestedFrames.erase (missing program im s i) =
      some (NestedFrames.project (ClassCleanup.atom RecursiveCleanup.canonical cl a p s alt i)) := by
  rcases (ParserReleases.decode_exact checked).1 with rfl
  have moved : CursorRoute.bump cl.base.norm.classes.sh.esc.cls.cursor.program
      {s.state with pos := i} = some ⟨none, next, blocks⟩ := by
    rw [← same]
    exact bumped
  have failEdge : Parser.branchTarget cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.initial "1" =
      some 6 := by rw [← same]; exact missing_edge im
  simp only [missing, missing_edge, FaultReturn.before_default_exact, Bind.bind, Option.bind_some,
    ClassCleanup.atom, RecursiveCleanup.leafWith, moved, CharsetMatch.atom, failEdge, ↓reduceIte]
  rfl

private theorem escape_exact (im : Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    NestedFrames.erase (escape ParserReleases.canonical im a p s i) =
      some (raw (CharsetMatch.escapeNode im.base.charset a p s i), []) := by
  unfold escape
  rw [(cursor im).lexical.parser.expected, LeafEscapeFrames.read_exact]
  rfl

private theorem literal_exact (im : Image mir) (p : Policy) (s : ClassRoute.Ready)
    (i next : Nat) (e : Entry)
    (span : CursorRoute.atomExtent (cursor im).program e = some (sourceSpan s.state.input i (i+1))) :
    NestedFrames.erase (literal ParserReleases.canonical im p i next e (sourceSpan s.state.input i (i+1))) =
      some (raw (CursorRoute.ordinary (cursor im) p s.state i next e), []) := by
  simp only [literal, CursorRoute.ordinary, span, (cursor im).lexical.parser.expected,
    (cursor im).lexical.expected, LexicalRoute.eval_fields]
  by_cases outside : p.alphabet = .ascii ∧ 127 < e.character.toNat
  · rw [ite_eq_left outside]
    rfl
  · rw [ite_eq_right outside]
    rfl

private theorem target_range (im : Image mir) (c : Char) :
    9 ≤ (selector im).select.target c ∧ (selector im).select.target c ≤ 17 := by
  rw [selector_exact im]
  by_cases h₁ : c = '('
  · subst c; decide
  by_cases h₂ : c = '['
  · subst c; decide
  by_cases h₃ : c = '.'
  · subst c; decide
  by_cases h₄ : c = '\\'
  · subst c; decide
  by_cases h₅ : c = '^'
  · subst c; decide
  by_cases h₆ : c = '$'
  · subst c; decide
  by_cases h₇ : c = '*'
  · subst c; decide
  by_cases h₈ : c = '+'
  · subst c; decide
  by_cases h₉ : c = '?'
  · subst c; decide
  by_cases h₁₀ : c = '{'
  · subst c; decide
  by_cases h₁₁ : c = ')'
  · subst c; decide
  simp [Atom.canonical, Atom.Table.target, Atom.lookup, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁]


theorem dispatch_result {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (alt : Nat → Result Parsed)
    (i : Nat) (e : Entry) (read : RustParserStream.peek s.state.input i = some e)
    (notClass : (selector im).select.target e.character ≠ 16)
    (notGroup : (selector im).select.target e.character ≠ 17) :
    NestedFrames.erase (dispatch program im a p s i e (i+1)) =
      some (raw (CharsetMatch.dispatch im.base.charset a p s alt i (i+1) e), []) := by
  rcases (ParserReleases.decode_exact checked).1 with rfl
  have span := CursorRoute.atom_extent_exact (cursor im) s.state.input i e s.width read
  have literalResult := literal_exact im p s i (i+1) e span
  have escapeResult := escape_exact im a p s i
  have range := target_range im e.character
  simp only [dispatch, start_edge, guard, Pure.pure, Bind.bind, Option.bind_some, span,
    CharsetMatch.dispatch, ClassMatch.dispatch, ClassCompilation.dispatch, ClassRoute.dispatch,
    CursorRoute.dispatch, ClassEscape.dispatch]
  unfold selector cursor at *
  generalize h : im.base.charset.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.select.target
    e.character = pc at *
  rcases pc with (_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|pc) <;> try omega
  · exact literalResult
  · change NestedFrames.erase (localError ParserReleases.canonical im i 68 84
      (strayClose (sourceSpan s.state.input i (i+1)))) = _
    simp only [localError, FaultReturn.before_default_exact, Bind.bind, Option.bind_some]
    rfl
  · change NestedFrames.erase (localError ParserReleases.canonical im i 66 73
      (strayQuantifier (sourceSpan s.state.input i (i+1)) e.character)) = _
    simp only [localError, FaultReturn.before_default_exact, Bind.bind, Option.bind_some]
    rfl
  · rfl
  · rfl
  · exact escapeResult
  · rw [LeafDotCall.parsed_exact]
    rfl

theorem dispatch_exact {program : Program} (checked : ParserReleases.decode mir = some program)
    (im : Image mir) (cl : ClassCleanup.Image mir) (same : im.base.charset = cl.base)
    (a : Address) (p : Policy) (s : ClassRoute.Ready) (alt : Nat → RecursiveCleanup.Run Parsed)
    (i : Nat) (e : Entry) (next : Nat) (blocks : List Nat)
    (bumped : CursorRoute.bump (cursor im).program {s.state with pos := i} =
      some ⟨some e, next, blocks⟩)
    (notClass : (selector im).select.target e.character ≠ 16)
    (notGroup : (selector im).select.target e.character ≠ 17) :
    NestedFrames.erase (dispatch program im a p s i e next) =
      some (NestedFrames.project (ClassCleanup.atom RecursiveCleanup.canonical cl a p s alt i)) := by
  have moved : CursorRoute.bump cl.base.norm.classes.sh.esc.cls.cursor.program
      {s.state with pos := i} = some ⟨some e, next, blocks⟩ := by
    rw [← same]
    exact bumped
  have edge : Parser.branchTarget cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.initial "0" =
      some 5 := by rw [← same]; exact start_edge im
  have notClass' : cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.select.target e.character ≠ 16 := by
    rw [← same]
    exact notClass
  have notGroup' : cl.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.atom.select.target e.character ≠ 17 := by
    rw [← same]
    exact notGroup
  simp only [ClassCleanup.atom, RecursiveCleanup.leafWith, moved, edge, notClass', notGroup',
    CharsetMatch.atom, ↓reduceIte, and_false, NestedFrames.project]
  rw [← same]
  rw [CursorRoute.bump_exact _ _ s.entries s.width] at bumped
  cases read : RustParserStream.peek s.state.input i with
  | none => simp [read] at bumped
  | some entry =>
    simp only [read] at bumped
    cases bumped
    exact dispatch_result checked im a p s (fun j => (alt j).output) i e read notClass notGroup

end RegexRel.SourceMatch.Trust.LeafFrames
