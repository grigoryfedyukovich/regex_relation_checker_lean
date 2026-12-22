module

public import RegexRel.SourceMatch.Trust.CharsetMatch
public import RegexRel.SourceMatch.Trust.NumberClosure

/-! Execute the checked number callbacks at every depth of the parser
whose class and cursor services already come from the same image. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RepeatParser

open MatchRelB2MirEndpoint (Address defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open MatchRelA4Unsupported (FrontendError)
open ParserSites (Result Layer abortAt)
open RustParserRecursive (Parsed Sequence)
open RegexSourceLanguage (Policy)

structure Image (mir : String) where
  charset : CharsetMatch.Image mir
  number : NumberClosure.Image mir

def certify (mir : String) : Option (Image mir) := do
  return ⟨← CharsetMatch.decode mir,← NumberClosure.certify mir⟩

def sequence (number : NumberClosure.Image mir) (cursor : CursorRoute.Image mir)
    (p : Policy) (s : ClassRoute.Ready) (leaf : Nat → Result Parsed)
    (rest : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  let base := cursor.lexical.parser.base
  match Concatenation.decision base.concat (CursorRoute.nextChar cursor.program s.state i) with
  | some 16 => .ok ⟨[],i⟩
  | some 9 => Concatenation.resumeStep base.concat s.state.input i rest
      ((NumberClosure.afterAtom number p s.state.input i (leaf i)).getD (.error (abortAt s.state.input i)))
  | _ => .error (abortAt s.state.input i)

theorem sequence_exact (number : NumberClosure.Image mir) (cursor : CursorRoute.Image mir)
    (p : Policy) (s : ClassRoute.Ready) (leaf : Nat → Result Parsed)
    (rest : Nat → Result Sequence) :
    sequence number cursor p s leaf rest = CursorRoute.sequenceStep cursor p s.state leaf rest := by
  have same := Option.some.inj (number.grammarChecked.symm.trans cursor.lexical.parser.base.repeated)
  funext i
  simp only [sequence, CursorRoute.sequenceStep, NumberClosure.after_atom_exact _ _ _ _ _ s.width,
    Option.getD_some, same]
  rfl

def layer (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => CharsetMatch.layer im.charset a p s 0
  | n+1 =>
    let prev := layer im a p s n
    let cursor := im.charset.norm.classes.sh.esc.cls.cursor
    ⟨CharsetMatch.atom im.charset a p s prev.alt,
      sequence im.number cursor p s prev.leaf prev.cat,
      CursorRoute.branches cursor s.state prev.cat prev.branches,
      CursorRoute.alternate cursor s.state prev.cat prev.branches⟩

theorem layer_exact (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready)
    (fuel : Nat) : layer im a p s fuel = CharsetMatch.layer im.charset a p s fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [layer,CharsetMatch.layer,ih]
    dsimp only
    rw [sequence_exact]

def recurse (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) :
    Except FrontendError (Parsed × Nat) :=
  match (layer im a p s (6 * (s.state.input.toList.length + 1))).alt s.state.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x,x.next)

theorem recurse_exact (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) :
    recurse im a p s = CharsetMatch.recurse im.charset a p s := by
  simp only [recurse,CharsetMatch.recurse,layer_exact]
  rfl

def inner (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) :
    Option (Except FrontendError Parsed) := do
  let cursor := im.charset.norm.classes.sh.esc.cls.cursor
  let parser := cursor.lexical.parser.base
  match recurse im a p s with
  | .error e =>
    if Parser.branchTarget parser.parser.grammar "1" = some 6 then some (.error e) else none
  | .ok (result,pos) =>
    if Parser.branchTarget parser.parser.grammar "0" = some 5 then
      let trailing ← CursorRoute.peek cursor.program {s.state with pos}
      match Parser.branchTarget parser.parser.trailing (if trailing.isSome then "1" else "0") with
      | some 8 => do
        let entry ← trailing
        return .error (← Parser.trailingError entry)
      | some 17 => Parser.finishAnchors parser.parser (RecursiveParser.Anchors.run parser.boundary) result
      | _ => none
    else none

theorem inner_exact (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) :
    inner im a p s = CharsetMatch.inner im.charset a p s := by
  simp only [inner,CharsetMatch.inner,recurse_exact]
  rfl

def parse (im : Image mir) (cfg : NativeConfig) (input : String) :
    Option (Except FrontendError Parsed) := do
  if width : input.utf8ByteSize < 2^64 then
    let cls := im.charset.norm.classes.sh.esc.cls
    match ← inner im defaultAddress cfg.policy (ClassRoute.boot cls input width) with
    | .ok t => return .ok t
    | .error e => return .error (← Parser.defaulted cls.cursor.lexical.parser.base.parser e)
  else none

theorem parse_image (im : Image mir) (cfg : NativeConfig) (input : String) :
    parse im cfg input = CharsetMatch.parse im.charset cfg input := by
  unfold parse CharsetMatch.parse
  by_cases width : input.utf8ByteSize < 2^64
  · rw [dite_eq_left width,dite_eq_left width]
    dsimp only
    rw [inner_exact]
    rfl
  · rw [dite_eq_right width,dite_eq_right width]

theorem parse_exact (im : Image mir) (cfg : NativeConfig) (input : String)
    (width : input.utf8ByteSize < 2^64) :
    parse im cfg input = some (SourceMatch.Parse.run cfg input) :=
  (parse_image im cfg input).trans (CharsetMatch.parse_exact im.charset cfg input width)

end RegexRel.SourceMatch.Trust.RepeatParser
