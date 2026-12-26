module

public import RegexRel.SourceMatch.Trust.AtomDispatch13
public import RegexRel.SourceMatch.Trust.ClassSetBridge13
public import RegexRel.SourceMatch.Trust.DotCaller13
public import RegexRel.SourceMatch.Trust.ClassFrames

/-! Transfer returned dot, escape and class values into the diagnostic AST
used by the recursive parser. The constructors consume the actual
local interpreter result; shape proofs come from the existing
charset invariants. No new external value-equality hypothesis. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafBridge13

open RustParserRecursive (Parsed nextChar)
open ParserSites (Result)
open RustParserStream (Entry sourceSpan)
open MatchRelB2MirEndpoint (Address makeParsed)
open RegexSourceLanguage (Policy)
open RustParserLeaves (Failure)

structure Image (mir : String) where
  cursor : CursorRoute.Image mir
  charset : CharsetMatch.Image mir
  code : CharsetAdmission12.Program
  dot : CharsetAny13.Image (Artifact.rows mir)
  dotCaller : DotCaller13.Image (Artifact.rows mir)
  escapeCursor : EscapeCursor13.Image (Artifact.rows mir)
  escapeValue : EscapeValue13.Image (Artifact.rows mir)
  classes : ClassAdmission12.Image (Artifact.rows mir)

def dot (im : Image mir) (a : Address) (p : Policy) (s : CursorRoute.State) (i : Nat) :
    Option (Result Parsed) := do
  let receipt ← DotCaller13.run im.dotCaller.code.val im.dot im.charset im.cursor a im.code p s i
  let value ← ClassFrames.checkedTreeWithSpan receipt.next receipt.rows (fun _ => receipt.span)
  return .ok value

theorem dot_exact (im : Image mir) (a : Address) (p : Policy) (s : CursorRoute.State)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64) (i : Nat) (e : Entry)
    (seen : RustParserStream.peek s.input i = some e) (isDot : e.character = '.') :
    dot im a p s i = some (ParserSites.leafAt p s.input i '.') := by
  unfold dot
  rw [im.dotCaller.exact im.dot im.charset im.cursor a im.code p s i e entries width seen isDot]
  have shape := (RustCharsetAlphabet.dot_contract p.alphabet p.dotMatchesNewline).2.1
  simp only [Bind.bind,Option.bind_some,ClassFrames.checkedTreeWithSpan,
    dite_eq_left (List.all_eq_true.mpr (fun row present => decide_eq_true (shape.1 row present))),
    dite_eq_left (show (RustCharsetAlphabet.dotIntervals p.alphabet p.dotMatchesNewline).Pairwise
      (fun a b : Interval => a.hi < b.lo) from shape.separated)]
  rfl

theorem class_ranges_exact (im : Image mir) (a : Address) (p : Policy)
    (s : ClassRoute.Ready) (i : Nat) :
    ClassSetBridge13.ranges im.classes im.escapeCursor im.charset im.code a p s i =
      ParserSites.bracketAt p s.state.input i := by
  rw [ClassSetBridge13.ranges_exact,CharsetMatch.ranges_exact,ClassMatch.ranges_exact,
    ClassCompilation.ranges_exact,ShorthandRoute.ranges_exact,EscapeRoute.ranges_exact,
    ClassRoute.ranges_exact,ClassEscape.ranges_exact,MatchRelB2MirEndpoint.class_result_exact]

def classValue (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    Result Parsed :=
  MatchRelB2MirClassRefine.decodeClass p s.state.input i
    (ClassSetBridge13.ranges im.classes im.escapeCursor im.charset im.code a p s i)
    (class_ranges_exact im a p s i)

theorem class_exact (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (i : Nat) :
    classValue im a p s i = ParserSites.leafAt p s.state.input i '[' :=
  MatchRelB2MirClassRefine.decode_class_exact p s.state.input i _ _

def decodeEscape (p : Policy) (input : String) (i : Nat)
    (value : Except Failure MatchRelB2MirShorthandRefine.NativeLeaf)
    (same : value = (RustParserLeaves.parseEscape p false input (i+1)).map
        (MatchRelB2MirShorthandRefine.NativeLeaf.encode p)) : Result Parsed :=
  ParserSites.annotate (fun error => ParserSites.lexical error.reason error.span ((nextChar input (i+1)).getD '\\'))
    (makeParsed value (fun x ranges valid shape =>
      MatchRelB2MirEndpoint.native_shape p input (i+1) x (same.symm.trans valid) ranges shape))

theorem decode_escape_exact (p : Policy) (input : String) (i : Nat)
    (value : Except Failure MatchRelB2MirShorthandRefine.NativeLeaf)
    (same : value = (RustParserLeaves.parseEscape p false input (i+1)).map
        (MatchRelB2MirShorthandRefine.NativeLeaf.encode p)) :
    decodeEscape p input i value same = ParserSites.escapeAt p input i := by
  unfold decodeEscape ParserSites.escapeAt
  congr 1
  unfold RustParserRecursive.escapeNode
  split
  all_goals
    rename_i read
    have actual := same.trans (congrArg (Except.map (MatchRelB2MirShorthandRefine.NativeLeaf.encode p)) read)
    unfold makeParsed
    split <;> simp_all [MatchRelB2MirShorthandRefine.NativeLeaf.encode, Except.map]

def escape (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (e : Entry)
    (seen : RustParserStream.peek s.state.input i = some e) : Result Parsed :=
  match returned : EscapeValue13.run im.escapeValue im.escapeCursor im.cursor im.charset im.code a p false s.state i with
  | some (.ok value) => decodeEscape p s.state.input i value
      (Except.ok.inj (Option.some.inj (returned.symm.trans
        (im.escapeValue.exact im.escapeCursor im.cursor im.charset im.code a p false
          s.state i e s.entries s.width seen))))
  | _ => .error (ParserSites.abortAt s.state.input i)

theorem escape_exact (im : Image mir) (a : Address) (p : Policy) (s : ClassRoute.Ready) (i : Nat) (e : Entry)
    (seen : RustParserStream.peek s.state.input i = some e) :
    escape im a p s i e seen = ParserSites.leafAt p s.state.input i '\\' := by
  unfold escape
  split
  · apply decode_escape_exact
  · rename_i failed
    have correct := im.escapeValue.exact im.escapeCursor im.cursor im.charset im.code a p false
      s.state i e s.entries s.width seen
    exact False.elim (failed _ correct)

def escapeChecked (im : Image mir) (a : Address) (p : Policy) (s : CursorRoute.State) (i : Nat) (e : Entry) :
    Option (Result Parsed) :=
  if ready : s.entries = RustParserStream.charIndices s.input ∧ s.input.utf8ByteSize < 2^64 then
    if seen : RustParserStream.peek s.input i = some e then
      some (escape im a p ⟨s,ready.1,ready.2⟩ i e seen)
    else none
  else none

theorem escape_checked_exact (im : Image mir) (a : Address) (p : Policy)
    (s : CursorRoute.State) (i : Nat) (e : Entry)
    (entries : s.entries = RustParserStream.charIndices s.input)
    (width : s.input.utf8ByteSize < 2^64)
    (seen : RustParserStream.peek s.input i = some e) :
    escapeChecked im a p s i e = some (ParserSites.leafAt p s.input i '\\') := by
  rw [escapeChecked,dite_eq_left (And.intro entries width),dite_eq_left seen]
  exact congrArg some (escape_exact im a p ⟨s,entries,width⟩ i e seen)

def ordinaryRaw (im : Image mir) (p : Policy) (r : AtomDispatch13.Reached) : Except Failure Parsed :=
  match r.dest with
  | 13 => .ok ⟨.anchorStart r.span,r.next⟩
  | 12 => .ok ⟨.anchorEnd r.span,r.next⟩
  | 11 => .error ⟨.missingAtom,r.span⟩
  | 10 => .error ⟨.unmatchedGroup,r.span⟩
  | 9 => if Atom.Escape.literalAllowed im.escapeValue.code.val.flow p r.item.character then
      .ok ⟨.literal (RustDebugChar.ofChar r.item.character) r.span,r.next⟩
    else .error ⟨.nonAlphabetLiteral,r.span⟩
  | _ => .error ⟨.missingAtom,r.span⟩

def ordinary (im : Image mir) (p : Policy) (r : AtomDispatch13.Reached) : Result Parsed :=
  ParserSites.annotate (fun e =>
    match e.reason with
    | .missingAtom => .invalid ⟨MatchCLI.place e.span,"quantifier " ++ MatchCLI.showChar r.item.character ++ " has no preceding atom",.general⟩
    | .unmatchedGroup => .invalid ⟨MatchCLI.place e.span,"unmatched ')'",.general⟩
    | _ => ParserSites.lexical e.reason e.span r.item.character) (ordinaryRaw im p r)

theorem ordinary_raw_exact (im : Image mir) (p : Policy) (input : String) (i : Nat) (e : Entry)
    (notGroup : e.character ≠ '(') (notDot : e.character ≠ '.')
    (notClass : e.character ≠ '[') (notEscape : e.character ≠ '\\') :
    ordinaryRaw im p ⟨AtomDispatch13.destination e.character,e,sourceSpan input i (i+1),i+1⟩ =
      RustParserRecursive.leafNode p input i e.character := by
  unfold ordinaryRaw
  rw [im.escapeValue.code.property]
  simp only [show EscapeValue13.canonical.flow = Atom.Escape.canonical from rfl,Atom.Escape.literal_exact]
  unfold AtomDispatch13.destination RustParserRecursive.leafNode
  simp only [ite_eq_right notGroup,ite_eq_right notDot,ite_eq_right notClass,ite_eq_right notEscape]
  split_ifs <;> simp_all

theorem ordinary_exact (im : Image mir) (p : Policy) (input : String) (i : Nat) (e : Entry)
    (notGroup : e.character ≠ '(') (notDot : e.character ≠ '.')
    (notClass : e.character ≠ '[') (notEscape : e.character ≠ '\\') :
    ordinary im p ⟨AtomDispatch13.destination e.character,e,sourceSpan input i (i+1),i+1⟩ =
      ParserSites.leafAt p input i e.character := by
  rw [ordinary,ordinary_raw_exact im p input i e notGroup notDot notClass notEscape,
    ParserSites.leafAt,ite_eq_right notClass,ite_eq_right notEscape]
  rfl

end RegexRel.SourceMatch.Trust.LeafBridge13
