module

public import RegexRel.SourceMatch.Trust.LeafBridge13

/-! Construct parser AST leaves from actual returned intervals and
literal values. A checked normalized-set constructor validates the
returned rows; it does not call the logical parser to manufacture
the AST. On a valid reached return these checks cannot refuse. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.MirLeafDecode14

open RustParserRecursive (Parsed nextChar)
open RustAstAdapter (Span)
open RustParserStream (sourceSpan)
open RustParserLeaves (Failure)
open RegexSourceLanguage (Policy)
open ParserSites (Result)
open MatchRelB2MirShorthandRefine (NativeLeaf)

theorem checked_set (next : Nat) (rows : List Interval) (span : Span)
    (shape : RustIntervals.Normalized rows) :
    ClassFrames.checkedTreeWithSpan next rows (fun _ => span) =
      some ⟨.charSet ⟨rows,shape.wellFormed,shape.separated⟩ span,next⟩ := by
  simp [ClassFrames.checkedTreeWithSpan,
    List.all_eq_true.mpr (fun row present => decide_eq_true (shape.1 row present)),
    show rows.Pairwise (fun a b : Interval => a.hi < b.lo) from shape.separated]

def classLeaf (input : String) (start : Nat) (out : Result (List Interval × Nat)) :
    Option (Result Parsed) :=
  match out with
  | .error err => some (.error err)
  | .ok (rows,stop) =>
    (ClassFrames.checkedTreeWithSpan stop rows (fun _ => sourceSpan input start stop)).map Except.ok

theorem class_decode_exact (p : Policy) (input : String) (start : Nat)
    (out : Result (List Interval × Nat)) (same : out = ParserSites.bracketAt p input start) :
    classLeaf input start out = some (MatchRelB2MirClassRefine.decodeClass p input start out same) := by
  cases out with
  | error err => rfl
  | ok pair =>
    obtain ⟨rows,stop⟩ := pair
    have shape := ParserSites.normalized p input start stop rows same.symm
    simp [classLeaf,MatchRelB2MirClassRefine.decodeClass,checked_set _ _ _ shape]

theorem class_exact (p : Policy) (input : String) (start : Nat) :
    classLeaf input start (ParserSites.bracketAt p input start) =
      some (ParserSites.leafAt p input start '[') := by
  rw [class_decode_exact p input start _ rfl,MatchRelB2MirClassRefine.decode_class_exact]
  rfl

def escapeRaw (out : Except Failure NativeLeaf) : Option (Except Failure Parsed) :=
  match out with
  | .error f => some (.error f)
  | .ok ⟨.inl ch,span,next⟩ => some (.ok ⟨.literal (RustDebugChar.ofChar ch) span,next⟩)
  | .ok ⟨.inr rows,span,next⟩ =>
    (ClassFrames.checkedTreeWithSpan next rows (fun _ => span)).map Except.ok

def escapeLeaf (ch : Char) (out : Except Failure NativeLeaf) : Option (Result Parsed) :=
  (escapeRaw out).map (ParserSites.annotate (fun e => ParserSites.lexical e.reason e.span ch))

theorem escape_raw_exact (out : Except Failure NativeLeaf)
    (shape : ∀ x rows, out = .ok x → x.value = .inr rows → RustIntervals.Normalized rows) :
    escapeRaw out = some (MatchRelB2MirEndpoint.makeParsed out shape) := by
  cases out with
  | error err => rfl
  | ok leaf =>
    obtain ⟨value,span,next⟩ := leaf
    cases value with
    | inl ch => rfl
    | inr rows =>
      have normal := shape ⟨.inr rows,span,next⟩ rows rfl rfl
      simp [escapeRaw,MatchRelB2MirEndpoint.makeParsed,checked_set _ _ _ normal]

theorem escape_exact (p : Policy) (input : String) (start : Nat) (out : Except Failure NativeLeaf)
    (same : out = (RustParserLeaves.parseEscape p false input (start+1)).map (NativeLeaf.encode p))
    (ch : Char) (character : ch = (nextChar input (start+1)).getD '\\') :
    escapeLeaf ch out = some (ParserSites.leafAt p input start '\\') := by
  unfold escapeLeaf
  rw [escape_raw_exact out (fun x rows ran projection =>
    MatchRelB2MirEndpoint.native_shape p input (start+1) x (same.symm.trans ran) rows projection)]
  rw [character]
  change some (LeafBridge13.decodeEscape p input start out same) = _
  rw [LeafBridge13.decode_escape_exact]
  rfl

end RegexRel.SourceMatch.Trust.MirLeafDecode14
