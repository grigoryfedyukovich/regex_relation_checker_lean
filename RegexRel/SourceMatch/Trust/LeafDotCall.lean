module

public import RegexRel.SourceMatch.Trust.LeafDotFrames

/-! The dot arm reads the two config fields in bb15, consumes the returned
set in bb54, consumes its expression kind and span in bb55, and hands the
result register to the common atom return machinery. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.LeafDotCall

open LeafDotFrames (fields)
open MatchRelB2MirEndpoint (Address)
open PublicPin (Block pin56131)
open RegexSourceLanguage (Policy)
open RustAstAdapter (Span)
open RustParserRecursive (Parsed)

structure Code where
  setSlot : Nat
  setReturn : Nat
  kindSlot : Nat
  setMove : Nat
  spanSlot : Nat
  spanReturn : Nat
  exprSlot : Nat
  kindMove : Nat
  spanMove : Nat
  exprReturn : Nat
  exprMove : Nat
  atomReturn : Nat
  deriving DecidableEq, Repr

def canonical : Code := ⟨63,54,62,63,66,55,61,62,66,56,61,71⟩

def read (blocks : List Block) : Option Code := do
  let before ← blocks[15]?
  let kind ← blocks[54]?
  let expr ← blocks[55]?
  let done ← blocks[56]?
  let [loadAlphabet,getAlphabet,loadNewline,getNewline] := before.statements | none
  let [makeKind] := kind.statements | none
  let [] := expr.statements | none
  let [publish] := done.statements | none
  let [alphabetConfig] ← fields loadAlphabet "_§ = no_retag copy ((*_1).3: &config::Config);" | none
  let [alphabet,readAlphabet] ← fields getAlphabet "_§ = copy ((*_§).0: config::Alphabet);" | none
  let [newlineConfig] ← fields loadNewline "_§ = no_retag copy ((*_1).3: &config::Config);" | none
  let [newline,readNewline] ← fields getNewline "_§ = copy ((*_§).4: bool);" | none
  let [setSlot,moveAlphabet,moveNewline,setReturn] ← fields before.terminator
    "_§ = CharSet::any(move _§, move _§) -> [return: bb§, unwind unreachable];" | none
  guard (alphabetConfig == readAlphabet && newlineConfig == readNewline &&
    alphabet == moveAlphabet && newline == moveNewline)
  let [kindSlot,setMove] ← fields makeKind "_§ = ExprKind::CharSet(move _§);" | none
  let [spanSlot,spanReturn] ← fields kind.terminator
    "_§ = Span::new(copy _2, copy _11) -> [return: bb§, unwind unreachable];" | none
  let [exprSlot,kindMove,spanMove,exprReturn] ← fields expr.terminator
    "_§ = Expr::new(move _§, move _§) -> [return: bb§, unwind unreachable];" | none
  let [exprMove] ← fields publish "_0 = Result::<Expr, FrontendError>::Ok(move _§);" | none
  let [atomReturn] ← fields done.terminator "goto -> bb§;" | none
  return ⟨setSlot,setReturn,kindSlot,setMove,spanSlot,spanReturn,exprSlot,kindMove,spanMove,
    exprReturn,exprMove,atomReturn⟩

def pinned : Option Code := read pin56131.blocks

set_option maxRecDepth 8192 in
theorem pinned_exact : pinned = some canonical := by decide +kernel

def execute (code : Code) (im : CharsetMatch.Image mir) (a : Address) (p : Policy)
    (span : Span) (next : Nat) : Option Parsed := do
  guard (code.setReturn == 54 && code.setSlot == code.setMove)
  let kind := LeafDotFrames.checkedSet im a p
  guard (code.spanReturn == 55 && code.kindSlot == code.kindMove && code.spanSlot == code.spanMove)
  let tree : Parsed := ⟨.charSet kind span,next⟩
  guard (code.exprReturn == 56 && code.exprSlot == code.exprMove && code.atomReturn == 71)
  return tree

def run (im : CharsetMatch.Image mir) (a : Address) (p : Policy)
    (span : Span) (next : Nat) : Option Parsed :=
  pinned.bind fun code => execute code im a p span next

theorem run_exact (im : CharsetMatch.Image mir) (a : Address) (p : Policy) (span : Span) (next : Nat) :
    run im a p span next = some (LeafDotFrames.parsed im a p span next) := by
  rw [run,pinned_exact]
  rfl

def parsed (im : CharsetMatch.Image mir) (a : Address) (p : Policy) (span : Span) (next : Nat) : Parsed :=
  (run im a p span next).get (by rw [run_exact]; rfl)

theorem parsed_exact (im : CharsetMatch.Image mir) (a : Address) (p : Policy) (span : Span) (next : Nat) :
    parsed im a p span next = ⟨RustParserRecursive.dotNode p span,next⟩ :=
  (Option.get_of_eq_some _ (run_exact im a p span next)).trans (LeafDotFrames.parsed_exact im a p span next)

def decode (mir : String) : Option Code := do
  guard (pin56131.check (Artifact.rows mir))
  pinned

theorem decode_bound {mir : String} (im : CursorRoute.Image mir) : decode mir = some canonical := by
  have pinnedAtom := (Atom.decode_iff.mp im.lexical.parser.base.atomic).2.1
  simp [decode, PublicPin.Body.check_iff.mpr pinnedAtom, guard, pinned_exact]

end RegexRel.SourceMatch.Trust.LeafDotCall
