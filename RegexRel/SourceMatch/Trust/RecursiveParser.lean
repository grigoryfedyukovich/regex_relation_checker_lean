module
public import RegexRel.SourceMatch.Trust.Concatenation
public import RegexRel.SourceMatch.Trust.Repetition
public import RegexRel.SourceMatch.Trust.Atom
public import RegexRel.SourceMatch.Trust.Preparation

/-! Anchor validation on a decoded AST. The iterator, Box and vector primitives
assume valid live storage. Only canonical switch tables are admitted. Unmatched
targets are outside the supported program, never an accepted image. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.RecursiveParser
open RustAstAdapter (Expr)
open RustParserAnchors (AnchorError)
open RustParserRecursive (Parsed Sequence nextChar)
open MatchRelB2MirCaptured (captured)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)
open MatchRelA4Unsupported (FrontendError)
open ParserSites (Layer Result abortAt)
open _root_.RegexRel.SourceMatch.Trust.Parser (branchTarget branchPairs readTerminator withTerminator)

namespace Anchors

abbrev Table := List (String × Nat)
structure Program where
  root : Table
  next : Table
  part : Table
  first : Table
  last : Table
  pass : Table
  nested : Table
  child : Table
  resume : Table
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨[("3",3),("6",2),("7",2),("otherwise",1)],
   [("0",12),("1",11),("otherwise",10)],
   [("6",15),("7",14),("otherwise",13)],
   [("0",16),("otherwise",8)], [("0",19),("otherwise",8)],
   [("0",8),("1",24),("otherwise",10)],
   [("3",4),("4",3),("5",2),("6",5),("7",5),("otherwise",1)],
   [("0",13),("1",12),("otherwise",11)], [("0",9),("1",16),("otherwise",11)]⟩

def skeleton (image : List String) (body : PublicPin.Body) (fields : List (Nat × Nat)) :
    Option (List String) := do
  let lines := Artifact.rows (body.codeAt image)
  let mut shape := body
  for (bb,reg) in fields do
    shape := withTerminator shape bb (← readTerminator lines reg)
  guard (shape.check image)
  return lines

def candidate (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let top ← skeleton image PublicPin.pin58181 [(0,3),(9,12),(11,16),(15,17),(18,18),(23,28)]
  let inner ← skeleton image PublicPin.pin58374 [(0,3),(10,12),(15,16)]
  return ⟨← branchPairs top 3,← branchPairs top 12,← branchPairs top 16,
    ← branchPairs top 17,← branchPairs top 18,← branchPairs top 28,
    ← branchPairs inner 3,← branchPairs inner 12,← branchPairs inner 16⟩

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if p = canonical then some p else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i eq
    exact (Option.some.inj h).symm.trans eq
  · contradiction

/- Dispatch on the captured ExprKind tag. A successful recursive return
continues the child iterator. A break retains the first diagnostic. -/
mutual
  def visit (p : Program) : Expr → Option AnchorError
    | .anchorStart span =>
      if branchTarget p.nested "6" = some 5 then some ⟨.nested,span⟩ else none
    | .anchorEnd span =>
      if branchTarget p.nested "7" = some 5 then some ⟨.nested,span⟩ else none
    | .concat xs _ => if branchTarget p.nested "3" = some 4 then children p xs else none
    | .alt xs _ => if branchTarget p.nested "4" = some 3 then children p xs else none
    | .repeat body _ _ _ => if branchTarget p.nested "5" = some 2 then visit p body else none
    | _ => none
  def children (p : Program) : List Expr → Option AnchorError
    | [] => none
    | e :: rest =>
      if branchTarget p.child "1" = some 12 then
        match visit p e with
        | none => if branchTarget p.resume "0" = some 9 then children p rest else none
        | some err => if branchTarget p.resume "1" = some 16 then some err else none
      else none
end

theorem visit_exact (e : Expr) : visit canonical e = MatchRelB2MirAnchorWalk.visit e := by
  induction e using Expr.rec (motive_2 := fun xs =>
    children canonical xs = MatchRelB2MirAnchorWalk.visitChildren xs) with
  | empty _ | literal _ _ | charSet _ _ | anchorStart _ | anchorEnd _ => rfl
  | concat xs _ ih | alt xs _ ih => exact ih
  | «repeat» body _ _ _ ih => exact ih
  | nil => rfl
  | cons e es first tail =>
    rw [children,MatchRelB2MirAnchorWalk.visitChildren,first,tail]
    cases MatchRelB2MirAnchorWalk.visit e <;> rfl

def part (p : Program) (size : Nat) (item : Expr × Nat) : Option AnchorError :=
  if branchTarget p.next "1" = some 11 then
    match item.1 with
    | .anchorStart span =>
      let pc := branchTarget p.first (if item.2 = 0 then "otherwise" else "0")
      if branchTarget p.part "6" = some 15 ∧ pc = some 16 then some ⟨.start,span⟩ else none
    | .anchorEnd span =>
      let pc := branchTarget p.last (if item.2 + 1 = size then "otherwise" else "0")
      if branchTarget p.part "7" = some 14 ∧ pc = some 19 then some ⟨.finish,span⟩ else none
    | e =>
      if branchTarget p.part "otherwise" = some 13 then
        match visit p e with
        | some err => if branchTarget p.pass "1" = some 24 then some err else none
        | none => none
      else none
  else none

theorem part_exact (size : Nat) (item : Expr × Nat) :
    part canonical size item = MatchRelB2MirAnchorWalk.checkPart captured size item := by
  rcases item with ⟨e,i⟩
  cases e with
  | anchorStart s =>
    by_cases ok : i = 0 <;> simp [part,canonical,branchTarget,ok,
      MatchRelB2MirAnchorWalk.checkPart,captured]
  | anchorEnd s =>
    by_cases ok : i+1 = size <;> simp [part,canonical,branchTarget,ok,
      MatchRelB2MirAnchorWalk.checkPart,captured]
  | _ =>
    simp only [part,MatchRelB2MirAnchorWalk.checkPart,visit_exact]
    simp [canonical,branchTarget]
    split <;> first | rfl | (symm; assumption)

def validate (p : Program) : Expr → Option AnchorError
  | .anchorStart s => if branchTarget p.root "6" = some 2 then none else some ⟨.nested,s⟩
  | .anchorEnd s => if branchTarget p.root "7" = some 2 then none else some ⟨.nested,s⟩
  | .concat xs _ => if branchTarget p.root "3" = some 3 then xs.zipIdx.findSome? (part p xs.length) else none
  | e => if branchTarget p.root "otherwise" = some 1 then visit p e else none

theorem validate_exact (e : Expr) :
    validate canonical e = MatchRelB2MirAnchorWalk.validate captured e := by
  cases e with
  | anchorStart _ | anchorEnd _ => rfl
  | concat xs s =>
    change xs.zipIdx.findSome? (part canonical xs.length) = _
    rw [show part canonical xs.length = _ from funext (part_exact xs.length)]
    rfl
  | _ => exact visit_exact _

def run (p : Program) (tree : Parsed) : Except FrontendError Unit :=
  match validate p tree.expr with
  | none => .ok ()
  | some err =>
    let fault := ParserSites.decline .anchorPosition err.span (captured.anchorMessage err.kind)
    .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError fault))

theorem run_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    run p = Parser.anchorsCall := by
  obtain rfl := admitted ok
  funext t
  unfold run Parser.anchorsCall MatchRelB2MirAnchorWalk.finish
  rw [validate_exact]
  cases MatchRelB2MirAnchorWalk.validate captured t.expr <;> rfl

end Anchors

/-- All parser programs originate in the same library image. A term of
this type contains only code and its admission proofs. It is reusable
across requests and is independent of the operands and their outcomes. -/
structure Image (mir : String) where
  parser : Parser.Program
  parsed : Parser.decode mir = some parser
  concat : Concatenation.Program
  concatenated : Concatenation.decode mir = some concat
  atom : Atom.Program
  atomic : Atom.decode mir = some atom
  quant : Repetition.Program
  repeated : Repetition.decode mir = some quant
  boundary : Anchors.Program
  anchored : Anchors.decode mir = some boundary

def decode (mir : String) : Option (Image mir) := do
  match h : Parser.decode mir with
  | none => none
  | some parser =>
    match hc : Concatenation.decode mir with
    | none => none
    | some cat =>
      match ha : Atom.decode mir with
      | none => none
      | some atom =>
        match hr : Repetition.decode mir with
        | none => none
        | some quant =>
          match hb : Anchors.decode mir with
          | none => none
          | some boundary => some ⟨parser,h,cat,hc,atom,ha,quant,hr,boundary,hb⟩

variable {mir : String}

def sequenceStep (image : Image mir) (policy : Policy) (input : String)
    (atom : Nat → Result Parsed) (rest : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  match Concatenation.decision image.concat (nextChar input i) with
  | some 16 => .ok ⟨[],i⟩
  | some 9 => Concatenation.resumeStep image.concat input i rest
      (Repetition.afterAtom image.quant policy input i (atom i))
  | _ => .error (abortAt input i)

theorem sequence_exact (image : Image mir) (policy : Policy) (input : String)
    (atom : Nat → Result Parsed) (rest : Nat → Result Sequence) :
    sequenceStep image policy input atom rest =
    Concatenation.step image.concat policy input atom rest := by
  funext i
  unfold sequenceStep Concatenation.step
  rw [Repetition.after_atom_exact image.repeated]
  split <;> split <;> (first | rfl | grind)

def layer (image : Image mir) (address : Address) (policy : Policy) (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i),fun i => .error (abortAt input i),
    fun i => .error (abortAt input i),fun i => .error (abortAt input i)⟩
  | fuel + 1 =>
    let prev := layer image address policy input fuel
    ⟨Atom.run image.atom address policy input prev.alt,
     sequenceStep image policy input prev.leaf prev.cat,
     Parser.Alternation.branches image.parser.alternation input prev.cat prev.branches,
     Parser.Alternation.alternate image.parser.alternation input prev.cat prev.branches⟩

theorem all_depths (image : Image mir) (address : Address) (policy : Policy) (input : String)
    (fuel : Nat) : layer image address policy input fuel =
      Concatenation.layer image.concat image.parser.alternation address policy input fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [layer, Concatenation.layer, ih]
    have atomEq (alt) : Atom.run image.atom address policy input alt =
        MatchRelB2MirEndpoint.atom address policy input alt :=
      funext (Atom.run_exact image.atomic address policy input alt)
    simp only [atomEq,sequence_exact]

def recurse (image : Image mir) (address : Address) (policy : Policy)
    (s : Parser.Cursor.State) : Except FrontendError (Parsed × Nat) :=
  match (layer image address policy s.input (6 * (s.input.toList.length + 1))).alt s.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x,x.next)

theorem recurse_exact (image : Image mir) (address : Address) (policy : Policy) :
    recurse image address policy = Parser.recursiveWith image.parser.alternation address policy := by
  funext s
  simp only [recurse,Parser.recursiveWith,all_depths,Concatenation.admitted image.concatenated,
    Concatenation.layer_exact]
  cases (Parser.Alternation.layer image.parser.alternation address policy s.input
    (6 * (s.input.toList.length + 1))).alt s.pos <;> rfl

def run (image : Image mir) (address : Address) (policy : Policy) (text : String) :
    Option (Except FrontendError Parsed) :=
  Parser.run image.parser (recurse image address policy) (Anchors.run image.boundary) text

theorem substitute (image : Image mir) (address : Address) (policy : Policy) (text : String) :
    run image address policy text = Parser.runText mir address policy text := by
  rw [run, recurse_exact, Anchors.run_exact image.anchored, Parser.runText, image.parsed]
  rfl

theorem original_text (image : Image mir) (address : Address) (policy : Policy) (text : String)
    (width : text.utf8ByteSize < 2 ^ 64) : run image address policy text =
      some ((ParserSites.parse policy text).mapError
        (fun e => MatchRelA4Unsupported.rejectionError e.report)) :=
  (substitute image address policy text).trans (Parser.run_public_exact image.parsed _ _ _ width)

open MatchRelG3RawNfa (NativeConfig)
def parse (image : Image mir) (cfg : NativeConfig) :=
  run image MatchRelB2MirEndpoint.defaultAddress cfg.policy

theorem parse_exact (image : Image mir) (cfg : NativeConfig) (text : String)
    (width : text.utf8ByteSize < 2^64) :
    parse image cfg text = some (Parse.run cfg text) :=
  (substitute image _ _ text).trans (Preparation.parse_exact image.parsed cfg text width)

end RegexRel.SourceMatch.Trust.RecursiveParser
