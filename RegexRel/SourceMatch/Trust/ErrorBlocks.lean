module

public import RegexRel.SourceMatch.Trust.Parser

/-!
The two parser error entry points pass a kind and the original message/span to
the common constructor. The constructor follows its Into<String> return edge,
copies the two span projections, and moves the owned message and fresh hint
into its result. String conversion is an explicit ordinary-return service.
-/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ErrorBlocks

open RegexSourceLanguage (ErrorCategory)
open RustAstAdapter (Span)
open MatchRelA4Unsupported (FrontendError)
open MatchRelB2MirParse (Error)
open Artifact (rows)
open PublicPin (pin53573 pin53596 pin53612)

inductive Use where
  | copy (reg : Nat)
  | move (reg : Nat)
  deriving DecidableEq, Repr

def Use.reg : Use → Nat
  | .copy r | .move r => r

def Use.moved : Use → Bool
  | .copy _ => false
  | .move _ => true

def readUse (s : String) : Option Use :=
  match s.splitOn " _" with
  | ["copy",r] => r.toNat?.map .copy
  | ["move",r] => r.toNat?.map .move
  | _ => none

def readStore (s : String) : Option (Nat × String) := do
  let [dest,rhs] := s.splitOn " = " | none
  guard (dest.startsWith "_")
  return (← ((dest.drop 1).toString).toNat?,rhs)

def continuation (s : String) : Option (String × Nat) := do
  let [expression,edge] := s.splitOn " -> [return: bb" | none
  let [target,""] := edge.splitOn ", unwind unreachable];" | none
  return (expression,← target.toNat?)

structure Projection where
  dest : Nat
  source : Nat
  field : Nat
  deriving DecidableEq, Repr

def readProjection (s : String) : Option Projection := do
  let (d,rhs) ← readStore s
  let projection ← Parser.literalBetween rhs "copy (_" ": usize);"
  let [src,field] := projection.splitOn "." | none
  return ⟨d,← src.toNat?,← field.toNat?⟩

structure Assemble where
  dest : Nat
  kind : Use
  text : Use
  start : Use
  stop : Use
  hint : Use
  deriving DecidableEq, Repr

def readAssemble (s : String) : Option Assemble := do
  let (d,rhs) ← readStore s
  let fields ← Parser.literalBetween rhs "FrontendError { " " };"
  let [kind,text,start,stop,hint] := fields.splitOn ", " | none
  let arg := fun key s =>
    match s.splitOn (key ++ ": ") with
    | ["",operand] => readUse operand
    | _ => none
  return ⟨d,← arg "kind" kind,← arg "message" text,← arg "span_start" start,
    ← arg "span_end" stop,← arg "hint" hint⟩

structure Constructor where
  convertDest : Nat
  convertText : Use
  converted : Nat
  start : Projection
  stop : Projection
  absent : Nat
  assemble : Assemble
  deriving DecidableEq, Repr

def readConstructor (body : List String) : Option Constructor := do
  let [call,start,stop,noneHint,assemble,"return;"] := body | none
  let (d,rhs) ← readStore call
  let (expr,next) ← continuation rhs
  let source ← Parser.literalBetween expr "<impl Into<String> as Into<std::string::String>>::into(" ")"
  let (h,e) ← readStore noneHint
  guard (e == "std::option::Option::<std::string::String>::None;")
  return ⟨d,← readUse source,next,← readProjection start,← readProjection stop,h,← readAssemble assemble⟩

structure Wrapper where
  kindDest : Nat
  kind : ErrorCategory
  callDest : Nat
  callKind : Use
  callText : Use
  callSpan : Use
  returned : Nat
  deriving DecidableEq

def readWrapper (body : List String) : Option Wrapper := do
  let [kindRow,call,"return;"] := body | none
  let (kindDest,kindCtor) ← readStore kindRow
  let kind ← match kindCtor with
    | "FrontendErrorKind::Syntax;" => some ErrorCategory.syntax
    | "FrontendErrorKind::Unsupported;" => some ErrorCategory.unsupported
    | _ => none
  let (d,rhs) ← readStore call
  let (expr,next) ← continuation rhs
  let args ← Parser.literalBetween expr "FrontendError::new::<impl Into<String>>(" ")"
  let [tag,text,span] := args.splitOn ", " | none
  return ⟨kindDest,kind,d,← readUse tag,← readUse text,← readUse span,next⟩

structure Program where
  constructor : Constructor
  syntaxError : Wrapper
  unsupportedError : Wrapper
  deriving DecidableEq

def canonical : Program :=
  ⟨⟨4,.copy 2,1,⟨5,3,0⟩,⟨6,3,1⟩,7,⟨0,.copy 1,.move 4,.move 5,.move 6,.move 7⟩⟩,
    ⟨3,.syntax,0,.move 3,.copy 1,.copy 2,1⟩,
    ⟨3,.unsupported,0,.move 3,.copy 1,.copy 2,1⟩⟩

def instructions (b : PublicPin.Body) (image : List String) : List String :=
  ((rows (b.codeAt image)).filter (·.startsWith "        ")).map (·.trimAscii.toString)

def decodeRows (image : List String) : Option Program := do
  guard (pin53573.check image && pin53596.check image && pin53612.check image)
  let ctor ← readConstructor (instructions pin53573 image)
  let syntaxEntry ← readWrapper (instructions pin53596 image)
  let unsupportedEntry ← readWrapper (instructions pin53612 image)
  return ⟨ctor,syntaxEntry,unsupportedEntry⟩

def decode (mir : String) : Option Program := do
  let p ← decodeRows (rows mir)
  guard (decide (p = canonical))
  return p

theorem decode_exact {mir : String} {p : Program} (ok : decode mir = some p) :
    decodeRows (rows mir) = some canonical ∧ p = canonical := by
  obtain ⟨decoded,body,tail⟩ := Option.bind_eq_some_iff.mp ok
  by_cases h : decoded = canonical
  · obtain rfl : decoded = p := by simpa [guard,h] using tail
    exact ⟨h ▸ body,h⟩
  · simp [guard,h] at tail

inductive Value where
  | tag (kind : ErrorCategory)
  | text (value : String)
  | span (value : Span)
  | word (value : Nat)
  | hint (value : Option String)
  | error (value : Error)

abbrev Regs := List (Nat × Value)

def lookup (state : Regs) (r : Nat) : Option Value := (state.lookup r)

def erase (state : Regs) (r : Nat) : Regs := state.filter (·.1 != r)

def store (state : Regs) (r : Nat) (v : Value) : Option Regs :=
  if (lookup state r).isSome then none else some ((r,v) :: state)

def transfer (state : Regs) (src : Use) : Option (Value × Regs) := do
  let value ← lookup state src.reg
  return (value, if src.moved then erase state src.reg else state)

theorem lookup_erased (state : Regs) (r : Nat) : lookup (erase state r) r = none := by
  simp [lookup,erase]
  grind

theorem moved_slot_dead (state : Regs) (r : Nat) {v : Value} {s : Regs}
    (read : transfer state (.move r) = some (v,s)) : lookup s r = none := by
  unfold transfer at read
  cases g : lookup state r with
  | none => simp [Use.reg,g] at read
  | some val =>
    simp [Use.reg,Use.moved,g] at read
    rw [← read.2]
    exact lookup_erased _ _

theorem copied_slot_live (state : Regs) (r : Nat) {v : Value} {s : Regs}
    (read : transfer state (.copy r) = some (v,s)) : s = state ∧ lookup s r = some v := by
  unfold transfer at read
  cases g : lookup state r with
  | none => simp [Use.reg,g] at read
  | some val =>
    simp [Use.reg,Use.moved,g] at read
    obtain ⟨rfl,rfl⟩ := read
    exact ⟨rfl,g⟩

def project (op : Projection) (state : Regs) : Option Regs := do
  let .span span ← lookup state op.source | none
  let field ← [span.start,span.stop][op.field]?
  store state op.dest (.word field)

def pack (op : Assemble) (state : Regs) : Option Regs := do
  let (.tag kind,state) ← transfer state op.kind | none
  let (.text msg,state) ← transfer state op.text | none
  let (.word start,state) ← transfer state op.start | none
  let (.word stop,state) ← transfer state op.stop | none
  let (.hint hint,state) ← transfer state op.hint | none
  store state op.dest (.error ⟨kind,msg,⟨start,stop⟩,hint⟩)

structure Constructed where
  error : Error
  locals : Regs

def construct (code : Constructor) (convert : String → Option String) (kind : ErrorCategory)
    (message : String) (span : Span) : Option Constructed := do
  let inputs : Regs := [(1,.tag kind),(2,.text message),(3,.span span)]
  let (.text text,state) ← transfer inputs code.convertText | none
  let into ← convert text
  let state ← store state code.convertDest (.text into)
  guard (code.converted == 1)
  let state ← project code.start state
  let state ← project code.stop state
  let state ← store state code.absent (.hint none)
  let state ← pack code.assemble state
  let (.error value,after) ← transfer state (.move 0) | none
  return ⟨value,after⟩

theorem construct_canonical (convert : String → Option String) (kind : ErrorCategory)
    (message : String) (span : Span) :
    construct canonical.constructor convert kind message span =
    (convert message).map (fun into =>
      ⟨⟨kind,into,span,none⟩,[(1,.tag kind),(2,.text message),(3,.span span)]⟩) := by
  cases span with
  | mk a b =>
    change (do
      let into ← convert message
      pure (Constructed.mk ⟨kind,into,⟨a,b⟩,none⟩
        [(1,.tag kind),(2,.text message),(3,.span ⟨a,b⟩)])) = _
    cases convert message <;> rfl

structure Run where
  error : Error
  caller : Regs
  constructor : Regs

def Wrapper.run (p : Wrapper) (c : Constructor) (convert : String → Option String)
    (message : String) (span : Span) : Option Run := do
  let inputs : Regs := [(1,.text message),(2,.span span)]
  let state ← store inputs p.kindDest (.tag p.kind)
  let (.tag tag,state) ← transfer state p.callKind | none
  let (.text msg,state) ← transfer state p.callText | none
  let (.span loc,state) ← transfer state p.callSpan | none
  let got ← construct c convert tag msg loc
  let state ← store state p.callDest (.error got.error)
  guard (p.returned == 1)
  let (.error value,after) ← transfer state (.move 0) | none
  return ⟨value,after,got.locals⟩

def Program.wrapper (p : Program) : ErrorCategory → Wrapper
  | .syntax => p.syntaxError
  | .unsupported => p.unsupportedError

def run (p : Program) (convert : String → Option String) (kind : ErrorCategory)
    (message : String) (span : Span) : Option Run :=
  (p.wrapper kind).run p.constructor convert message span

theorem run_canonical (convert : String → Option String) (kind : ErrorCategory)
    (message : String) (span : Span) :
    run canonical convert kind message span =
    (convert message).map (fun into =>
      ⟨⟨kind,into,span,none⟩,[(1,.text message),(2,.span span)],
          [(1,.tag kind),(2,.text message),(3,.span span)]⟩) := by
  cases kind <;> simp only [run, Program.wrapper, Wrapper.run, canonical]
  all_goals
    change (do
      let built ← construct canonical.constructor convert _ message span
      pure (Run.mk built.error _ built.locals)) = _
    rw [construct_canonical]
    cases convert message <;> rfl

theorem run_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (convert : String → Option String) (kind : ErrorCategory) (message : String) (span : Span) :
    run p convert kind message span =
    (convert message).map (fun into =>
      ⟨⟨kind,into,span,none⟩,[(1,.text message),(2,.span span)],
          [(1,.tag kind),(2,.text message),(3,.span span)]⟩) := by
  rw [(decode_exact ok).2,run_canonical]

theorem public_error {mir : String} {p : Program} {out : Run}
    (loaded : decode mir = some p) {convert : String → Option String} {kind message span}
    (ok : run p convert kind message span = some out) :
    ∃ text, convert message = some text ∧
      MatchRelG3Lift.publicError out.error =
        MatchRelA4Unsupported.errorNew MatchRelA4Unsupported.pinnedFrontend
          (match kind with | .syntax => .syntax | .unsupported => .unsupported)
          (fun _ => text) message ⟨span.start,span.stop⟩ := by
  rw [run_exact loaded] at ok
  obtain ⟨built,conversion,rfl⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨built,conversion,?_⟩
  rw [MatchRelA4Unsupported.captured_frontend_new]
  cases kind <;> rfl

theorem returned_fault_before_hint {mir : String} {p : Program}
    (ok : decode mir = some p) (f : ParserSites.Fault) :
    let error := MatchRelB2MirWire.nativeError f
    ((run p some error.kind error.message error.span).map Run.error) =
      some {error with hint := none} := by
  simp [run_exact ok]

end RegexRel.SourceMatch.Trust.ErrorBlocks
