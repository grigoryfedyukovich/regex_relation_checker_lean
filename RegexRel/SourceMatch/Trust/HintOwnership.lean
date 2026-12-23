module

public import RegexRel.SourceMatch.Trust.PublicMatchExecution

/-! Parse's map_err callback owns the FrontendError. Its Option<String>
field is live even when it is None. Only the vacant branch performs an
owned-string transfer, after explicitly dropping the initialized slot. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.HintOwnership

open MatchRelA4Unsupported (FrontendError)
open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open RustParserAnchors (eraseAnchors)
open PublicPin (Block pin53651)

def field := "(_1.4: std::option::Option<std::string::String>)"

structure Program where
  keep : Nat
  replace : Nat
  hint : String
  lift : Nat
  dropped : Nat
  assigned : Nat
  deriving DecidableEq

def pinned : Program := ⟨5, 2, Parser.canonical.defaultHint, 3, 4, 5⟩

def read (blocks : List Block) : Option Program := do
  let .branch (.move 2) [(0, keep)] replace ← decodeBranch (← blocks[1]?).terminator | none
  let fresh ← blocks[replace]?
  let [source] := fresh.statements | none
  let hint ← between "_6 = const \"" "\";" source
  let lift ← decodeSuccessor (← stripPrefix "_5 = <str as ToOwned>::to_owned(move _6) -> " fresh.terminator)
  let retire ← blocks[lift]?
  let dropped ← decodeSuccessor (← stripPrefix ("drop(" ++ field ++ ") -> ") retire.terminator)
  let after ← blocks[dropped]?
  guard (after.statements == [field ++ " = move _4;"])
  let assigned ← label (← between "goto -> " ";" after.terminator)
  return ⟨keep, replace, hint, lift, dropped, assigned⟩

theorem pinned_read : read pin53651.blocks = some pinned := by
  decide +kernel

structure Certificate (mir : String) where
  program : Program
  body : PublicPin.Bound pin53651 (Artifact.rows mir)
  caller : PublicPin.Bound Parser.parseEntry (Artifact.rows mir)
  decoded : read pin53651.blocks = some program

def certify (mir : String) : Option (Certificate mir) := do
  let rows := Artifact.rows mir
  if body : pin53651.check rows = true then
    if caller : Parser.parseEntry.check rows = true then
      match decoded : read pin53651.blocks with
      | none => none
      | some program => some ⟨program, PublicPin.Body.check_iff.mp body, PublicPin.Body.check_iff.mp caller, decoded⟩
    else none
  else none

structure Frame where
  value : Option (Option String)
  fresh : Option (Option String)
  releases : List (Option String) := []

def Frame.retire (s : Frame) : Option Frame := do
  let old ← s.value
  return {s with value := none, releases := [old]}

def Frame.install (s : Frame) : Option Frame := do
  guard s.value.isNone
  let text ← s.fresh
  return {s with value := some text, fresh := none}

def Frame.take (s : Frame) (e : FrontendError) : Option (FrontendError × List (Option String)) := do
  guard s.fresh.isNone
  let hint ← s.value
  return ({e with hint}, s.releases)

def apply (p : Program) (e : FrontendError) : Option (FrontendError × List (Option String)) := do
  let state : Frame := ⟨some e.hint, none, []⟩
  if e.hint.isNone then
    guard (p.replace == 2 && p.lift == 3 && p.dropped == 4 && p.assigned == 5)
    let retired ← state.retire
    let ready ← ({retired with fresh := some (some p.hint)}).install
    ready.take e
  else
    guard (p.keep == 5)
    state.take e

theorem no_store_before_drop (old : Option String) (text : String) :
    (⟨some old, some (some text), []⟩ : Frame).install = none := rfl

theorem replaced_empty_slot (e : FrontendError) (empty : e.hint = none) :
    apply pinned e = some ({e with hint := some pinned.hint}, [none]) := by
  simp [apply, empty, pinned, Frame.retire, Frame.install, Frame.take, guard]

theorem retained_explicit_hint (e : FrontendError) (text : String) (given : e.hint = some text) :
    apply pinned e = some (e, []) := by
  simp [apply, given, pinned, Frame.take, guard]
  cases e
  simp_all

theorem apply_exact {mir : String} (c : Certificate mir) (e : FrontendError) :
    (apply c.program e).map Prod.fst = Parser.defaulted Parser.canonical e := by
  rw [Option.some.inj (c.decoded.symm.trans pinned_read)]
  cases found : e.hint with
  | none =>
    rw [replaced_empty_slot e found]
    simp [Parser.defaulted, found]
    rfl
  | some text =>
    rw [retained_explicit_hint e text found]
    simp [Parser.defaulted, found]
    rfl

def parse {mir : String} (c : Certificate mir) (p : RecursiveCleanup.Program) (exit : ParserCleanup.Program)
    (im : ClassCleanup.Image mir) (cfg : NativeConfig) (pattern : String) : Option RecursiveCleanup.ParsedRun := do
  if width : pattern.utf8ByteSize < 2^64 then
    let sh := im.base.norm.classes.sh
    let s := ClassRoute.boot sh.esc.cls pattern width
    let traced := ClassCleanup.grammar p im MatchRelB2MirEndpoint.defaultAddress cfg.policy s
    let root ← RecursiveCleanup.finish exit sh s (RecursiveCleanup.recursiveOutput traced.output)
    match root.output with
    | .ok _ => return ⟨root,traced.events⟩
    | .error e =>
      let hinted ← (apply c.program e).map Prod.fst
      return ⟨{root with output := .error hinted},traced.events⟩
  else none

theorem parse_exact {mir : String} (c : Certificate mir) (p : RecursiveCleanup.Program) (exit : ParserCleanup.Program)
    (im : ClassCleanup.Image mir) (cfg : NativeConfig) (pattern : String) :
    parse c p exit im cfg pattern = PublicMatchExecution.parse p exit im cfg pattern := by
  simp only [parse, PublicMatchExecution.parse, apply_exact,
    Parser.decode_exact im.base.norm.classes.sh.esc.cls.cursor.lexical.parser.base.parsed]
  rfl

def prepare {files : PublicPin.Files} (base : PublicMatchExecution.Certificate files)
    (hint : Certificate (PublicMatchExecution.ImageText base.charset))
    (rs : Resources) (cfg : NativeConfig) (pattern : String) :
    Option (MatchPipeline.Prepared × List (Nat × Nat) × List RecursiveCleanup.Event) := do
  let parsed ← parse hint base.recursive base.parserExit (PublicMatchExecution.parser base) cfg pattern
  match parsed.result.output with
  | .error e => return (.error e, parsed.result.drops, parsed.events)
  | .ok tree =>
    let core := base.charset.base.decoded.base
    let graph ← ArenaOwnership.fromExpr base.arena core.nodes core.prior.base.shared.compiler
      core.prior.base.shared.outer.core.exec.base.compiler Build.witness rs (eraseAnchors tree.expr)
    return (.ok (tree,graph), parsed.result.drops, parsed.events)

theorem prepare_exact {files : PublicPin.Files} (base : PublicMatchExecution.Certificate files)
    (hint : Certificate (PublicMatchExecution.ImageText base.charset)) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) :
    prepare base hint rs cfg pattern = PublicMatchExecution.prepare base rs cfg pattern := by
  simp only [prepare, PublicMatchExecution.prepare, parse_exact]
  rfl

end RegexRel.SourceMatch.Trust.HintOwnership
