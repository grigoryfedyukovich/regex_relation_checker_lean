module

public import RegexRel.SourceMatch.Trust.PublicMatchExecution

/-! Selected parser storage cuts on the recursion executed by the checked
parser. Requested slots describe initialized element storage or a box's
single payload. The limits are per cut, in elements. Physical allocator
return, Vec capacity growth and total simultaneously live bytes remain
outside this model. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserAllocation

open PublicPin (Body pin53936 pin54102 pin54411 pin54657)
open RecursiveCleanup (Run Layer)
open ParserSites (Result)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed Sequence)
open MatchRelB2MirEndpoint (Address)
open MatchRelG3RawNfa (NativeConfig)

inductive Site where
  | cursorCollect | alternateSeed | concatPush | alternatePush | repeatBox
  deriving DecidableEq, Repr

def Site.block : Site → Nat
  | .cursorCollect | .alternateSeed => 1
  | .concatPush => 13
  | .alternatePush => 20
  | .repeatBox => 55

structure Cut where
  site : Site
  slots : Nat
  deriving DecidableEq, Repr

def bodies : List Body := [pin53936, pin54102, pin54411, pin54657]

def readCut (body : Body) (image : List String) (site : Site) : Option String := do
  let blocks ← RecursiveCleanup.readBody image body
  let block ← blocks[site.block]?
  return block.terminator

def candidate (image : List String) : Option (List String) := do
  return [← readCut pin53936 image .cursorCollect, ← readCut pin54102 image .alternateSeed,
    ← readCut pin54411 image .concatPush, ← readCut pin54102 image .alternatePush,
    ← readCut pin54657 image .repeatBox]

def canonical : List String :=
  ["_3 = <CharIndices<'_> as Iterator>::collect::<Vec<(usize, char)>>(move _4) -> [return: bb2, unwind unreachable];",
   "_6 = Box::<[Expr; 1]>::new_uninit() -> [return: bb2, unwind unreachable];",
   "_10 = Vec::<Expr>::push(move _11, copy _16) -> [return: bb3, unwind unreachable];",
   "_17 = Vec::<Expr>::push(move _18, copy _23) -> [return: bb10, unwind unreachable];",
   "_84 = Box::<Expr>::new(move _85) -> [return: bb56, unwind unreachable];"]

def decode (mir : String) : Bool :=
  let image := Artifact.rows mir
  (candidate image == some canonical) && bodies.all (·.check image)

theorem decode_exact {mir : String} (ok : decode mir = true) :
    candidate (Artifact.rows mir) = some canonical ∧
      ∀ b ∈ bodies, PublicPin.Bound b (Artifact.rows mir) := by
  unfold decode at ok
  simp only [Bool.and_eq_true] at ok
  have accepted := ok
  exact ⟨eq_of_beq accepted.1, fun b hb =>
    PublicPin.Body.check_iff.mp (List.all_eq_true.mp accepted.2 b hb)⟩

/-- The three extra events use blocks disjoint from the existing ownership
events on their local. The repeat transfer is already emitted by cleanup. -/
def cutOf (e : RecursiveCleanup.Event) : Option Cut :=
  match e.action, e.owner.kind, e.block with
  | .transfer, .altSeed, 1 => some ⟨.alternateSeed,e.owner.children⟩
  | .transfer, .catItems, 13 => some ⟨.concatPush,e.owner.children⟩
  | .transfer, .altItems, 20 => some ⟨.alternatePush,e.owner.children⟩
  | .transfer, .repeatAtom, 55 => some ⟨.repeatBox,e.owner.children⟩
  | _, _, _ => none

def sequence (p : RecursiveCleanup.Program) (cur : CursorRoute.Image mir)
    (policy : Policy) (s : CursorRoute.State) (leaf : Nat → Run Parsed)
    (rest : Nat → Nat → Run Sequence) (i count : Nat) : Run Sequence :=
  RecursiveCleanup.sequence p cur policy s leaf
    (fun j k => (rest j k).prepend [⟨.transfer,Site.concatPush.block,⟨.catItems,k⟩⟩]) i count

def branches (p : RecursiveCleanup.Program) (cur : CursorRoute.Image mir)
    (s : CursorRoute.State) (cat : Nat → Run Sequence)
    (rest : Nat → Nat → Run Sequence) (i count : Nat) : Run Sequence :=
  RecursiveCleanup.branches p cur s cat
    (fun j k => (rest j k).prepend [⟨.transfer,Site.alternatePush.block,⟨.altItems,k⟩⟩]) i count

def alternate (p : RecursiveCleanup.Program) (cur : CursorRoute.Image mir)
    (s : CursorRoute.State) (cat : Nat → Run Sequence)
    (rest : Nat → Nat → Run Sequence) (i : Nat) : Run Parsed :=
  let event : RecursiveCleanup.Event := ⟨.transfer,Site.alternateSeed.block,⟨.altSeed,1⟩⟩
  let start := CursorRoute.offset cur.program {s with pos := i}
  (RecursiveCleanup.alternate p cur s cat rest i).prepend (if start.isSome then [event] else [])

def layer (p : RecursiveCleanup.Program) (im : ClassCleanup.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 =>
    let bottom := CharsetMatch.layer im.base a policy s 0
    ⟨fun i => ⟨bottom.leaf i,[]⟩,fun i _ => ⟨bottom.cat i,[]⟩,
      fun i _ => ⟨bottom.branches i,[]⟩,fun i => ⟨bottom.alt i,[]⟩⟩
  | n + 1 =>
    let cur := im.base.norm.classes.sh.esc.cls.cursor
    let prev := layer p im a policy s n
    ⟨ClassCleanup.atom p im a policy s prev.alt,
      sequence p cur policy s.state prev.leaf prev.cat,
      branches p cur s.state (fun i => prev.cat i 0) prev.branches,
      alternate p cur s.state (fun i => prev.cat i 0) prev.branches⟩

theorem layer_output (im : ClassCleanup.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) (fuel : Nat) :
    RecursiveCleanup.Projects (layer RecursiveCleanup.canonical im a policy s fuel)
      (CharsetMatch.layer im.base a policy s fuel) := by
  induction fuel with
  | zero => exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    rcases ih with ⟨hLeaf,hCat,hBranches,hAlt⟩
    unfold RecursiveCleanup.Projects
    rw [layer, CharsetMatch.layer]
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      rw [ClassCleanup.atom_output, funext hAlt]
    · intro i count
      unfold sequence
      rw [RecursiveCleanup.sequence_output _ _ _ _ _ _
        (fun j k => (Run.prepend_output _ _).trans (hCat j k)), funext hLeaf]
    · intro i count live
      unfold branches
      rw [RecursiveCleanup.branches_output _ _ _ _ _
        (fun j k nonzero => (Run.prepend_output _ _).trans (hBranches j k nonzero)) _ _ live,
        funext (fun j => hCat j 0)]
    · intro i
      unfold alternate
      rw [Run.prepend_output, RecursiveCleanup.alternate_output _ _ _ _ _ hBranches,
        funext (fun j => hCat j 0)]

def grammar (p : RecursiveCleanup.Program) (im : ClassCleanup.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Run Parsed :=
  (layer p im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos

theorem grammar_output (im : ClassCleanup.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) :
    (grammar RecursiveCleanup.canonical im a policy s).output =
      (ClassCleanup.grammar RecursiveCleanup.canonical im a policy s).output := by
  unfold grammar ClassCleanup.grammar
  rw [(layer_output im a policy s _).2.2.2]
  exact ((RecursiveCleanup.layer_with_output RecursiveCleanup.canonical rfl _ _ _
    (CharsetMatch.layer im.base a policy s) (CharsetMatch.atom im.base a policy s)
    (ClassCleanup.atom RecursiveCleanup.canonical im a policy s)
    (ClassCleanup.atom_output im a policy s) (fun _ => rfl) _).2.2.2 _).symm

def cuts (s : ClassRoute.Ready) (r : Run Parsed) : List Cut :=
  ⟨.cursorCollect,s.state.entries.length⟩ :: r.events.filterMap cutOf

private theorem cursor_count (chars : List Char) (offset : Nat) :
    (RustParserStream.charIndicesFrom offset chars).length = chars.length := by
  induction chars generalizing offset with
  | nil => rfl
  | cons ch rest ih => simp [RustParserStream.charIndicesFrom, ih]

theorem cursor_cut_exact (im : ClassRoute.Image mir) (input : String)
    (width : input.utf8ByteSize < 2^64) (r : Run Parsed) :
    (cuts (ClassRoute.boot im input width) r).head? =
      some ⟨.cursorCollect,input.toList.length⟩ := by
  simp [cuts,
    RustParserStream.charIndices, cursor_count, ClassRoute.boot_exact, Parser.Cursor.init]

/-- A successful first-party lookahead reads an initialized slot of the
same scalar-index vector emitted by the collection cut. -/
theorem lookahead_in_cut (im : ClassRoute.Image mir) (input : String)
    (width : input.utf8ByteSize < 2^64) (cursor distance : Nat) (entry : RustParserStream.Entry)
    (read : ClassRoute.ahead im.cursor.program (ClassRoute.boot im input width).state cursor distance =
      some entry) :
    cursor + distance < input.toList.length := by
  rw [ClassRoute.ahead_exact im (ClassRoute.boot im input width)] at read
  have inputEq : (ClassRoute.boot im input width).state.input = input :=
    congrArg (fun s : CursorRoute.State => s.input) (ClassRoute.boot_exact im input width)
  rw [inputEq, RustParserStream.peekN] at read
  by_contra length
  have outside := (RustParserStream.end_of_input input (cursor + distance)).2
    (Nat.le_of_not_gt length)
  rw [outside] at read
  contradiction

def firstDenied (limits : Site → Nat) (trace : List Cut) : Option Cut :=
  trace.find? (fun c => decide (limits c.site < c.slots))

theorem first_denied_split {limits : Site → Nat} {trace : List Cut} {cut : Cut} :
    firstDenied limits trace = some cut ↔ ∃ before after,
      trace = before ++ cut :: after ∧ (∀ c ∈ before, c.slots ≤ limits c.site) ∧
      limits cut.site < cut.slots := by
  unfold firstDenied
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨denied,before,after,equal,room⟩
    exact ⟨before,after,equal,fun c hc => by simpa using room c hc,of_decide_eq_true denied⟩
  · rintro ⟨before,after,equal,room,denied⟩
    exact ⟨decide_eq_true denied,before,after,equal,fun c hc => by simpa using room c hc⟩

theorem all_admitted {limits : Site → Nat} {trace : List Cut} :
    firstDenied limits trace = none ↔ ∀ cut ∈ trace, cut.slots ≤ limits cut.site := by
  simp [firstDenied, List.find?_eq_none]

structure Certificate (files : PublicPin.Files) where
  base : PublicMatchExecution.Certificate files
  verified : decode (PublicMatchExecution.ImageText base.charset) = true

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← PublicMatchExecution.certify files
  if h : decode (PublicMatchExecution.ImageText base.charset) = true then return ⟨base,h⟩
  else none

structure CheckedRun where
  output : Except Cut (ParserCleanup.Result Parsed)
  cuts : List Cut

def run (c : Certificate files) (limits : Site → Nat) (cfg : NativeConfig)
    (pattern : String) : Option CheckedRun := do
  if width : pattern.utf8ByteSize < 2^64 then
    let im := PublicMatchExecution.parser c.base
    let s := ClassRoute.boot im.base.norm.classes.sh.esc.cls pattern width
    let traced := grammar c.base.recursive im MatchRelB2MirEndpoint.defaultAddress cfg.policy s
    let trace := cuts s traced
    match firstDenied limits trace with
    | some denied => return ⟨.error denied,trace⟩
    | none =>
      let parsed ← PublicMatchExecution.parse c.base.recursive c.base.parserExit im cfg pattern
      return ⟨.ok parsed.result,trace⟩
  else none

theorem run_projects (c : Certificate files) (limits : Site → Nat) (cfg : NativeConfig)
    (pattern : String) {out : ParserCleanup.Result Parsed} {trace : List Cut}
    (returned : run c limits cfg pattern = some ⟨.ok out,trace⟩) :
    (PublicMatchExecution.parse c.base.recursive c.base.parserExit
      (PublicMatchExecution.parser c.base) cfg pattern).map RecursiveCleanup.ParsedRun.result =
      some out ∧ ∀ cut ∈ trace, cut.slots ≤ limits cut.site := by
  let im := PublicMatchExecution.parser c.base
  by_cases width : pattern.utf8ByteSize < 2^64
  · let s := ClassRoute.boot im.base.norm.classes.sh.esc.cls pattern width
    let traced := grammar c.base.recursive im MatchRelB2MirEndpoint.defaultAddress cfg.policy s
    unfold run at returned
    rw [dite_eq_left width] at returned
    change (match firstDenied limits (cuts s traced) with
      | some denied => some (CheckedRun.mk (.error denied) (cuts s traced))
      | none => (PublicMatchExecution.parse c.base.recursive c.base.parserExit im cfg pattern).bind
          (fun parsed => some ⟨.ok parsed.result,cuts s traced⟩)) = some ⟨.ok out,trace⟩ at returned
    cases checked : firstDenied limits (cuts s traced) with
    | some denied =>
      rw [checked] at returned
      cases returned
    | none =>
      rw [checked] at returned
      dsimp only at returned
      generalize PublicMatchExecution.parse c.base.recursive c.base.parserExit im cfg pattern =
        baseline at returned ⊢
      cases baseline with
      | none => contradiction
      | some parsed =>
        cases returned
        exact ⟨rfl,all_admitted.mp checked⟩
  · unfold run at returned
    rw [dite_eq_right width] at returned
    contradiction

theorem run_source (c : Certificate files) (limits : Site → Nat) (cfg : NativeConfig)
    (pattern : String) (width : pattern.utf8ByteSize < 2^64)
    {out : ParserCleanup.Result Parsed} {trace : List Cut}
    (returned : run c limits cfg pattern = some ⟨.ok out,trace⟩) :
    out.output = Parse.run cfg pattern := by
  have parsed := (run_projects c limits cfg pattern returned).1
  have projected := congrArg (Option.map ParserCleanup.Result.output) parsed
  rw [Option.map_map, PublicMatchExecution.parse_exact c.base.recursiveChecked
    c.base.parserChecked (PublicMatchExecution.parser c.base),
    CharsetMatch.parse_exact _ _ _ width] at projected
  exact (Option.some.inj projected).symm

end RegexRel.SourceMatch.Trust.ParserAllocation
