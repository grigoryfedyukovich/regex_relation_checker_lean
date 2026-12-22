module

public import RegexRel.SourceMatch.Trust.ClassAllocationPrefix
public import RegexRel.SourceMatch.Trust.ParserAllocation

/-! Class-union reservations share the recursive parser's allocation order.
The parser projection uses the already checked parser return path. Only
the cursor, parser container cuts and bracket union reservations are metered. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserClassAllocation

open RecursiveCleanup (Layer Run)
open MatchRelB2MirEndpoint (Address)
open MatchRelG3RawNfa (NativeConfig)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)

inductive Cut where
  | parser (cut : ParserAllocation.Cut)
  | classUnion (block slots : Nat)
  | classOverflow (block slots : Nat)
  | classOperand
  deriving DecidableEq, Repr

def denied (limits : ParserAllocation.Site → Nat) (classLimit : Nat) : Cut → Bool
  | .parser cut => decide (limits cut.site < cut.slots)
  | .classUnion _ slots => decide (classLimit < slots)
  | .classOverflow .. | .classOperand => true

def unionEvent (action : RecursiveCleanup.Action) (request : ClassAllocation.Request) : RecursiveCleanup.Event :=
  ⟨action,request.classBlock,⟨.classAccumulator,request.slots⟩⟩

def classEvents (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (i : Nat) : List RecursiveCleanup.Event :=
  let base := im.base
  let bracket := ClassAllocationPrefix.entries base.program base.base.norm.classes.sh.esc policy s i
  let measured := ClassAllocationPrefix.meter (ClassAllocationPrefix.step im a policy (2^64 - 1))
    [] bracket.scan.members
  measured.accepted.map (unionEvent .transfer) ++
    match measured.result with
    | .ok _ => []
    | .error (.union (.overflow requested)) | .error (.union (.limit requested)) =>
      [unionEvent .pop requested]
    | .error _ => [⟨.pop,9,⟨.classAccumulator,0⟩⟩]

def eventCut (event : RecursiveCleanup.Event) : Option Cut :=
  match event with
  | ⟨.transfer,block,⟨.classAccumulator,slots⟩⟩ =>
    if block = 65 ∨ block = 69 then some (.classUnion block slots) else none
  | ⟨.pop,9,⟨.classAccumulator,_⟩⟩ => some .classOperand
  | ⟨.pop,block,⟨.classAccumulator,slots⟩⟩ =>
    if block = 65 ∨ block = 69 then some (.classOverflow block slots) else none
  | _ => (ParserAllocation.cutOf event).map .parser

def atom (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat) :
    Run Parsed :=
  let cur := im.base.base.norm.classes.sh.esc.cls.cursor
  let parser := cur.lexical.parser.base.atom
  let ordinary := ClassCleanup.atom p im.base a policy s alt i
  match CursorRoute.bump cur.program {s.state with pos := i} with
  | some ⟨some e,_,_⟩ =>
    if Parser.branchTarget parser.initial "0" = some 5 ∧ parser.select.target e.character = 16
    then ordinary.prepend (classEvents im a policy s i)
    else ordinary
  | _ => ordinary

theorem atom_output (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat) :
    (atom p im a policy s alt i).output = (ClassCleanup.atom p im.base a policy s alt i).output := by
  unfold atom
  dsimp only
  split
  · split <;> rfl
  · rfl

def layer (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Nat → Layer
  | 0 => ParserAllocation.layer p im.base a policy s 0
  | n + 1 =>
    let cur := im.base.base.norm.classes.sh.esc.cls.cursor
    let prev := layer p im a policy s n
    ⟨atom p im a policy s prev.alt,
      ParserAllocation.sequence p cur policy s.state prev.leaf prev.cat,
      ParserAllocation.branches p cur s.state (fun i => prev.cat i 0) prev.branches,
      ParserAllocation.alternate p cur s.state (fun i => prev.cat i 0) prev.branches⟩

theorem layer_output (im : ClassAllocation.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) (fuel : Nat) :
    RecursiveCleanup.Projects (layer RecursiveCleanup.canonical im a policy s fuel)
      (CharsetMatch.layer im.base.base a policy s fuel) := by
  induction fuel with
  | zero => exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨hLeaf,hCat,hBranches,hAlt⟩ := ih
    unfold RecursiveCleanup.Projects
    rw [layer, CharsetMatch.layer]
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      rw [atom_output, ClassCleanup.atom_output, funext hAlt]
    · intro i count
      unfold ParserAllocation.sequence
      rw [RecursiveCleanup.sequence_output _ _ _ _ _ _
        (fun j k => (Run.prepend_output _ _).trans (hCat j k)), funext hLeaf]
    · intro i count live
      unfold ParserAllocation.branches
      rw [RecursiveCleanup.branches_output _ _ _ _ _
        (fun j k nonzero => (Run.prepend_output _ _).trans (hBranches j k nonzero)) _ _ live,
        funext (fun j => hCat j 0)]
    · intro i
      unfold ParserAllocation.alternate
      rw [Run.prepend_output, RecursiveCleanup.alternate_output _ _ _ _ _ hBranches,
        funext (fun j => hCat j 0)]

def grammar (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) : Run Parsed :=
  (layer p im a policy s (6 * (s.state.input.toList.length + 1))).alt s.state.pos

theorem grammar_output (im : ClassAllocation.Image mir) (a : Address)
    (policy : Policy) (s : ClassRoute.Ready) :
    (grammar RecursiveCleanup.canonical im a policy s).output =
      (ParserAllocation.grammar RecursiveCleanup.canonical im.base a policy s).output := by
  unfold grammar ParserAllocation.grammar
  rw [(layer_output im a policy s _).2.2.2, (ParserAllocation.layer_output im.base a policy s _).2.2.2]

def cuts (s : ClassRoute.Ready) (r : Run Parsed) : List Cut :=
  .parser ⟨.cursorCollect,s.state.entries.length⟩ :: r.events.filterMap eventCut

structure Certificate (files : PublicPin.Files) where
  base : ParserAllocation.Certificate files
  unionChecked : ClassAllocation.decode (PublicMatchExecution.ImageText base.base.charset) = true
  operandChecked : ClassAllocationPrefix.decode (PublicMatchExecution.ImageText base.base.charset) = true

def certify (files : PublicPin.Files) : Option (Certificate files) := do
  let base ← ParserAllocation.certify files
  let text := PublicMatchExecution.ImageText base.base.charset
  if hu : ClassAllocation.decode text = true then
    if ho : ClassAllocationPrefix.decode text = true then return ⟨base,hu,ho⟩
    else none
  else none

def classImage (c : Certificate files) : ClassAllocation.Image
    (PublicMatchExecution.ImageText c.base.base.charset) :=
  ⟨PublicMatchExecution.parser c.base.base,c.unionChecked⟩

structure Receipt where
  output : Except Cut (ParserCleanup.Result Parsed)
  admitted : List Cut

def run (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classLimit : Nat)
    (cfg : NativeConfig) (pattern : String) : Option Receipt := do
  if width : pattern.utf8ByteSize < 2^64 then
    let im := classImage c
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
    let trace := cuts s (grammar c.base.base.recursive im MatchRelB2MirEndpoint.defaultAddress cfg.policy s)
    let fails := denied limits classLimit
    match trace.find? fails with
    | some refused => return ⟨.error refused,trace.takeWhile (fun cut => !fails cut)⟩
    | none =>
      let parsed ← PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit im.base cfg pattern
      return ⟨.ok parsed.result,trace⟩
  else none

theorem first_denied_split {fails : Cut → Bool} {trace : List Cut} {cut : Cut} :
    trace.find? fails = some cut ↔ ∃ after,
      trace = trace.takeWhile (fun req => !fails req) ++ cut :: after ∧
      fails cut = true ∧
      ∀ prior ∈ trace.takeWhile (fun req => !fails req), fails prior = false := by
  constructor
  · intro denied
    obtain ⟨refused,before,after,split,passed⟩ := List.find?_eq_some_iff_append.mp denied
    have taken : trace.takeWhile (fun req => !fails req) = before := by
      rw [split]
      clear denied split
      induction before with
      | nil => simp [refused]
      | cons initial tail ih =>
        have ok := passed initial List.mem_cons_self
        have tailOk := fun req mem => passed req (List.mem_cons_of_mem _ mem)
        simp [ok, ih tailOk]
    exact ⟨after,by rw [taken,split],refused,by simpa [taken] using passed⟩
  · rintro ⟨after,split,refused,passed⟩
    exact List.find?_eq_some_iff_append.mpr ⟨refused,_,after,split,by simpa using passed⟩

theorem run_source (c : Certificate files) (limits : ParserAllocation.Site → Nat)
    (classLimit : Nat) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) (out : ParserCleanup.Result Parsed) (trace : List Cut)
    (returned : run c limits classLimit cfg pattern = some ⟨.ok out,trace⟩) :
    out.output = Parse.run cfg pattern ∧ ∀ cut ∈ trace, denied limits classLimit cut = false := by
  unfold run at returned
  rw [dite_eq_left width] at returned
  let im := classImage c
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
  let observed := cuts s
    (grammar c.base.base.recursive im MatchRelB2MirEndpoint.defaultAddress cfg.policy s)
  change (match observed.find? (denied limits classLimit) with
    | some refused => some (Receipt.mk (.error refused) (observed.takeWhile (fun cut => !denied limits classLimit cut)))
    | none => (PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit im.base cfg pattern).bind
        (fun r => some (Receipt.mk (.ok r.result) observed))) = _ at returned
  cases status : observed.find? (denied limits classLimit) with
  | some refused => rw [status] at returned; cases returned
  | none =>
    rw [status] at returned
    cases result : PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit im.base cfg pattern with
    | none => rw [result] at returned; cases returned
    | some baseline =>
      rw [result] at returned
      change some (Receipt.mk (.ok baseline.result) observed) = some (Receipt.mk (.ok out) trace) at returned
      have equal := Option.some.inj returned
      have outEq : baseline.result = out := Except.ok.inj (congrArg Receipt.output equal)
      have traceEq : observed = trace := congrArg Receipt.admitted equal
      rw [← outEq, ← traceEq]
      refine ⟨?_,fun cut present => Bool.eq_false_iff.mpr (List.find?_eq_none.mp status cut present)⟩
      have projected := congrArg (fun r : Option RecursiveCleanup.ParsedRun =>
        (r.map RecursiveCleanup.ParsedRun.result).map ParserCleanup.Result.output) result
      rw [Option.map_map, PublicMatchExecution.parse_exact c.base.base.recursiveChecked c.base.base.parserChecked im.base,
        CharsetMatch.parse_exact _ _ _ width] at projected
      exact (Option.some.inj projected).symm

/-- The receipt reports the chronological prefix that preceded the
refusal across cursor, recursive parser and class sites. -/
theorem run_first_refusal (c : Certificate files) (limits : ParserAllocation.Site → Nat)
    (classLimit : Nat) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) (refused : Cut) (admitted : List Cut)
    (returned : run c limits classLimit cfg pattern = some ⟨.error refused,admitted⟩) :
    let im := classImage c
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
    let observed := cuts s (grammar c.base.base.recursive im MatchRelB2MirEndpoint.defaultAddress cfg.policy s)
    ∃ after, observed = admitted ++ refused :: after ∧ denied limits classLimit refused = true ∧
      ∀ prior ∈ admitted, denied limits classLimit prior = false := by
  dsimp only
  unfold run at returned
  rw [dite_eq_left width] at returned
  let im := classImage c
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
  let observed := cuts s (grammar c.base.base.recursive im MatchRelB2MirEndpoint.defaultAddress cfg.policy s)
  let fails := denied limits classLimit
  change (match observed.find? fails with
    | some cut => some (Receipt.mk (.error cut) (observed.takeWhile (fun req => !fails req)))
    | none => (PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit im.base cfg pattern).bind
        (fun r => some (Receipt.mk (.ok r.result) observed))) = _ at returned
  cases status : observed.find? fails with
  | some cut =>
    rw [status] at returned
    have eq := Option.some.inj returned
    have cutEq : cut = refused := Except.error.inj (congrArg Receipt.output eq)
    have prefixEq : observed.takeWhile (fun req => !fails req) = admitted := congrArg Receipt.admitted eq
    obtain ⟨after,split,denial,prior⟩ := first_denied_split.mp status
    exact ⟨after,by simpa only [prefixEq,cutEq] using split,cutEq ▸ denial,prefixEq ▸ prior⟩
  | none =>
    rw [status] at returned
    cases result : PublicMatchExecution.parse c.base.base.recursive c.base.base.parserExit im.base cfg pattern with
    | none => rw [result] at returned; cases returned
    | some baseline => rw [result] at returned; cases returned

end RegexRel.SourceMatch.Trust.ParserClassAllocation
