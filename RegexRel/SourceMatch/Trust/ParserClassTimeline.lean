module

public import RegexRel.SourceMatch.Trust.ParserClassAllocation
public import RegexRel.SourceMatch.Trust.ClassPublicationTimeline

/-! Attach publication and live union charges to reached class calls in
the checked recursive parser. The outer chronology retains cursor,
concat, alternation, and repeat requests in their existing units. The
bracket subtrace is in bytes of simultaneously live interval blocks. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ParserClassTimeline

open RecursiveCleanup (Run Layer)
open MatchRelB2MirEndpoint (Address defaultAddress)
open MatchRelG3RawNfa (NativeConfig)
open RegexSourceLanguage (Policy)
open RustParserRecursive (Parsed)

structure Certificate (files : PublicPin.Files) where
  base : ParserClassAllocation.Certificate files
  publication : ClassPublicationTimeline.decode
    (PublicMatchExecution.ImageText base.base.base.charset) = true

def attach (base : ParserClassAllocation.Certificate files) : Option (Certificate files) :=
  if ok : ClassPublicationTimeline.decode (PublicMatchExecution.ImageText base.base.base.charset) = true
    then some ⟨base,ok⟩ else none

def certify (files : PublicPin.Files) : Option (Certificate files) :=
  (ParserClassAllocation.certify files).bind attach

/-- The instrumentation token identifies the scalar cursor at a reached
class call. It reuses the inherited event writer so its ordering under
group returns and error unwinding is preserved. The token has no drop or
capacity meaning and is consumed when the chronological cuts are built. -/
def classCall (cursor : Nat) : RecursiveCleanup.Event := ⟨.pop,16,⟨.classPublished,cursor⟩⟩

def atom (p : RecursiveCleanup.Program) (im : ClassAllocation.Image mir)
    (a : Address) (policy : Policy) (s : ClassRoute.Ready) (alt : Nat → Run Parsed) (i : Nat) :
    Run Parsed :=
  let cur := im.base.base.norm.classes.sh.esc.cls.cursor
  let parser := cur.lexical.parser.base.atom
  let ordinary := ClassCleanup.atom p im.base a policy s alt i
  match CursorRoute.bump cur.program {s.state with pos := i} with
  | some ⟨some e,_,_⟩ =>
    if Parser.branchTarget parser.initial "0" = some 5 ∧ parser.select.target e.character = 16
    then ordinary.prepend [classCall i]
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
      (ParserClassAllocation.grammar RecursiveCleanup.canonical im a policy s).output := by
  unfold grammar ParserClassAllocation.grammar
  rw [(layer_output im a policy s _).2.2.2,(ParserClassAllocation.layer_output im a policy s _).2.2.2]

inductive Cut where
  | parser (cut : ParserAllocation.Cut)
  | union (cursor block slots simultaneousBytes : Nat)
  | close (cursor : Nat) (cut : ClassPublicationTimeline.Cut)
  | unusableOperand (cursor : Nat)
  deriving DecidableEq, Repr

def unionCut (cursor : Nat) (f : ClassUnionBudget.Frame) : Cut :=
  .union cursor f.request.classBlock f.request.slots f.liveBytes

def classCuts (receipt : ClassPublicationTimeline.Receipt) (cursor : Nat) : List Cut :=
  receipt.union.meter.accepted.map (unionCut cursor) ++
    match receipt.output with
    | .error (.union (.overlap frame)) => [unionCut cursor frame]
    | .error (.union _) => [.unusableOperand cursor]
    | _ => receipt.closing.map (.close cursor)

def eventCuts (im : ClassAllocation.Image mir) (a : Address) (policy : Policy)
    (s : ClassRoute.Ready) (classBytes : Nat) (event : RecursiveCleanup.Event) : List Cut :=
  match event with
  | ⟨.pop,16,⟨.classPublished,i⟩⟩ =>
    classCuts (ClassPublicationTimeline.run im a policy classBytes s i) i
  | _ => ((ParserAllocation.cutOf event).map .parser).toList

def cuts (im : ClassAllocation.Image mir) (cfg : NativeConfig) (s : ClassRoute.Ready)
    (classBytes : Nat) (traced : Run Parsed) : List Cut :=
  .parser ⟨.cursorCollect,s.state.entries.length⟩ ::
    traced.events.flatMap (eventCuts im defaultAddress cfg.policy s classBytes)

def finish (exit : ParserCleanup.Program) (im : ClassAllocation.Image mir)
    (s : ClassRoute.Ready) (parsed : ParserSites.Result Parsed) :
    Option (ParserCleanup.Result Parsed) := do
  let sh := im.base.base.norm.classes.sh
  let root ← RecursiveCleanup.finish exit sh s (RecursiveCleanup.recursiveOutput parsed)
  match root.output with
  | .ok _ => return root
  | .error e =>
    let hinted ← Parser.defaulted sh.esc.cls.cursor.lexical.parser.base.parser e
    return {root with output := .error hinted}

theorem finish_exact (p : RecursiveCleanup.Program) (exit : ParserCleanup.Program)
    (im : ClassAllocation.Image mir) (checked : RecursiveCleanup.decode mir = some p)
    (cfg : NativeConfig) (pattern : String) (width : pattern.utf8ByteSize < 2^64) :
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
    finish exit im s (grammar p im defaultAddress cfg.policy s).output =
      (PublicMatchExecution.parse p exit im.base cfg pattern).map RecursiveCleanup.ParsedRun.result := by
  have h := (RecursiveCleanup.decode_exact checked).2.1
  subst p
  simp only [PublicMatchExecution.parse,dite_eq_left width]
  rw [grammar_output,ParserClassAllocation.grammar_output,ParserAllocation.grammar_output]
  unfold finish
  let sh := im.base.base.norm.classes.sh
  let s := ClassRoute.boot sh.esc.cls pattern width
  cases root : RecursiveCleanup.finish exit sh s
      (RecursiveCleanup.recursiveOutput
        (ClassCleanup.grammar RecursiveCleanup.canonical im.base defaultAddress cfg.policy s).output) with
  | none =>
    dsimp [sh,s] at root
    simp [root,Bind.bind]
  | some result =>
    dsimp [sh,s] at root
    cases outcome : result.output with
    | ok tree => simp [root,Bind.bind,Pure.pure,outcome]
    | error fault => simp [root,Bind.bind,Pure.pure,outcome,Option.map_bind]

def denied (limits : ParserAllocation.Site → Nat) (classBytes : Nat) : Cut → Bool
  | .parser cut => limits cut.site < cut.slots
  | .union _ _ _ simultaneous => classBytes < simultaneous
  | .close _ cut => classBytes < cut.bytes
  | .unusableOperand _ => true

structure Receipt where
  output : Except Cut (ParserCleanup.Result Parsed)
  admitted : List Cut

def run (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (cfg : NativeConfig) (pattern : String) : Option Receipt := do
  if width : pattern.utf8ByteSize < 2^64 then
    let root := c.base.base.base
    let im := ParserClassAllocation.classImage c.base
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
    let traced := grammar root.recursive im defaultAddress cfg.policy s
    let trace := cuts im cfg s classBytes traced
    let fails := denied limits classBytes
    match trace.find? fails with
    | some refused => return ⟨.error refused,trace.takeWhile (fun cut => !fails cut)⟩
    | none =>
      let out ← finish root.parserExit im s traced.output
      return ⟨.ok out,trace⟩
  else none

/-- Admission exposes the identical checked parser result, including source
faults and the complete recursive expression with native byte spans. -/
theorem run_source (c : Certificate files) (limits : ParserAllocation.Site → Nat)
    (classBytes : Nat) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) (out : ParserCleanup.Result Parsed) (trace : List Cut)
    (returned : run c limits classBytes cfg pattern = some ⟨.ok out,trace⟩) :
    out.output = Parse.run cfg pattern ∧ ∀ cut ∈ trace, denied limits classBytes cut = false := by
  unfold run at returned
  rw [dite_eq_left width] at returned
  let root := c.base.base.base
  let im := ParserClassAllocation.classImage c.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
  let traced := grammar root.recursive im defaultAddress cfg.policy s
  let observed := cuts im cfg s classBytes traced
  change (match observed.find? (denied limits classBytes) with
    | some refused => some (Receipt.mk (.error refused) (observed.takeWhile (fun cut => !denied limits classBytes cut)))
    | none => (finish root.parserExit im s traced.output).bind
        (fun out => some (Receipt.mk (.ok out) observed))) = _ at returned
  rw [finish_exact root.recursive root.parserExit im root.recursiveChecked cfg pattern width] at returned
  cases status : observed.find? (denied limits classBytes) with
  | some refused => rw [status] at returned; cases returned
  | none =>
    rw [status] at returned
    cases result : PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern with
    | none => rw [result] at returned; cases returned
    | some baseline =>
      rw [result,Option.map_some] at returned
      change some (Receipt.mk (.ok baseline.result) observed) = some (Receipt.mk (.ok out) trace) at returned
      have equal := Option.some.inj returned
      have outEq : baseline.result = out := Except.ok.inj (congrArg Receipt.output equal)
      have traceEq : observed = trace := congrArg Receipt.admitted equal
      rw [← outEq, ← traceEq]
      refine ⟨?_,fun cut present => Bool.eq_false_iff.mpr (List.find?_eq_none.mp status cut present)⟩
      have projected := congrArg (fun r : Option RecursiveCleanup.ParsedRun =>
        (r.map RecursiveCleanup.ParsedRun.result).map ParserCleanup.Result.output) result
      rw [Option.map_map, PublicMatchExecution.parse_exact root.recursiveChecked root.parserChecked im.base,
        CharsetMatch.parse_exact _ _ _ width] at projected
      exact (Option.some.inj projected).symm

private theorem first_refused {fails : Cut → Bool} {trace : List Cut} {cut : Cut}
    (found : trace.find? fails = some cut) :
    ∃ after, trace = trace.takeWhile (fun req => !fails req) ++ cut :: after ∧
      fails cut = true ∧ ∀ prior ∈ trace.takeWhile (fun req => !fails req), fails prior = false := by
  obtain ⟨refused,before,after,split,passed⟩ := List.find?_eq_some_iff_append.mp found
  have taken : trace.takeWhile (fun req => !fails req) = before := by
    rw [split]
    clear found split
    induction before with
    | nil => simp [refused]
    | cons initial tail ih =>
      have ok := passed initial List.mem_cons_self
      have tailOk := fun req mem => passed req (List.mem_cons_of_mem _ mem)
      simp [ok,ih tailOk]
  exact ⟨after,by rw [taken,split],refused,by simpa [taken] using passed⟩

theorem run_first_refusal (c : Certificate files) (limits : ParserAllocation.Site → Nat)
    (classBytes : Nat) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) (refused : Cut) (admitted : List Cut)
    (returned : run c limits classBytes cfg pattern = some ⟨.error refused,admitted⟩) :
    let root := c.base.base.base
    let im := ParserClassAllocation.classImage c.base
    let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
    let traced := grammar root.recursive im defaultAddress cfg.policy s
    ∃ after, cuts im cfg s classBytes traced = admitted ++ refused :: after ∧
      denied limits classBytes refused = true ∧ ∀ prior ∈ admitted, denied limits classBytes prior = false := by
  dsimp only
  unfold run at returned
  rw [dite_eq_left width] at returned
  let root := c.base.base.base
  let im := ParserClassAllocation.classImage c.base
  let s := ClassRoute.boot im.base.base.norm.classes.sh.esc.cls pattern width
  let traced := grammar root.recursive im defaultAddress cfg.policy s
  let observed := cuts im cfg s classBytes traced
  let fails := denied limits classBytes
  change (match observed.find? fails with
    | some cut => some (Receipt.mk (.error cut) (observed.takeWhile (fun req => !fails req)))
    | none => (finish root.parserExit im s traced.output).bind
        (fun out => some (Receipt.mk (.ok out) observed))) = _ at returned
  rw [finish_exact root.recursive root.parserExit im root.recursiveChecked cfg pattern width] at returned
  cases status : observed.find? fails with
  | some cut =>
    rw [status] at returned
    have eq := Option.some.inj returned
    have cutEq : cut = refused := Except.error.inj (congrArg Receipt.output eq)
    have priorEq : observed.takeWhile (fun req => !fails req) = admitted := congrArg Receipt.admitted eq
    obtain ⟨after,split,denial,prior⟩ := first_refused status
    exact ⟨after,by simpa only [priorEq,cutEq] using split,cutEq ▸ denial,priorEq ▸ prior⟩
  | none =>
    rw [status] at returned
    cases result : PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern with
    | none => rw [result] at returned; cases returned
    | some baseline => rw [result] at returned; cases returned

def compiler (c : Certificate files) : Compiler.Program :=
  c.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compiler

def prepare (c : Certificate files) (limits : ParserAllocation.Site → Nat) (classBytes : Nat)
    (resources : RustNfaArena.Resources) (cfg : NativeConfig) (pattern : String) :
    Option (Except Cut MatchPipeline.Prepared × List Cut) := do
  let receipt ← run c limits classBytes cfg pattern
  match receipt.output with
  | .error refused => return (.error refused,receipt.admitted)
  | .ok out =>
    match out.output with
    | .error fault => return (.ok (.error fault),receipt.admitted)
    | .ok tree =>
      let graph ← Compiler.fromExpr (compiler c) resources (RustParserAnchors.eraseAnchors tree.expr)
      return (.ok (.ok (tree,graph)),receipt.admitted)

/-- Any admitted recursive tree feeds its own exact checked graph, with
the plan counts and state closure of the pinned compiler. A parser budget
fault suppresses compilation, while the checked grammar result selects the
diagnostic or graph branch of the caller. -/
theorem prepare_compiles (c : Certificate files) (limits : ParserAllocation.Site → Nat)
    (classBytes : Nat) (rs : RustNfaArena.Resources) (cfg : NativeConfig) (pattern : String)
    (width : pattern.utf8ByteSize < 2^64) (out : ParserCleanup.Result Parsed) (trace : List Cut)
    (tree : Parsed) (returned : run c limits classBytes cfg pattern = some ⟨.ok out,trace⟩)
    (success : out.output = .ok tree)
    (admissible : RustNfaCompile.SourceAdmissible rs.wordMax (RustParserAnchors.eraseAnchors tree.expr))
    (envelope : RustNfaCompile.BuildEnvelope rs [] (RustParserAnchors.eraseAnchors tree.expr)) :
    ∃ graph,
      prepare c limits classBytes rs cfg pattern = some (.ok (.ok (tree,graph)),trace) ∧
      Parse.run cfg pattern = .ok tree ∧
      ∃ wf : RustNfaArena.NfaWF rs graph,
        graph.states.length = RustNfaCompile.stateCost rs.wordMax (RustParserAnchors.eraseAnchors tree.expr) ∧
        RustNfaArena.edgeCount graph.states =
          RustNfaCompile.edgeCost rs.wordMax (RustParserAnchors.eraseAnchors tree.expr) ∧
        ∀ word, (RustNfaArena.interpret graph wf).Accepts word ↔
          word ∈ (RustParserAnchors.eraseAnchors tree.expr).denote := by
  have decoded := c.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded
  obtain ⟨graph,built,wf,states,edges,language⟩ := Compiler.from_expr_contract decoded rs
    (RustParserAnchors.eraseAnchors tree.expr) admissible envelope
  have source := (run_source c limits classBytes cfg pattern width out trace returned).1
  exact ⟨graph,by simp [prepare,returned,success,compiler,built,Bind.bind,Pure.pure],source.symm.trans success,
    wf,states,edges,language⟩

end RegexRel.SourceMatch.Trust.ParserClassTimeline
