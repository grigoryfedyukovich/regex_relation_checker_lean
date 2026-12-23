module

public import RegexRel.SourceMatch.Trust.MaterializedMatch
public import RegexRel.SourceMatch.Trust.ReservedLabel

/-! Meter the builder and prepared receiver under one payload allowance.
The retained grammar value is carried into both charges. Parser allocation
cuts keep their existing site and class limits. The checked analyzer drops
the same prepared receiver borrowed by the worker and witness replay. -/

set_option maxRecDepth 4096

@[expose] public section
namespace RegexRel.SourceMatch.Trust.BudgetedMatch

open MatchRelG3RawNfa (NativeConfig)
open RustNfaArena (Resources)
open PackedArena (Graph)
open RustParserRecursive (Parsed)
open MeteredLabelMatch (Certificate)
open MaterializedLabel (Receiver)
open Resource.FrontendLifetime
open MatchRelG3Lift (Wire Out)
open MatchRelA4ValidateDecode (Error)
open PublicMatchExecution (Result Analysis)

structure Limits where
  parser : ParserAllocation.Site → Nat
  classBytes : Nat
  heap : Nat
  services : Nat
  layout : ReservedLabel.Layout

inductive Refusal where
  | parser (cut : ParserClassTimeline.Cut)
  | arenaLayout
  | arenaBytes (required : Nat)
  | intervalBytes (required : Nat)
  deriving DecidableEq, Repr

/-- Arena cuts include the retained grammar value and service reserve.
Receiver cuts additionally account for both forms of the published graph. -/
inductive Cut where
  | build (bytes : Nat)
  | receiver (bytes : Nat)
  deriving DecidableEq, Repr

def Cut.bytes : Cut → Nat
  | .build n | .receiver n => n

structure Inner where
  output : Except Refusal Result
  arena : List Cut

structure Receipt extends Inner where
  parser : List ParserClassTimeline.Cut

def retained (limits : Limits) (cfg : NativeConfig) (pattern : String) : Nat :=
  limits.services + (Grammar.measure cfg.policy pattern).retained

def buildBytes (limits : Limits) (cfg : NativeConfig) (rs : Resources) (pattern : String)
    (tree : Parsed) : Nat :=
  retained limits cfg pattern + Build.peakBytes rs tree

def buildFits (limits : Limits) (cfg : NativeConfig) (rs : Resources) (pattern : String)
    (tree : Parsed) : Bool :=
  let kept := retained limits cfg pattern
  decide (limits.heap < 2^63 ∧ kept ≤ limits.heap ∧
    Build.peakBytes rs tree ≤ limits.heap - kept)

theorem build_fits_iff (limits : Limits) (cfg : NativeConfig) (rs : Resources)
    (pattern : String) (tree : Parsed) :
    buildFits limits cfg rs pattern tree = true ↔
      limits.heap < 2^63 ∧ buildBytes limits cfg rs pattern tree ≤ limits.heap := by
  simp only [buildFits, buildBytes, decide_eq_true_eq]
  omega

def finishReceiver (p : MatchCleanup.Program) (tree : Parsed) (receiver : Receiver)
    (report : MatchReport.Record) (validation : Except Error Unit) : Wire :=
  MatchCleanup.cleanup p ⟨some tree,some receiver,some (.inl report : Out),[]⟩
    (validation.mapError MatchRelG3Lift.internal)

theorem finish_receiver_exact (c : LabelPublicMatch.Certificate files) (tree : Parsed)
    (receiver : Receiver) (report : MatchReport.Record) (validation : Except Error Unit) :
    finishReceiver c.base.base.analyzerExit tree receiver report validation =
      ArrayPublicMatch.finish c.base.base.analyzerExit tree receiver.graph report validation := by
  rw [(MatchCleanup.admitted c.base.base.analyzerChecked).2]
  cases validation with
  | ok u => cases u; rfl
  | error e => rfl

theorem receiver_release (tree : Parsed) (r : Receiver) (report : Out) :
    let frame : MatchCleanup.Frame Parsed Receiver Out := ⟨some tree,some r,some report,[]⟩
    frame.release MatchCleanup.canonical.passedGraph 31 =
      some {frame with graph := none, released := [.graph]} ∧
    (frame.release MatchCleanup.canonical.passedGraph 31 >>= fun gone =>
      gone.release MatchCleanup.canonical.passedGraph 31) = none ∧
    frame.release MatchCleanup.canonical.rejectedGraph 33 =
      some {frame with graph := none, released := [.graph]} ∧
    (frame.release MatchCleanup.canonical.rejectedGraph 33 >>= fun gone =>
      gone.release MatchCleanup.canonical.rejectedGraph 33) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def runTree (limits : Limits) (rs : Resources) (cfg : NativeConfig)
    (pattern : String) (tree : Parsed) (drops : List (Nat × Nat)) (events : List RecursiveCleanup.Event)
    (build : Unit → Option Graph) (analyze : Receiver → Option Analysis)
    (close : Receiver → Analysis → Wire) : Option Inner := do
  if !ArenaPlan.space rs tree then return ⟨.error .arenaLayout,[]⟩
  let construction := buildBytes limits cfg rs pattern tree
  if !buildFits limits cfg rs pattern tree then return ⟨.error (.arenaBytes construction),[]⟩
  let graph ← build ()
  let previously := retained limits cfg pattern
  match ReservedLabel.prepare limits.layout previously limits.heap graph with
  | none =>
    return ⟨.error (.intervalBytes (ReservedLabel.live limits.layout previously graph)),
      [.build construction]⟩
  | some receiver =>
    let receiverBytes := ReservedLabel.live limits.layout previously graph
    let a ← analyze receiver
    let output ← close receiver a
    return ⟨.ok ⟨output,drops,events,some a⟩,[.build construction,.receiver receiverBytes]⟩

def matchTree (c : LabelPublicMatch.Certificate files) (limits : Limits) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) (tree : Parsed)
    (drops : List (Nat × Nat)) (events : List RecursiveCleanup.Event) : Option Inner :=
  runTree limits rs cfg pattern tree drops events
    (fun _ => ArrayPublicMatch.build c.base rs tree)
    (fun receiver => MaterializedMatch.analyze c rs time cfg receiver input)
    (fun receiver a => finishReceiver c.base.base.analyzerExit tree receiver a.report a.validation)

def finish (c : Certificate files) (limits : Limits) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) (state : ClassRoute.Ready)
    (parsed : RecursiveCleanup.Run Parsed) : Option Inner := do
  let root := c.parser.base.base.base
  let im := ParserClassAllocation.classImage c.parser.base
  let prepared ← ParserClassTimeline.finish root.parserExit im state parsed.output
  let original ← PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern
  match prepared.output with
  | .error e =>
    let output ← MatchRoute.finish time cfg pattern input (.error e)
    return ⟨.ok ⟨output,prepared.drops,original.events,none⟩,[]⟩
  | .ok tree => matchTree c.matcher limits rs time cfg pattern input tree prepared.drops original.events

def run (c : Certificate files) (limits : Limits) (rs : Resources) (time : Public.Time)
    (cfg : NativeConfig) (pattern input : String) : Option Receipt := do
  if width : pattern.utf8ByteSize < 2^64 then
    let state := MeteredLabelMatch.cursor c pattern width
    let parsed := MeteredLabelMatch.grammar c cfg state
    let trace := MeteredLabelMatch.requests c cfg state limits.classBytes parsed
    let denied := ParserClassTimeline.denied limits.parser limits.classBytes
    match trace.find? denied with
    | some refused => return ⟨⟨.error (.parser refused),[]⟩,trace.takeWhile (fun cut => !denied cut)⟩
    | none =>
      let result ← finish c limits rs time cfg pattern input state parsed
      return ⟨result,trace⟩
  else none

private theorem run_tree_returned (limits : Limits) (rs : Resources)
    (cfg : NativeConfig) (pattern : String) (tree : Parsed) (drops : List (Nat × Nat))
    (events : List RecursiveCleanup.Event) (build : Unit → Option Graph)
    (analyze : Receiver → Option Analysis) (close : Receiver → Analysis → Wire)
    {result : Result} {cuts : List Cut}
    (returned : runTree limits rs cfg pattern tree drops events build analyze close =
      some ⟨.ok result,cuts⟩) :
    ∃ graph : Graph, ArenaPlan.space rs tree = true ∧ build () = some graph ∧
      (do let a ← analyze (MaterializedLabel.prepare graph)
          let output ← close (MaterializedLabel.prepare graph) a
          pure ⟨output,drops,events,some a⟩) = some result ∧
      cuts = [.build (buildBytes limits cfg rs pattern tree),
        .receiver (ReservedLabel.live limits.layout (retained limits cfg pattern) graph)] ∧
      limits.heap < 2^63 := by
  unfold runTree at returned
  by_cases room : ArenaPlan.space rs tree = true
  · simp only [room,Bool.not_true,Bool.false_eq_true,↓reduceIte] at returned
    by_cases fits : buildFits limits cfg rs pattern tree = true
    · simp only [fits,Bool.not_true,Bool.false_eq_true,↓reduceIte] at returned
      obtain ⟨graph,built,returned⟩ := Option.bind_eq_some_iff.mp returned
      cases ready : ReservedLabel.prepare limits.layout (retained limits cfg pattern) limits.heap graph with
      | none =>
        rw [ready] at returned
        cases returned
      | some receiver =>
        obtain ⟨width,_,rfl⟩ := (ReservedLabel.prepare_exact ..).mp ready
        simp only [ready] at returned
        obtain ⟨a,worked,returned⟩ := Option.bind_eq_some_iff.mp returned
        obtain ⟨wire,cleaned,equal⟩ := Option.bind_eq_some_iff.mp returned
        have same := Option.some.inj equal
        have out := Except.ok.inj (congrArg Inner.output same)
        have trace : cuts = [.build (buildBytes limits cfg rs pattern tree),
            .receiver (ReservedLabel.live limits.layout (retained limits cfg pattern) graph)] :=
          (congrArg Inner.arena same).symm
        refine ⟨graph,room,built,?_,trace,width⟩
        · simp only [Bind.bind,Pure.pure,worked,Option.bind_some,cleaned]
          exact congrArg some out
    · have failed := Bool.eq_false_iff.mpr fits
      simp only [failed,Bool.not_false,↓reduceIte] at returned
      cases returned
  · have failed := Bool.eq_false_iff.mpr room
    simp only [failed,Bool.not_false,↓reduceIte] at returned
    cases returned

theorem tree_returned (c : LabelPublicMatch.Certificate files) (limits : Limits)
    (rs : Resources) (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (tree : Parsed) (drops : List (Nat × Nat)) (events : List RecursiveCleanup.Event)
    {result : Result} {cuts : List Cut}
    (returned : matchTree c limits rs time cfg pattern input tree drops events = some ⟨.ok result,cuts⟩) :
    ∃ graph : Graph, ArenaPlan.space rs tree = true ∧
      ArrayPublicMatch.build c.base rs tree = some graph ∧
      (do let a ← MaterializedMatch.analyze c rs time cfg (MaterializedLabel.prepare graph) input
          let output ← ArrayPublicMatch.finish c.base.base.analyzerExit tree graph a.report a.validation
          pure ⟨output,drops,events,some a⟩) = some result ∧
      cuts = [.build (buildBytes limits cfg rs pattern tree),
        .receiver (ReservedLabel.live limits.layout (retained limits cfg pattern) graph)] ∧
      limits.heap < 2^63 := by
  obtain ⟨g,room,built,out,trace,width⟩ :=
    run_tree_returned limits rs cfg pattern tree drops events
      (fun _ => ArrayPublicMatch.build c.base rs tree)
      (fun r => MaterializedMatch.analyze c rs time cfg r input)
      (fun r a => finishReceiver c.base.base.analyzerExit tree r a.report a.validation) returned
  refine ⟨g,room,built,?_,trace,width⟩
  simp only [finish_receiver_exact, show (MaterializedLabel.prepare g).graph = g from rfl] at out
  exact out

theorem finish_returned (c : Certificate files) (limits : Limits) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String) (state : ClassRoute.Ready)
    (parsed : RecursiveCleanup.Run Parsed) {result : Result} {cuts : List Cut}
    (returned : finish c limits rs time cfg pattern input state parsed = some ⟨.ok result,cuts⟩) :
    MaterializedMatch.finish c rs time cfg pattern input state parsed = some result := by
  unfold finish at returned
  unfold MaterializedMatch.finish
  dsimp only at returned ⊢
  obtain ⟨prepared,preparation,returned⟩ := Option.bind_eq_some_iff.mp returned
  simp only [preparation,Bind.bind,Option.bind_some]
  obtain ⟨original,parser,returned⟩ := Option.bind_eq_some_iff.mp returned
  simp only [parser,Option.bind_some]
  cases parsedResult : prepared.output with
  | error error =>
    dsimp only at returned ⊢
    simp only [parsedResult] at returned ⊢
    obtain ⟨out,diagnostic,equal⟩ := Option.bind_eq_some_iff.mp returned
    have same := Option.some.inj equal
    have output := Except.ok.inj (congrArg Inner.output same)
    have trace : [] = cuts := congrArg Inner.arena same
    subst cuts
    simp only [diagnostic,Option.bind_some,Pure.pure]
    exact congrArg some output
  | ok tree =>
    dsimp only at returned ⊢
    simp only [parsedResult] at returned ⊢
    obtain ⟨graph,_,built,analyzed,_,_⟩ :=
      tree_returned c.matcher limits rs time cfg pattern input tree prepared.drops original.events returned
    simp only [built,Option.bind_some]
    exact analyzed

theorem returned (c : Certificate files) (limits : Limits) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (width : pattern.utf8ByteSize < 2^64)
    {result : Result} {parserCuts : List ParserClassTimeline.Cut} {arenaCuts : List Cut}
    (ok : run c limits rs time cfg pattern input = some ⟨⟨.ok result,arenaCuts⟩,parserCuts⟩) :
    MaterializedMatch.run c limits.parser limits.classBytes rs time cfg pattern input =
      some ⟨.ok result,parserCuts⟩ := by
  rw [run,dite_eq_left width] at ok
  rw [MaterializedMatch.run,dite_eq_left width]
  dsimp only at ok ⊢
  split at ok
  · cases congrArg (fun (r : Receipt) => r.output) (Option.some.inj ok)
  · rename_i absent
    rw [absent]
    obtain ⟨inner,ran,equal⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj equal
    rw [finish_returned c limits rs time cfg pattern input _ _ ran]
    rfl

/-- Successful runtime admission supplies the arena part of the public
domain from the actual parsed tree. -/
theorem source_room (c : Certificate files) (limits : Limits) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (width : pattern.utf8ByteSize < 2^64)
    {result : Result} {parserCuts : List ParserClassTimeline.Cut} {arenaCuts : List Cut}
    (ok : run c limits rs time cfg pattern input = some ⟨⟨.ok result,arenaCuts⟩,parserCuts⟩) :
    ∀ tree, ParserSites.parse cfg.policy pattern = .ok tree → Build.Space rs tree := by
  intro tree source
  rw [run,dite_eq_left width] at ok
  dsimp only at ok
  split at ok
  · cases congrArg (fun (r : Receipt) => r.output) (Option.some.inj ok)
  · obtain ⟨inner,ran,equal⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj equal
    unfold finish at ran
    obtain ⟨prepared,preparation,ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨original,parsed,ran⟩ := Option.bind_eq_some_iff.mp ran
    let root := c.parser.base.base.base
    let im := ParserClassAllocation.classImage c.parser.base
    have parserResult := ParserClassTimeline.finish_exact root.recursive root.parserExit
      im root.recursiveChecked cfg pattern width
    change ParserClassTimeline.finish root.parserExit im (MeteredLabelMatch.cursor c pattern width)
      (MeteredLabelMatch.grammar c cfg (MeteredLabelMatch.cursor c pattern width)).output =
        (PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern).map
          RecursiveCleanup.ParsedRun.result at parserResult
    change PublicMatchExecution.parse root.recursive root.parserExit im.base cfg pattern =
      some original at parsed
    rw [preparation,parsed,Option.map_some] at parserResult
    have independent := (PublicMatchExecution.parse_exact root.recursiveChecked root.parserChecked
      im.base cfg pattern).trans (CharsetMatch.parse_exact im.base.base cfg pattern width)
    rw [parsed,Option.map_some,Function.comp_apply, (Parse.run_ok ..).mpr source] at independent
    have decoded : prepared.output = .ok tree := by
      rw [Option.some.inj parserResult]
      exact Option.some.inj independent
    rw [decoded] at ran
    obtain ⟨_,room,_,_,_,_⟩ :=
      tree_returned c.matcher limits rs time cfg pattern input tree prepared.drops original.events ran
    exact ((ArenaPlan.space_iff ..).mp room).2

/-- The remaining public premises concern the platform and time source.
State and edge room come from the admitted runtime checks. -/
theorem complete (c : Certificate files) (limits : Limits) (rs : Resources)
    (time : Public.Time) (cfg : NativeConfig) (pattern input : String)
    (machine : rs.wordMax = MatchRelG3CliEndpoint.wordMax) (parser : Parse.Ready pattern)
    (subjectBytes : input.utf8ByteSize < 2^63)
    (capacity : 32 * max 4 (2 * min (max 1 cfg.cap.toNat) (input.length + 1)) < 2^63)
    (valid : time.Valid input.length)
    {result : Result} {parserCuts : List ParserClassTimeline.Cut} {arenaCuts : List Cut}
    (ok : run c limits rs time cfg pattern input = some ⟨⟨.ok result,arenaCuts⟩,parserCuts⟩) :
    Public.Result files.nfa rs time cfg pattern input (some result.output) := by
  have width := parser.bytes.trans_lt (by decide : MatchRelB2MirSafety.sliceLimit < 2^64)
  exact MaterializedMatch.complete c limits.parser limits.classBytes
    ⟨machine,parser,subjectBytes,capacity,valid,source_room c limits rs time cfg pattern input width ok⟩
    width (returned c limits rs time cfg pattern input width ok)

end RegexRel.SourceMatch.Trust.BudgetedMatch
