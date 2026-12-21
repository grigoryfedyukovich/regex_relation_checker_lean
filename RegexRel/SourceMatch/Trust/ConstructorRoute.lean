module

public import RegexRel.SourceMatch.Trust.CompileRoute
public import RegexRel.SourceMatch.Resource.ConstructionBudget

/-! Decode and execute the selected label constructors in the Thompson
compiler. Allocation and vector conversion are logical services. The
singleton is initialized only after the decoded interval and pointer
tests succeed. The representative address models the bits tested by
each call. Physical freshness, layout, allocation and destructor
completion remain service contracts. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.ConstructorRoute

open SourceMatch.Artifact (rows)
open RustAstAdapter (CheckedSet Expr)
open RustNfaArena (Nfa Arena Resources checkArena checkNfa checkNfa_iff)
open RustNfaBuilderPrimitives (allocate)
open RustNfaBuilderLists (Builder)
open RustNfaBackend (Compiled)
open RustParserRecursive (Parsed)
open RustSearchMachine (ProductQuery)
open RustNfaBuilderAtoms (literalLabel)
open MatchRelA3Charset (WordSource Fault IntervalProgram intervalBox scalarWord)
open MatchRelG3RawNfa (NativeConfig)
open RegexAbsenceCertificate (Prepared)
open SourceRelation (FrontendFailure frontendFailure)
open SourceMatch.Resource

structure Program where
  compareLeft : WordSource
  compareRight : WordSource
  branch : Compiler.Branch
  interval : IntervalProgram
  singletonStart : WordSource
  singletonEnd : WordSource
  singletonReturn : Nat
  cloneIntervals : Bool
  deriving DecidableEq

def canonical : Program := ⟨.first,.second,⟨[(0,1)],2⟩,
  ⟨.first,.second⟩,.first,.first,2,true⟩

def exceptBlocks (sites : Compiler.Sites) (ids : List Nat) : Compiler.Sites :=
  {sites with fixed := sites.fixed.filter (fun b => !(ids.contains b.id))}

def port (a b text : String) : Option WordSource := do
  if text == a then return .first
  if text == b then return .second
  let digits ← Compiler.dropOpening "const " text
  let [digits, ""] := digits.splitOn "_u32" | none
  let n ← digits.toNat?
  if n < 2^32 then some (.fixedEndpoint (UInt32.ofNat n)) else none

def decodeCandidate (mir : String) : Option Program := do
  let image := rows mir
  let interval ← (exceptBlocks Compiler.intervalSites [0,2]).capture image
  let singleton ← (exceptBlocks Compiler.singletonSites [1]).capture image
  let _ ← Compiler.cloneSetSites.capture image
  let [comparison, switch, ""] := (← Compiler.blockAt interval 0).splitOn "\n" | none
  let operands ← Compiler.dropOpening "        _3 = Le(" comparison
  let [left, tail] := operands.splitOn ", " | none
  let [right, ""] := tail.splitOn ");" | none
  let arms ← Compiler.dropOpening "        switchInt(move _3) -> [" switch
  let [explicit, fallback] := arms.splitOn ", otherwise: bb" | none
  let [otherwise, ""] := fallback.splitOn "];" | none
  let branch : Compiler.Branch := ⟨← (explicit.splitOn ", ").mapM Compiler.decodeEdge,← otherwise.toNat?⟩
  let record ← Compiler.dropOpening "        _0 = Interval { start: " (← Compiler.blockAt interval 2)
  let [lower, tail] := record.splitOn ", end: " | none
  let [upper, ""] := tail.splitOn " };\n        return;\n" | none
  let call ← Compiler.dropOpening "        _5 = Interval::new(" (← Compiler.blockAt singleton 1)
  let [args, exit] := call.splitOn ") -> [return: bb" | none
  let [first, last] := args.splitOn ", " | none
  let exit ← CompileRoute.callReturn exit
  return ⟨← port "copy _1" "copy _2" left,← port "copy _1" "copy _2" right,branch,
    ⟨← port "copy _1" "copy _2" lower,← port "copy _1" "copy _2" upper⟩,
    ← port "copy _2" "copy _2" first,← port "copy _2" "copy _2" last,exit,true⟩

def decode (mir : String) : Option Program := do
  let p ← decodeCandidate mir
  if p = canonical then some p else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  obtain ⟨q,_,result⟩ := Option.bind_eq_some_iff.mp ok
  split at result
  · rename_i e
    exact (Option.some.inj result).symm.trans e
  · contradiction

def runInterval (p : Program) (start stop : UInt32) : Except Fault Interval :=
  let ordered := decide (p.compareLeft.read start stop ≤ p.compareRight.read start stop)
  if p.branch.boolean ordered = 2 then
    .ok ⟨(p.interval.lower.read start stop).toNat,(p.interval.upper.read start stop).toNat⟩
  else .error .reversed

theorem interval_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (start stop : UInt32) :
    runInterval p start stop = MatchRelA3Charset.pinnedInterval.run start stop := by
  rw [admitted ok]
  by_cases ordered : start ≤ stop <;>
    simp [runInterval,canonical,WordSource.read,Compiler.Branch.boolean,Compiler.Branch.select,
      IntervalProgram.run,MatchRelA3Charset.pinnedInterval,ordered]

/-- The allocated one-element block is initialized in bb5 only after
the interval call, alignment test and null test. Returning a singleton
represents the box-to-vector move of that same initialized storage. -/
def singleton (p : Program) (memory : Option UInt64) (ch : Scalar) : Except Fault Interval := do
  let address ← match memory with
    | some v => .ok v
    | none => .error .allocation
  let word := scalarWord ch
  let interval ← runInterval p (p.singletonStart.read word word) (p.singletonEnd.read word word)
  if p.singletonReturn = 2 then
    let _ ← intervalBox.validate address
    return interval
  else throw .reversed

theorem singleton_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (memory : Option UInt64) (ch : Scalar) :
    (singleton p memory ch).map (fun i => [i]) =
      MatchRelA3Charset.pinnedSingleton.run MatchRelA3Charset.pinnedInterval intervalBox id memory ch ch := by
  have ctor := interval_exact ok (scalarWord ch) (scalarWord ch)
  rw [admitted ok] at ctor ⊢
  cases memory with
  | none => rfl
  | some v =>
    have eq := MatchRelA3Charset.pinned_interval_exact (scalarWord ch) (scalarWord ch)
      (UInt32.le_refl _)
    change ((runInterval canonical (scalarWord ch) (scalarWord ch) >>= fun i =>
      intervalBox.validate v >>= fun _ => Except.ok i).map (fun i => [i])) = _
    rw [ctor,eq]
    simp only [MatchRelA3Charset.VectorProgram.run,MatchRelA3Charset.pinnedSingleton,
      WordSource.read,Bind.bind,Except.bind,eq]
    cases intervalBox.validate v <;> rfl

def literal (p : Program) (memory : Option UInt64) (ch : Scalar) : Option CheckedSet := do
  let i ← (singleton p memory ch).toOption
  if valid : i.lo ≤ i.hi then
    return ⟨[i], by simp [RustIntervals.WellFormed,RustIntervals.Separated,valid]⟩
  else none

theorem literal_exact {mir : String} {p : Program} (ok : decode mir = some p)
    (box : SourceMatch.Build.Box) (ch : Scalar) :
    literal p (some box.address) ch = some (literalLabel ch) := by
  have exactRun := (singleton_exact ok (some box.address) ch).trans
    (MatchRelA3Charset.graph_literal_call ch box.address box.aligned box.nonnull)
  have single : singleton p (some box.address) ch = .ok ⟨ch.val,ch.val⟩ := by
    cases got : singleton p (some box.address) ch with
    | error => simp [got,Except.map] at exactRun
    | ok i =>
      have eq : [i] = [⟨ch.val,ch.val⟩] := Except.ok.inj (by simpa only [got,Except.map,literalLabel] using exactRun)
      exact congrArg Except.ok (List.cons.inj eq).1
  simp [literal,single,Except.toOption,Bind.bind,Option.bind,literalLabel,Pure.pure]

def clone (p : Program) (input : CheckedSet) : Option CheckedSet :=
  if p.cloneIntervals then
    let copied := input.val.map id
    some ⟨copied, by simpa [copied] using input.property⟩
  else none

theorem clone_exact {mir : String} {p : Program} (ok : decode mir = some p) (input : CheckedSet) :
    clone p input = some input := by
  simp [admitted ok,clone,canonical]

/-- Retain both states before allocating the label and transferring it.
A constructor fault takes no transition branch. -/
def atom (transfer : CompileRoute.Program) (rs : Resources) (arena : Arena)
    (make : Unit → Option CheckedSet) : Option Nfa := do
  let (entry,a) ← allocate rs arena
  let (exit,b) ← allocate rs a
  let label ← make ()
  let stored ← CompileRoute.transition transfer rs b entry exit label
  pure ⟨stored.arena,entry,exit⟩

theorem atom_exact (transfer : CompileRoute.Program) (rs : Resources) (arena : Arena)
    (make : Unit → Option CheckedSet) (label : CheckedSet) (made : make () = some label) :
    atom transfer rs arena make = CompileRoute.atom transfer rs arena label := by
  simp [atom,CompileRoute.atom,made,Bind.bind,Option.bind]

def node (p : Program) (transfer : CompileRoute.Program) (compiler : Compiler.Program)
    (box : SourceMatch.Build.Box) (recur : Builder) : Builder :=
  fun rs arena expr =>
    match compiler.dispatch.select (Compiler.exprTag expr), expr with
    | 6, .literal ch _ => atom transfer rs arena (fun _ => literal p (some box.address) ch)
    | 5, .charSet input _ => atom transfer rs arena (fun _ => clone p input)
    | _, _ => Compiler.buildNode compiler recur rs arena expr

theorem node_exact {mir : String} {p : Program} {compiler : Compiler.Program}
    (ok : decode mir = some p) (body : Compiler.decode mir = some compiler)
    (transfer : CompileRoute.Program) (box : SourceMatch.Build.Box) (recur : Builder) :
    node p transfer compiler box recur = CompileRoute.buildNode transfer compiler recur := by
  have pinned := Compiler.decoded_canonical body
  subst compiler
  funext rs arena expr
  have lit (ch : Scalar) := atom_exact transfer rs arena
    (fun _ => literal p (some box.address) ch) (literalLabel ch) (literal_exact ok box ch)
  have copied (input : CheckedSet) := atom_exact transfer rs arena (fun _ => clone p input) input
    (clone_exact ok input)
  cases expr <;> simp [node,CompileRoute.buildNode,Compiler.exprTag,
    Compiler.canonical,Compiler.Branch.select,lit,copied]

def build (p : Program) (transfer : CompileRoute.Program) (compiler : Compiler.Program)
    (box : SourceMatch.Build.Box) : Nat → Builder
  | 0, _, _, _ => none
  | fuel+1, rs, arena, expr =>
    if (RustNfaCompile.plan rs.wordMax expr).admitted = true ∧
      (RustNfaCompile.plan rs.wordMax expr).depth ≤ fuel + 1 ∧
      checkArena rs arena = true ∧ RustNfaCompile.BuildEnvelope rs arena expr
    then node p transfer compiler box (build p transfer compiler box fuel) rs arena expr
    else none

theorem build_exact {mir : String} {p : Program} {compiler : Compiler.Program}
    (ok : decode mir = some p) (body : Compiler.decode mir = some compiler)
    (transfer : CompileRoute.Program) (box : SourceMatch.Build.Box) :
    ∀ fuel, build p transfer compiler box fuel = CompileRoute.build transfer compiler fuel := by
  intro fuel
  induction fuel with
  | zero => rfl
  | succ n ih =>
    funext rs arena expr
    simp only [build,CompileRoute.build,ih,node_exact ok body]

def fromExpr (p : Program) (transfer : CompileRoute.Program) (compiler : Compiler.Program)
    (box : SourceMatch.Build.Box) (rs : Resources) (expr : Expr) : Option Nfa := do
  let f ← build p transfer compiler box (RustNfaCompile.plan rs.wordMax expr).depth rs [] expr
  pure ⟨f.states,compiler.entryField.pick f.start f.accept,compiler.exitField.pick f.start f.accept⟩

theorem from_expr_exact {mir : String} {p : Program} {compiler : Compiler.Program}
    (ok : decode mir = some p) (body : Compiler.decode mir = some compiler)
    (transfer : CompileRoute.Program) (box : SourceMatch.Build.Box) (rs : Resources) (expr : Expr) :
    fromExpr p transfer compiler box rs expr = CompileRoute.fromExpr transfer compiler rs expr := by
  simp only [fromExpr,CompileRoute.fromExpr,CompileRoute.buildFrom,build_exact ok body]

structure Image where
  program : Program
  transfer : CompileRoute.Program
  compiler : Compiler.Program

def load (mir : String) : Option Image := do
  let program ← decode mir
  let transfer ← CompileRoute.decode mir
  let compiler ← Compiler.decode mir
  pure ⟨program,transfer,compiler⟩

theorem load_parts {mir : String} {image : Image} (ready : load mir = some image) :
    decode mir = some image.program ∧ CompileRoute.decode mir = some image.transfer ∧
      Compiler.decode mir = some image.compiler := by
  obtain ⟨p,pin,next⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨t,transfer,continued⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨c,compiler,result⟩ := Option.bind_eq_some_iff.mp continued
  have eq : Image.mk p t c = image := Option.some.inj result
  cases eq
  exact ⟨pin,transfer,compiler⟩

def compileTree (image : Image) (rs : Resources) (tree : Parsed) : Option Compiled := do
  let graph ← fromExpr image.program image.transfer image.compiler SourceMatch.Build.witness rs tree.expr
  if valid : checkNfa rs graph = true then
    let proof := (checkNfa_iff rs graph).mp valid
    pure ⟨graph,⟨rs,rs.stateSlots,proof,proof.stateSlots⟩⟩
  else none

theorem compile_tree_exact {mir : String} {image : Image} (ready : load mir = some image)
    (rs : Resources) (tree : Parsed) :
    compileTree image rs tree = Preparation.compileTree image.compiler rs tree := by
  obtain ⟨p,t,c⟩ := load_parts ready
  simp only [compileTree,Preparation.compileTree,from_expr_exact p c,
    CompileRoute.from_expr_exact t c]

def preparedPair (image : Image) (kind : ProductQuery) (rl rr : Resources)
    (trees : Parsed × Parsed) : Option Prepared := do
  let first ← compileTree image rl trees.1
  let second ← compileTree image rr trees.2
  return ⟨.product kind first.nfa second.nfa,(first.side,second.side)⟩

def pair (mir : String) (cfg : NativeConfig) (kind : ProductQuery) (left right : String)
    (rl rr : Resources) : Option (Except FrontendFailure Prepared) := do
  let image ← load mir
  let parsed ← Preparation.parsePair mir cfg left right
  match parsed with
  | .error reason => pure (.error reason)
  | .ok trees => (preparedPair image kind rl rr trees).map Except.ok

theorem pair_exact {mir : String} {image : Image} (ready : load mir = some image)
    (cfg : NativeConfig) (kind : ProductQuery) (left right : String) (rl rr : Resources) :
    pair mir cfg kind left right rl rr = Preparation.pair mir cfg kind left right rl rr := by
  have compiler := (load_parts ready).2.2
  simp only [pair,Preparation.pair,ready,compiler,Bind.bind,Option.bind_some]
  cases Preparation.parsePair mir cfg left right with
  | none => rfl
  | some parsed =>
    cases parsed <;>
      simp [preparedPair,Preparation.buildPair,compile_tree_exact ready,Bind.bind,Option.bind]

theorem admitted_pair {mir : String} {image : Image} {parser : Parser.Program}
    (ready : load mir = some image) (parsed : Parser.decode mir = some parser)
    (cfg : NativeConfig) (kind : ProductQuery) (left right : String) (rl rr : Resources)
    (leftWidth : left.utf8ByteSize < 2^64) (rightWidth : right.utf8ByteSize < 2^64) :
    pair mir cfg kind left right rl rr =
      match SourceRelation.parsePair cfg left right with
      | .error failure => some (.error failure)
      | .ok trees => (SourceRelation.buildPair kind rl rr trees).map Except.ok :=
  (pair_exact ready cfg kind left right rl rr).trans
    (Preparation.pair_exact parsed (load_parts ready).2.2 cfg kind left right rl rr leftWidth rightWidth)

/-- The selected call operands and the graph produced by executing
them agree with the allocation cuts derived from the construction trace. -/
theorem charged_cuts {mir : String} {image : Image}
    {fees : SourceRelation.Checked.OutputStorage.Fees} {cfg : NativeConfig} {rs : Resources}
    {s : String} {extra room : Nat} {plan : ConstructionBudget.Plan} {t : Parsed}
    (ready : load mir = some image) (parsed : SourceMatch.Parse.run cfg s = .ok t)
    (estimate : ConstructionBudget.estimate fees cfg rs s extra = some plan)
    (guard : plan.check fees room = true) :
    ∃ f : MatchRelC2Compile.Trace.Fragment rs,
      fromExpr image.program image.transfer image.compiler SourceMatch.Build.witness rs t.expr =
        some f.graph ∧
      ∀ xs ∈ ConstructionBudget.cuts f.storage.history,
        extra + (FrontendLifetime.Grammar.measure cfg.policy s).retained +
          ConstructionBudget.charge fees xs ≤ room := by
  obtain ⟨p,tfer,c⟩ := load_parts ready
  rw [from_expr_exact p c]
  exact ConstructionBudget.executed c tfer parsed estimate guard

end RegexRel.SourceMatch.Trust.ConstructorRoute
