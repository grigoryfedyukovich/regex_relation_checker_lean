module

public import RegexRel.SourceMatch.Trust.NestedParserStorage
public import RegexRel.SourceMatch.Fix04.PublicPinBodies

/-! Ordered parser/compiler storage through the binary caller. Compilation replays
the selected builder and prices its primitive trace in execution order. Both ASTs
are borrowed during each build. The first graph stays live during the second. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.NestedOperandStorage

open NestedParserStorage (exceeds ceiling)
open RustNfaArena (Arena Nfa Resources)
open RustParserRecursive (Parsed)
open MatchRelA4Unsupported (FrontendError)
open MatchRelC2Compile.Trace (History)
open MatchRelG3RawNfa (NativeConfig)
open SourceMatch.Resource
open SourceMatch.Resource.FrontendLifetime.Grammar (Meter)

set_option maxHeartbeats 3000000

set_option maxRecDepth 8192 in
def binaryBody : PublicPin.Body := Fix04.PublicPin.pinBodies[171]'(by decide)

def callerSites : List (Nat × String) :=
  [(73830,r###"fn analyze_binary_with_backend(_1: Query, _2: &str, _3: &str, _4: &Config, _5: &dyn RelationBackend) -> Result<report::Report, AnalyzeError> {"###),
   (74080,r###"        _20 = parse(copy _2, copy _4) -> [return: bb11, unwind unreachable];"###),
   (74084,r###"        _21 = discriminant(_20);"###),
   (74100,r###"        _22 = move ((_20 as Ok).0: ast::Expr);"###),
   (74101,r###"        _19 = move _22;"###),
   (74102,r###"        _35 = parse(copy _3, copy _4) -> [return: bb21, unwind unreachable];"###),
   (74140,r###"    bb22: {"###),
   (74148,r###"        _37 = move ((_35 as Ok).0: ast::Expr);"###),
   (74149,r###"        _34 = move _37;"###),
   (74187,r###"        _51 = required_states(copy _52, move _53) -> [return: bb31, unwind unreachable];"###),
   (74192,r###"        switchInt(move _54) -> [0: bb33, 1: bb32, otherwise: bb12];"###),
   (74208,r###"        _62 = required_states(copy _63, move _64) -> [return: bb35, unwind unreachable];"###),
   (74218,r###"        switchInt(move _65) -> [0: bb37, 1: bb36, otherwise: bb12];"###),
   (74241,r###"        _75 = &_19;"###),
   (74242,r###"        _74 = Nfa::from_expr(copy _75) -> [return: bb40, unwind unreachable];"###),
   (74246,r###"        _77 = &_34;"###),
   (74247,r###"        _76 = Nfa::from_expr(copy _77) -> [return: bb41, unwind unreachable];"###),
   (74256,r###"        _87 = remaining_budget(copy _4, copy _78) -> [return: bb44, unwind unreachable];"###),
   (74266,r###"        switchInt(move _88) -> [1: bb45, 0: bb46, otherwise: bb12];"###),
   (74270,r###"        _86 = move ((_87 as Some).0: config::Config);"###),
   (74271,r###"        _90 = &_19;"###),
   (74272,r###"        _91 = &_34;"###),
   (74273,r###"        _92 = &_74;"###),
   (74274,r###"        _93 = &_76;"###),
   (74275,r###"        _94 = &_86;"###),
   (74276,r###"        _89 = <dyn RelationBackend as RelationBackend>::analyze_binary_expr(copy _5, copy _1, copy _90, copy _91, copy _92, copy _93, copy _94) -> [return: bb47, unwind unreachable];"###),
   (74313,r###"        drop(_76) -> [return: bb54, unwind unreachable];"###),
   (74322,r###"        drop(_95) -> [return: bb57, unwind unreachable];"###),
   (74326,r###"        drop(_74) -> [return: bb55, unwind unreachable];"###),
   (74330,r###"        drop(_34) -> [return: bb56, unwind unreachable];"###),
   (74334,r###"        drop(_19) -> [return: bb61, unwind unreachable];"###),
   (74338,r###"        drop(_76) -> [return: bb58, unwind unreachable];"###),
   (74342,r###"        drop(_74) -> [return: bb59, unwind unreachable];"###),
   (74346,r###"        drop(_34) -> [return: bb60, unwind unreachable];"###),
   (74350,r###"        drop(_19) -> [return: bb61, unwind unreachable];"###)]

def decodeCaller (mir : String) : Bool :=
  let rows := Artifact.rows mir
  let indexed := rows.toArray
  binaryBody.check rows && callerSites.all fun (line, text) => indexed[line-1]? == some text

theorem decoded_caller {mir : String} (checked : decodeCaller mir = true) :
    ∀ (line : Nat) (text : String), (line,text) ∈ callerSites →
      (Artifact.rows mir).toArray[line-1]? = some text := by
  intro line text present
  simp only [decodeCaller, Bool.and_eq_true] at checked
  exact eq_of_beq (List.all_eq_true.mp checked.2 (line,text) present)

structure Certificate (files : PublicPin.Files) where
  parser : NestedParserStorage.Certificate files
  caller : decodeCaller (PublicMatchExecution.ImageText parser.base.base.base.charset) = true

def attach (parser : NestedParserStorage.Certificate files) : Option (Certificate files) :=
  if h : decodeCaller (PublicMatchExecution.ImageText parser.base.base.base.charset) = true
  then some ⟨parser,h⟩ else none

def certify (files : PublicPin.Files) : Option (Certificate files) :=
  (ParserClassTimeline.certify files).bind attach

inductive Phase where
  | leftParse | rightParse | leftBuild | rightBuild
  deriving DecidableEq, Repr

structure Cut where
  phase : Phase
  bytes : Nat
  deriving DecidableEq, Repr

/-- Visit each primitive's prior arena before its two allocation observations. -/
def ordered {rs : Resources} {arena : Arena} : History rs arena → List Nat → List Nat
  | .start, rest => 0 :: rest
  | @History.state _ before after prior id _, rest =>
    ordered prior (FrontendLifetime.Compiler.event before after (.state id) ++ rest)
  | @History.epsilon _ before after prior source target _, rest =>
    ordered prior (FrontendLifetime.Compiler.event before after (.epsilon source target) ++ rest)
  | @History.transition _ before after prior source target label _, rest =>
    ordered prior (FrontendLifetime.Compiler.event before after (.transition source target label) ++ rest)

def chronological {rs : Resources} {arena : Arena} (h : History rs arena) : List Nat :=
  ordered h []

private theorem ordered_covers {rs : Resources} {arena : Arena} (h : History rs arena)
    (rest : List Nat) (n : Nat) :
    n ∈ ordered h rest ↔ n ∈ FrontendLifetime.Compiler.cuts h ∨ n ∈ rest := by
  induction h generalizing rest <;>
    simp only [ordered,FrontendLifetime.Compiler.cuts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false, *] <;>
    tauto

theorem chronological_covers {rs : Resources} {arena : Arena} (h : History rs arena) (n : Nat) :
    n ∈ chronological h ↔ n ∈ FrontendLifetime.Compiler.cuts h := by
  simp [chronological,ordered_covers]

structure Built (rs : Resources) (tree : Parsed) where
  fragment : MatchRelC2Compile.Trace.Fragment rs
  selected : ArenaPlan.collect rs tree = some fragment

def Built.resident (b : Built rs tree) : Nat :=
  FrontendLifetime.Compiler.resident b.fragment.graph.states

theorem Built.compiler_exact (b : Built rs tree) {program : Compiler.Program}
    (decoded : Compiler.decode mir = some program) (owner : ArenaPlan.Owner) :
    Compiler.fromExpr program rs tree.expr = some b.fragment.graph := by
  rw [← ArenaPlan.compiler_replay decoded owner rs tree,b.selected,Option.bind_some,
    ArenaPlan.materialize_exact]

structure Pair (rl rr : Resources) where
  left : Parsed
  right : Parsed
  first : Built rl left
  second : Built rr right

inductive Failure where
  | source (phase : Phase) (fault : FrontendError)
  | compiler (phase : Phase)

structure Trace (α : Type) where
  output : Except Failure α
  cuts : List Cut

def Trace.after (m : Trace α) (k : α → Trace β) : Trace β :=
  match m.output with
  | .error e => ⟨.error e,m.cuts⟩
  | .ok x =>
    let rest := k x
    ⟨rest.output,m.cuts ++ rest.cuts⟩

theorem Trace.after_ok {m : Trace α} {k : α → Trace β} {y : β} :
    (m.after k).output = .ok y ↔ ∃ x, m.output = .ok x ∧ (k x).output = .ok y := by
  cases h : m.output <;> simp [Trace.after,h]

theorem Trace.after_cuts {m : Trace α} {k : α → Trace β} {x : α} (ok : m.output = .ok x) :
    (m.after k).cuts = m.cuts ++ (k x).cuts := by simp [Trace.after,ok]

def withLive (phase : Phase) (held : Nat) (cuts : List Nat) : List Cut :=
  cuts.map fun bytes => ⟨phase,held + bytes⟩

def parseOperand (phase : Phase) (held : Nat) (m : Meter Parsed) : Trace (Parsed × Nat) :=
  ⟨m.output.mapError (fun f => .source phase (Parse.diagnostic f)),withLive phase held m.cuts⟩

def buildOperand (phase : Phase) (held : Nat) (rs : Resources) (tree : Parsed) :
    Trace (Built rs tree) :=
  match h : ArenaPlan.collect rs tree with
  | none => ⟨.error (.compiler phase),[]⟩
  | some f =>
    let b : Built rs tree := ⟨f,h⟩
    ⟨.ok b, withLive phase held (chronological f.storage.history ++ [b.resident])⟩

theorem build_operand_cuts (phase : Phase) (held : Nat) (b : Built rs tree) :
    (buildOperand phase held rs tree).cuts =
      withLive phase held (chronological b.fragment.storage.history ++ [b.resident]) := by
  unfold buildOperand
  split
  · rename_i h
    rw [b.selected] at h
    cases h
  · rename_i f h
    have same := Option.some.inj (h.symm.trans b.selected)
    subst f
    cases b
    rfl

/-- Each parser drops its own index. The caller owns the first AST before
entering the right parser. During left construction it holds both ASTs.
During right construction it also holds the full left arena. -/
def trace (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) : Trace (Pair rl rr) :=
  let l := NestedParserStorage.measure c.parser cfg left lw
  let r := NestedParserStorage.measure c.parser cfg right rw
  (parseOperand .leftParse 0 l).after fun (a, leftBytes) =>
    (parseOperand .rightParse leftBytes r).after fun (b,rightBytes) =>
      let trees := leftBytes + rightBytes
      (buildOperand .leftBuild trees rl a).after fun first =>
        let last := buildOperand .rightBuild (trees + first.resident) rr b
        ⟨last.output.map (fun second => ⟨a,b,first,second⟩),last.cuts⟩

theorem parse_operand_exact (m : Meter Parsed) (phase : Phase) (held : Nat)
    (tree : Parsed) (kept : Nat) (parsed : (parseOperand phase held m).output = .ok (tree,kept)) :
    m.result = .ok tree ∧ m.retained = kept := by
  cases h : m.output with
  | error => simp [parseOperand,h,Except.mapError] at parsed
  | ok pair =>
    simp only [parseOperand,h,Except.mapError,Except.ok.injEq] at parsed
    simp [Meter.result,Meter.retained,h,parsed,Except.map]

/-- Successful resource tracing establishes both exact native graphs using
the computed trees, with no supplied tree-layout shape or build envelope. -/
theorem trace_source (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (p : Pair rl rr)
    (success : (trace c cfg left right lw rw rl rr).output = .ok p) :
    (Parse.run cfg left = .ok p.left ∧ Parse.run cfg right = .ok p.right) ∧
    Compiler.fromExpr (ParserClassTimeline.compiler c.parser) rl p.left.expr =
      some p.first.fragment.graph ∧
    Compiler.fromExpr (ParserClassTimeline.compiler c.parser) rr p.right.expr =
      some p.second.fragment.graph := by
  have dec := c.parser.base.base.base.charset.base.decoded.base.prior.base.shared.outer.core.exec.base.compilerDecoded
  refine ⟨?_,p.first.compiler_exact dec .left,p.second.compiler_exact dec .right⟩
  unfold trace at success
  obtain ⟨⟨a,lbytes⟩,pa,rest⟩ := Trace.after_ok.mp success
  obtain ⟨⟨b,rbytes⟩,pb,rest⟩ := Trace.after_ok.mp rest
  obtain ⟨first,_,last⟩ := Trace.after_ok.mp rest
  let finishing := buildOperand .rightBuild (lbytes + rbytes + first.resident) rr b
  change finishing.output.map (fun second => Pair.mk a b first second) = .ok p at last
  cases h : finishing.output with
  | error => simp [h,Except.map] at last
  | ok second =>
    simp only [h,Except.map,Except.ok.injEq] at last
    subst p
    constructor
    · have exactParse := congrArg (fun x : ParserSites.Result Parsed => x.mapError Parse.diagnostic)
        (parse_operand_exact _ _ _ _ _ pa).1
      simpa [Parse.run,Parse.execute_exact,NestedParserStorage.measure_result,Except.mapError] using exactParse
    · have exactParse := congrArg (fun x : ParserSites.Result Parsed => x.mapError Parse.diagnostic)
        (parse_operand_exact _ _ _ _ _ pb).1
      simpa [Parse.run,Parse.execute_exact,NestedParserStorage.measure_result,Except.mapError] using exactParse

/-- Successful tracing has four consecutive phases. The right parser includes
only the earlier AST. Its compiler includes both ASTs and the left arena.
The final receipt in each build phase is the resident graph after temporaries. -/
theorem trace_phases (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (p : Pair rl rr)
    (success : (trace c cfg left right lw rw rl rr).output = .ok p) :
    let l := NestedParserStorage.measure c.parser cfg left lw
    let r := NestedParserStorage.measure c.parser cfg right rw
    let trees := l.retained + r.retained
    (trace c cfg left right lw rw rl rr).cuts =
      withLive .leftParse 0 l.cuts ++
      withLive .rightParse l.retained r.cuts ++
      withLive .leftBuild trees
        (chronological p.first.fragment.storage.history ++ [p.first.resident]) ++
      withLive .rightBuild (trees + p.first.resident)
        (chronological p.second.fragment.storage.history ++ [p.second.resident]) := by
  unfold trace at success ⊢
  obtain ⟨⟨a,lbytes⟩,pa,rest⟩ := Trace.after_ok.mp success
  obtain ⟨⟨b,rbytes⟩,pb,rest⟩ := Trace.after_ok.mp rest
  obtain ⟨first,built,last⟩ := Trace.after_ok.mp rest
  let finishing := buildOperand .rightBuild (lbytes + rbytes + first.resident) rr b
  change finishing.output.map (fun second => Pair.mk a b first second) = .ok p at last
  cases h : finishing.output with
  | error => simp [h,Except.map] at last
  | ok second =>
    simp only [h,Except.map,Except.ok.injEq] at last
    subst p
    rw [Trace.after_cuts pa,Trace.after_cuts pb,Trace.after_cuts built]
    simp only [parseOperand]
    rw [build_operand_cuts .leftBuild (lbytes + rbytes) first]
    change _ ++ (_ ++ (_ ++ finishing.cuts)) = _
    unfold finishing
    rw [build_operand_cuts .rightBuild (lbytes + rbytes + first.resident) second]
    rw [(parse_operand_exact _ _ _ _ _ pa).2,(parse_operand_exact _ _ _ _ _ pb).2]
    simp only [List.append_assoc]

/-- No construction phase is reached when the right parser returns a fault.
The left AST remains included in every right-parser allocation. -/
theorem trace_right_fault (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (a : Parsed) (bytes : Nat) (fault : ParserSites.Fault)
    (pa : (NestedParserStorage.measure c.parser cfg left lw).output = .ok (a,bytes))
    (pb : (NestedParserStorage.measure c.parser cfg right rw).output = .error fault) :
    (trace c cfg left right lw rw rl rr).output = .error (.source .rightParse (Parse.diagnostic fault)) ∧
    (trace c cfg left right lw rw rl rr).cuts =
      withLive .leftParse 0 (NestedParserStorage.measure c.parser cfg left lw).cuts ++
      withLive .rightParse bytes (NestedParserStorage.measure c.parser cfg right rw).cuts := by
  simp [trace,Trace.after,parseOperand,pa,pb,Except.mapError]

def firstDenial (room : Nat) (cuts : List Cut) : Option Cut :=
  cuts.find? fun cut => exceeds room cut.bytes

theorem first_denial {room : Nat} {cuts : List Cut} {cut : Cut} :
    firstDenial room cuts = some cut ↔ ∃ prior later, cuts = prior ++ cut :: later ∧
      (∀ c ∈ prior, c.bytes ≤ room ∧ c.bytes < ceiling) ∧
      (room < cut.bytes ∨ ceiling ≤ cut.bytes) := by
  rw [firstDenial,List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨bad,prior,later,total,ok⟩
    refine ⟨prior,later,total,?_,of_decide_eq_true bad⟩
    intro c present
    have passed := ok c present
    apply NestedParserStorage.exceeds_false.mp
    cases h : exceeds room c.bytes <;> simp_all
  · rintro ⟨prior,later,total,ok,bad⟩
    refine ⟨decide_eq_true bad,prior,later,total,?_⟩
    intro c present
    rw [NestedParserStorage.exceeds_false.mpr (ok c present)]
    rfl

theorem admitted {room : Nat} {cuts : List Cut} :
    firstDenial room cuts = none ↔ ∀ c ∈ cuts, c.bytes ≤ room ∧ c.bytes < ceiling := by
  simp only [firstDenial,List.find?_eq_none, ← Bool.eq_false_iff,NestedParserStorage.exceeds_false]

def run (room : Nat) (work : Trace α) : Except Cut (Except Failure α) :=
  match firstDenial room work.cuts with
  | some cut => .error cut
  | none => .ok work.output

theorem run_admitted {room : Nat} {work : Trace α} {out : Except Failure α} :
    run room work = .ok out ↔
      work.output = out ∧ ∀ c ∈ work.cuts, c.bytes ≤ room ∧ c.bytes < ceiling := by
  rw [← admitted,run]
  cases firstDenial room work.cuts <;> simp

theorem run_refused {room : Nat} {work : Trace α} {cut : Cut} :
    run room work = .error cut ↔ ∃ prior later, work.cuts = prior ++ cut :: later ∧
      (∀ c ∈ prior, c.bytes ≤ room ∧ c.bytes < ceiling) ∧
      (room < cut.bytes ∨ ceiling ≤ cut.bytes) := by
  rw [← first_denial,run]
  cases firstDenial room work.cuts <;> simp

theorem right_compiler_live (c : Certificate files) (cfg : NativeConfig) (left right : String)
    (lw : left.utf8ByteSize < 2^64) (rw : right.utf8ByteSize < 2^64)
    (rl rr : Resources) (p : Pair rl rr) (room : Nat)
    (success : run room (trace c cfg left right lw rw rl rr) = .ok (.ok p))
    (n : Nat) (visit : n ∈ FrontendLifetime.Compiler.cuts p.second.fragment.storage.history) :
    let l := NestedParserStorage.measure c.parser cfg left lw
    let r := NestedParserStorage.measure c.parser cfg right rw
    let live := l.retained + r.retained + p.first.resident + n
    live ≤ room ∧ live < ceiling := by
  obtain ⟨returned,all⟩ := run_admitted.mp success
  dsimp only
  apply all ⟨.rightBuild,_⟩
  rw [trace_phases c cfg left right lw rw rl rr p returned]
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨n,List.mem_append.mpr (.inl ((chronological_covers _ _).mpr visit)),rfl⟩

end RegexRel.SourceMatch.Trust.NestedOperandStorage
