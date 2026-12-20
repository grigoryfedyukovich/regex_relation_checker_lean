module
public import RegexRel.SourceMatch.BrzoRun
public import RegexRel.SourceMatch.BuiltinPin

/-!
# Derivative control operands in the admitted MIR

The pin checks every instruction. The local decoder projects the trait
argument order, initialization, clock predicate and control edges into
the D2 execution plan. Other calls and return-site layouts use D2's
captured interpretation. Unsupported control encodings fail closed.
-/
@[expose] public section
namespace RegexRel.SourceMatch.Brzo
open PublicPin (Body Bound Block)
open BuiltinPin (pin38750 pin38767 pin38844 pin38946 pin36294 pin70871 pin71584 pinBodies Files)
open MatchRelG3Measured (Hashes)
open RustAstAdapter (Expr)
open RustResidualAlgebra (Reg)
open MatchSource (Samples nanos)
open MatchCLI (Request)
open MatchReport (RawResult)
open MatchRelD2MirCaptured (captured)
open MatchRelD2MirBackend (derivativeStorage)
open MatchRelD2MirDerivative (recursiveMemo)
open MatchRelD2MirWorker (Plan)

def select (s yes no : String) : Option Bool :=
  if s == yes then some true else if s == no then some false else none

def lower (facade worker : Body) : Option Plan := do
  let call ← facade.blocks[0]?
  guard (call.terminator ==
    "_0 = match_brzozowski(copy _2, copy _4, copy _5) -> [return: bb1, unwind unreachable];")
  guard (worker.blocks.length == 57)
  let init ← worker.blocks[6]?
  guard (init.statements == ["_11 = const 0_usize;", "_12 = const 0_usize;"])
  let fetch ← worker.blocks[10]?
  guard (fetch.terminator == "switchInt(move _18) -> [0: bb39, 1: bb12, otherwise: bb11];")
  let compare ← worker.blocks[13]?
  let ge ← select compare.terminator
    "_20 = <Duration as PartialOrd>::ge(move _21, move _24) -> [return: bb14, unwind unreachable];"
    "_20 = <Duration as PartialOrd>::gt(move _21, move _24) -> [return: bb14, unwind unreachable];"
  let branch ← worker.blocks[14]?
  let late ← select branch.terminator
    "switchInt(move _20) -> [0: bb19, otherwise: bb15];"
    "switchInt(move _20) -> [0: bb15, otherwise: bb19];"
  let add ← worker.blocks[19]?
  let op ← add.statements.head?
  let charge ← select op "_35 = AddWithOverflow(copy _12, const 1_usize);"
    "_35 = AddWithOverflow(copy _12, const 0_usize);"
  let dead ← worker.blocks[35]?
  guard (dead.terminator == "switchInt(move _74) -> [0: bb37, otherwise: bb36];")
  let stop ← worker.blocks[38]?
  let onDead ← select stop.terminator
    "switchInt(move _69) -> [0: bb9, otherwise: bb39];"
    "switchInt(move _69) -> [0: bb39, otherwise: bb9];"
  let check ← worker.blocks[43]?
  let accept ← select check.terminator
    "switchInt(move _82) -> [0: bb48, otherwise: bb44];"
    "switchInt(move _82) -> [0: bb44, otherwise: bb48];"
  return { captured with
    strictTimeout := !ge
    timeoutOnComparison := late
    increment := if charge then 1 else 0
    breakOnDead := onDead
    foundOnNullable := accept }

theorem lower_exact : lower pin38750 pin38946 = some captured := by cbv

theorem swap_arguments : lower { pin38750 with blocks :=
    [⟨[], "_0 = match_brzozowski(copy _3, copy _4, copy _5) -> [return: bb1, unwind unreachable];"⟩,
     ⟨[], "return;"⟩] } pin38946 = none := by cbv

theorem reverse_break :
    let swap : Block := ⟨[], "switchInt(move _69) -> [0: bb39, otherwise: bb9];"⟩
    lower pin38750 { pin38946 with blocks := pin38946.blocks.set 38 swap } =
      some MatchRelD2MirCaptured.breakOnLive := by cbv

theorem bound {f : Files} {p} (admitPin : BuiltinPin.load f = some p) :
    ∃ text : String, f.publicFiles.nfa.mir = text.toUTF8 ∧
      Bound pin38750 (Artifact.rows text) ∧ Bound pin38767 (Artifact.rows text) ∧
      Bound pin38844 (Artifact.rows text) ∧ Bound pin38946 (Artifact.rows text) ∧
      Bound pin36294 (Artifact.rows text) ∧ Bound pin70871 (Artifact.rows text) ∧
      Bound pin71584 (Artifact.rows text) := by
  obtain ⟨text,bytes,accepted⟩ := (BuiltinPin.load_iff.mp admitPin).1
  exact ⟨text,bytes,accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 53) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 54) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 55) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 56) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 48) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 85) rfl),
    accepted _ (List.mem_of_getElem? (l := pinBodies) (i := 88) rfl)⟩

def admitted (f : Files) (h : Hashes) (samples : Samples) (e : Expr)
    (s : String) (q : Request) : Option RawResult := do
  let _ ← BuiltinPin.load f
  let plan ← lower pin38750 pin38946
  let t ← plan.execute (recursiveMemo h.derivative) derivativeStorage q.cap q.deadline
    (nanos samples) s (Reg.fromExpr e) []
  return plan.raw s (nanos samples) t

theorem admitted_exact {f : Files} {p} (admitPin : BuiltinPin.load f = some p)
    (h : Hashes) (samples : Samples) (e : Expr) (s : String) (q : Request) :
    admitted f h samples e s q = run h samples e s q := by
  rw [admitted,admitPin,Option.bind_eq_bind,Option.bind_some,lower_exact,
    Option.bind_eq_bind,Option.bind_some,run,execute]
  cases captured.execute (recursiveMemo h.derivative) derivativeStorage q.cap q.deadline
    (nanos samples) s (Reg.fromExpr e) [] <;> rfl

end RegexRel.SourceMatch.Brzo
