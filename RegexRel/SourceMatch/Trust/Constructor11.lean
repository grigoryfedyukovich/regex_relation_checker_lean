module

public import RegexRel.SourceMatch.Trust.GuardProgram
public import RegexRel.SourceMatch.Trust.ThompsonBlocks
public import RegexRel.SourceMatch.Build

/-! The checked state count and the builder agree for every tree that
comes back from the guarded parser. No caller supplies a graph, length,
callback, capacity proof, or promise that the assertion succeeded. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Constructor11

open RustParserRecursive (Parsed)
open RustNfaArena (Nfa NfaWF)
open MatchRelG3RawNfa (NativeConfig)
open BuilderDispatch (Memory)
open RustAstAdapter (Expr)

set_option maxRecDepth 16000
set_option maxHeartbeats 2800000

variable {mir : String} {rows : List String} {m : Memory}
  {cfg : NativeConfig} {text : String} {tree : Parsed}

def lengthOf : Option Nfa → Nat
  | none => 0
  | some g => g.states.length

/-- The constructor checks the returned vector length. Failure of the
builder to return a graph is a failed execution, even for count zero. -/
def construct (size : SizeCheck.Program rows) (im : ThompsonBlocks.Image mir)
    (m : Memory) (cfg : NativeConfig) (e : Expr) : Option (Except Size.Refusal Nfa) := do
  match ← size.construct e cfg.cap.toNat
      (ThompsonBlocks.run im m (Size.arena cfg.cap.toNat)) lengthOf with
  | .error reason => return .error reason
  | .ok graph => return .ok (← graph)

/-- These are the graph and the exact observation used after the size
check. The analyzer calls from_expr directly after preflight. The public
fallible constructor additionally checks the equality at bb7. -/
structure Built (size : SizeCheck.Program rows) (im : ThompsonBlocks.Image mir)
    (m : Memory) (cfg : NativeConfig) (text : String) (tree : Parsed) (n : Nat)
    (g : Nfa) : Prop where
  check : size.run tree.expr cfg.cap.toNat = .ok n
  builder : ThompsonBlocks.run im m (Size.arena cfg.cap.toNat) tree.expr = some g
  observed : g.states.length = n
  native : construct size im m cfg tree.expr = some (.ok g)
  graph : Build.run (Size.arena cfg.cap.toNat) tree = some g
  valid : NfaWF (Size.arena cfg.cap.toNat) g
  trace : Build.Evidence (Size.arena cfg.cap.toNat) text tree g

theorem accepted (size : SizeCheck.Program rows) (im : ThompsonBlocks.Image mir)
    (mem : m.Valid) (small : cfg.cap.toNat ≤ 2^20)
    (parsed : Guarded.parse cfg text = .ok tree) {n : Nat}
    (counted : Size.required tree.expr cfg.cap.toNat = .ok n) :
    ∃ g, Built size im m cfg text tree n g := by
  obtain ⟨g, graph, wf, _, _, trace⟩ :=
    from_expr_source_graph (cfg := cfg) rfl (Guarded.parse_ok parsed) (Size.space counted small)
  have call : ThompsonBlocks.run im m (Size.arena cfg.cap.toNat) tree.expr = some g := by
    rw [ThompsonBlocks.run_exact im mem]
    rw [Build.run, Build.fromExpr_eq] at graph
    exact graph
  have observed : g.states.length = n := trace.states.trans (Size.required_sound counted).1.symm
  refine ⟨g, (size.run_eq ..).trans counted, call, observed, ?_, graph, wf, trace⟩
  simp [construct, size.construct_eq, counted, call, lengthOf, observed]

theorem refused (size : SizeCheck.Program rows) (im : ThompsonBlocks.Image mir)
    (m : Memory) (cfg : NativeConfig) (e : Expr) {reason : Size.Refusal}
    (failed : Size.required e cfg.cap.toNat = .error reason) :
    size.run e cfg.cap.toNat = .error reason ∧
    construct size im m cfg e = some (.error reason) := by
  exact ⟨(size.run_eq ..).trans failed, by simp [construct, size.construct_eq, failed]⟩

/-- The input and configuration determine the handoff, including the
early exits. Both guards are taken from this same checked frontend. -/
def Handoff (guards : GuardProgram rows) (im : ThompsonBlocks.Image mir)
    (m : Memory) (cfg : NativeConfig) (text : String) : Prop :=
  guards.scan.parseData cfg text = some (Guarded.parse cfg text) ∧
  match Guarded.parse cfg text with
  | .error e => guards.parse cfg text = .error e
  | .ok tree => guards.parse cfg text = .ok tree ∧
    match Size.required tree.expr cfg.cap.toNat with
    | .error reason => guards.size.run tree.expr cfg.cap.toNat = .error reason ∧
        construct guards.size im m cfg tree.expr = some (.error reason)
    | .ok n => ∃ g, Built guards.size im m cfg text tree n g

theorem handoff (guards : GuardProgram rows) (im : ThompsonBlocks.Image mir)
    (mem : m.Valid) (small : cfg.cap.toNat ≤ 2^20) (text : String) :
    Handoff guards im m cfg text := by
  refine ⟨guards.scan.parseData_eq .., ?_⟩
  cases parsed : Guarded.parse cfg text with
  | error e => exact (guards.parse_eq ..).trans parsed
  | ok a =>
    refine ⟨(guards.parse_eq ..).trans parsed, ?_⟩
    cases count : Size.required a.expr cfg.cap.toNat with
    | error reason => exact refused guards.size im m cfg a.expr count
    | ok n => exact accepted guards.size im mem small parsed count

end RegexRel.SourceMatch.Trust.Constructor11
