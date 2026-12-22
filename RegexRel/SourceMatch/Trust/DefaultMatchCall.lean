module

public import RegexRel.SourceMatch.Trust.MatchExecution

/-! The two-block default backend method passes the graph, original subject
and configuration to the timed worker. Its receiver is the AutomataBackend
selected by the checked canonical entry. The pinned compiler's trait-object
dispatch must resolve that receiver to this default method. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.DefaultMatchCall

open MatchRelG3RawNfa (NativeConfig)
open MatchRelC3Timed (Fault)
open RustNfaArena (Nfa)
open PublicPin (Block pin6592)

structure Program where
  graph : Nat
  subject : Nat
  cfg : Nat
  deriving DecidableEq

def pinned : Program := ⟨3, 4, 5⟩

def parse (block : Block) : Option Program := do
  guard block.statements.isEmpty
  let args ← between "_0 = nfa_match_input(" ") -> [return: bb1, unwind unreachable];" block.terminator
  let [g,s,cfg] := splitTokens args ", " | none
  let .copy graph ← decodeOperand g | none
  let .copy subject ← decodeOperand s | none
  let .copy config ← decodeOperand cfg | none
  return ⟨graph, subject, config⟩

theorem parse_pinned : (pin6592.blocks[0]?.bind parse) = some pinned := by
  decide +kernel

structure Certificate (mir : String) where
  program : Program
  source : PublicPin.Bound pin6592 (Artifact.rows mir)
  decoded : (pin6592.blocks[0]?.bind parse) = some program

def certify (mir : String) : Option (Certificate mir) := do
  if source : pin6592.check (Artifact.rows mir) = true then
    match decoded : (pin6592.blocks[0]?.bind parse) with
    | none => none
    | some program => some ⟨program, PublicPin.Body.check_iff.mp source, decoded⟩
  else none

inductive Input where
  | graph (value : Nfa)
  | subject (value : String)
  | config (value : NativeConfig)

def frame (graph : Nfa) (subject : String) (cfg : NativeConfig) : Nat → Option Input
  | 3 => some (.graph graph)
  | 4 => some (.subject subject)
  | 5 => some (.config cfg)
  | _ => none

def run (p : Program) (worker : Nfa → String → NativeConfig → Except Fault α)
    (graph : Nfa) (subject : String) (cfg : NativeConfig) : Except Fault α :=
  let args := frame graph subject cfg
  match args p.graph, args p.subject, args p.cfg with
  | some (.graph g), some (.subject s), some (.config c) => worker g s c
  | _, _, _ => .error .callFailed

theorem run_exact {mir : String} (c : Certificate mir)
    (worker : Nfa → String → NativeConfig → Except Fault α) (g : Nfa) (s : String) (cfg : NativeConfig) :
    run c.program worker g s cfg = worker g s cfg := by
  rw [Option.some.inj (c.decoded.symm.trans parse_pinned)]
  rfl

end RegexRel.SourceMatch.Trust.DefaultMatchCall
