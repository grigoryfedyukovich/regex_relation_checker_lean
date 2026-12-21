module
public import RegexRel.SourceMatch.Trust.Parser

/-! Consume the four switches in parse_concat at every recursive layer.
The successor after a successful push is checked in the body, as are
the residual conversion, drop and error return. Their memory behavior,
parse_repeat, child-end span substitution and the final AST constructors
keep the contracts of the parser endpoint. -/

@[expose] public section
namespace RegexRel.SourceMatch.Trust.Concatenation

open _root_.RegexRel.SourceMatch.Trust.Parser (branchTarget branchPairs uniqueLine literalBetween withTerminator readTerminator)
open PublicPin (pin54411)
open ParserSites (Layer Result abortAt)
open RustParserRecursive (Parsed Sequence nextChar)
open MatchRelB2MirEndpoint (Address)
open RegexSourceLanguage (Policy)

structure Program where
  look : List (String × Nat)
  first : Char
  second : Char
  hit : Nat
  miss : Nat
  stop : List (String × Nat)
  result : List (String × Nat)
  deriving DecidableEq, Repr

def canonical : Program :=
  ⟨[("1",5),("0",16),("otherwise",12)],')','|',7,6,
    [("0",9),("otherwise",16)], [("0",13),("1",14),("otherwise",12)]⟩

def leading := "        switchInt(copy _8) -> ["

def readCase (s : String) : Option (Char × Nat) := do
  let [code, label] := s.splitOn ": bb" | none
  let k ← code.toNat?
  let ch := Char.ofNat k
  if ch.toNat = k then return (ch,← label.toNat?) else none

def candidate (mir : String) : Option Program := do
  let image := Artifact.rows mir
  let lines := Artifact.rows (pin54411.codeAt image)
  let first ← readTerminator lines 7
  let chars ← uniqueLine lines leading
  let stop ← readTerminator lines 9
  let result ← readTerminator lines 14
  let body := withTerminator pin54411 4 first
  let body := withTerminator body 5 (chars.drop 8).copy
  let body := withTerminator body 8 stop
  let body := withTerminator body 11 result
  guard (body.check image)
  let raw ← literalBetween chars leading "];"
  let [a,b,dflt] := raw.splitOn ", " | none
  let (x,i) ← readCase a
  let (y,j) ← readCase b
  guard (i = j)
  let ["",miss] := dflt.splitOn "otherwise: bb" | none
  return ⟨← branchPairs lines 7,x,y,i,← miss.toNat?,← branchPairs lines 9,← branchPairs lines 14⟩

def decode (mir : String) : Option Program := do
  let p ← candidate mir
  if p = canonical then some p else none

theorem admitted {mir : String} {p : Program} (ok : decode mir = some p) : p = canonical := by
  obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h
  · rename_i eq
    exact (Option.some.inj h).symm.trans eq
  · contradiction

def decision (p : Program) : Option Char → Option Nat
  | none => branchTarget p.look "0"
  | some ch =>
    if branchTarget p.look "1" = some 5 then
      match (if ch = p.first ∨ ch = p.second then p.hit else p.miss) with
      | 6 => branchTarget p.stop "0"
      | 7 => branchTarget p.stop "otherwise"
      | _ => none
    else none

theorem decision_exact (input : String) (i : Nat) :
    decision canonical (nextChar input i) =
      if MatchRelB2MirGrammarCaptured.captured.stops input i then some 16 else some 9 := by
  unfold MatchRelB2MirGrammar.Grammar.stops
  cases nextChar input i with
  | none => rfl
  | some ch =>
    change decision canonical (some ch) =
      if decide (ch = ')' ∨ ch = '|') then some 16 else some 9
    by_cases hit : ch = ')' ∨ ch = '|' <;> simp [decision, canonical, branchTarget, hit]

def resumeStep (p : Program) (input : String) (i : Nat) (rest : Nat → Result Sequence)
    (result : Result Parsed) : Result Sequence :=
  match result with
  | .error fault =>
    if branchTarget p.result "1" = some 14 then .error fault else .error (abortAt input i)
  | .ok node =>
    if branchTarget p.result "0" = some 13 then do
      let tail ← rest node.next
      return ⟨node.expr :: tail.expressions,tail.next⟩
    else .error (abortAt input i)

def step (p : Program) (policy : Policy) (input : String)
    (atom : Nat → Result Parsed) (rest : Nat → Result Sequence) (i : Nat) : Result Sequence :=
  match decision p (nextChar input i) with
  | some 16 => .ok ⟨[],i⟩
  | some 9 =>
    let result := atom i >>= MatchRelB2MirCountRefine.repeatWith
      MatchRelB2MirCountCaptured.captured MatchRelB2MirGrammarCaptured.captured policy input
    resumeStep p input i rest result
  | _ => .error (abortAt input i)

theorem step_exact (policy : Policy) (input : String) (atom : Nat → Result Parsed)
    (rest : Nat → Result Sequence) :
    step canonical policy input atom rest = MatchRelB2MirCountRefine.concatWith
      MatchRelB2MirCountCaptured.captured MatchRelB2MirGrammarCaptured.captured policy input atom rest := by
  funext i
  rw [step, decision_exact, MatchRelB2MirCountRefine.concatWith]
  by_cases halt : MatchRelB2MirGrammarCaptured.captured.stops input i = true
  · rw [ite_eq_left halt, ite_eq_left halt]; rfl
  · rw [ite_eq_right halt, ite_eq_right halt]
    cases atom i with
    | error => rfl
    | ok node =>
      simp only [Bind.bind,Except.bind]
      cases MatchRelB2MirCountRefine.repeatWith MatchRelB2MirCountCaptured.captured
        MatchRelB2MirGrammarCaptured.captured policy input node <;> rfl

def layer (p : Program) (alt : Parser.Alternation.Program) (address : Address) (policy : Policy)
    (input : String) : Nat → Layer
  | 0 => ⟨fun i => .error (abortAt input i),fun i => .error (abortAt input i),
    fun i => .error (abortAt input i),fun i => .error (abortAt input i)⟩
  | n + 1 =>
    let prev := layer p alt address policy input n
    ⟨MatchRelB2MirEndpoint.atom address policy input prev.alt,
     step p policy input prev.leaf prev.cat,
     Parser.Alternation.branches alt input prev.cat prev.branches,
     Parser.Alternation.alternate alt input prev.cat prev.branches⟩

theorem layer_exact (alt : Parser.Alternation.Program) (address : Address) (policy : Policy)
    (input : String) (n : Nat) : layer canonical alt address policy input n =
      Parser.Alternation.layer alt address policy input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layer,Parser.Alternation.layer,ih]
    simp only [step_exact]

def recurse (p : Program) (alt : Parser.Alternation.Program) (address : Address) (policy : Policy)
    (s : Parser.Cursor.State) : Except MatchRelA4Unsupported.FrontendError (Parsed × Nat) :=
  match (layer p alt address policy s.input (6 * (s.input.toList.length + 1))).alt s.pos with
  | .error e => .error (MatchRelG3Lift.publicError (MatchRelB2MirWire.nativeError e))
  | .ok x => .ok (x,x.next)

def runText (mir : String) (address : Address) (policy : Policy) (input : String) :
    Option (Except MatchRelA4Unsupported.FrontendError Parsed) := do
  let c ← decode mir
  let p ← Parser.decode mir
  Parser.run p (recurse c p.alternation address policy) Parser.anchorsCall input

theorem substitute {mir : String} {c : Program} (ok : decode mir = some c)
    (address : Address) (policy : Policy) (input : String) :
    runText mir address policy input = Parser.runText mir address policy input := by
  obtain rfl := admitted ok
  have eq (a : Parser.Alternation.Program) : recurse canonical a address policy =
      Parser.recursiveWith a address policy := by
    funext s
    simp only [recurse,Parser.recursiveWith,layer_exact]
    cases (Parser.Alternation.layer a address policy s.input (6 * (s.input.toList.length + 1))).alt s.pos <;> rfl
  simp only [runText,ok,Parser.runText,eq,Bind.bind,Option.bind_some]

theorem original_text {mir : String} {c : Program} {p : Parser.Program}
    (cat : decode mir = some c) (outer : Parser.decode mir = some p)
    (address : Address) (policy : Policy) (input : String) (size : input.utf8ByteSize < 2 ^ 64) :
    runText mir address policy input = some ((ParserSites.parse policy input).mapError
      (fun e => MatchRelA4Unsupported.rejectionError e.report)) :=
  (substitute cat address policy input).trans (Parser.run_public_exact outer address policy input size)

end RegexRel.SourceMatch.Trust.Concatenation
